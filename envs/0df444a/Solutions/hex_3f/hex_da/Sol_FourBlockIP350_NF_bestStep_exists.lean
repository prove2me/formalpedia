-- Prove2me | solution 1 for FourBlockIP350.NF.bestStep_exists
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T17:25:03.993007+00:00
-- url     : https://prove2.me/submissions/5ed929ea-5851-47f6-a272-69cc1e814653

import Mathlib
import Definitions.hex_91.hex_5f.Def_FourBlockIP350_NF_Spec
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime
import Theorems.hex_a2.hex_2c.Thm_FptBridge_poly_foldl
namespace FourBlockIP350.NF.DP
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
section
variable {α β : Type} [Coding α] [Coding β]
theorem pcongr {f g : α → β} (h : Automatic.Poly f) (e : ∀ x, f x = g x) : Automatic.Poly g := by
  have : f = g := funext e
  exact this ▸ h
@[fun_prop] theorem p_nadd {f g : α → ℕ} (hf : Poly f) (hg : Poly g) : Poly (fun x => f x + g x) :=
  Automatic.Poly.comp Automatic.Poly.nat_add (Automatic.Poly.pair hf hg)
@[fun_prop] theorem p_nmul {f g : α → ℕ} (hf : Poly f) (hg : Poly g) : Poly (fun x => f x * g x) :=
  Automatic.Poly.comp Automatic.Poly.nat_mul (Automatic.Poly.pair hf hg)
@[fun_prop] theorem p_nlt {f g : α → ℕ} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => decide (f x < g x)) := Automatic.Poly.comp Automatic.Poly.nat_lt (Automatic.Poly.pair hf hg)
@[fun_prop] theorem p_nle {f g : α → ℕ} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => decide (f x ≤ g x)) := Automatic.Poly.comp Automatic.Poly.nat_le (Automatic.Poly.pair hf hg)
@[fun_prop] theorem p_neq {f g : α → ℕ} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => decide (f x = g x)) := Automatic.Poly.comp Automatic.Poly.nat_eq (Automatic.Poly.pair hf hg)
@[fun_prop] theorem p_zadd {f g : α → ℤ} (hf : Poly f) (hg : Poly g) : Poly (fun x => f x + g x) :=
  Automatic.Poly.comp (Automatic.Poly.of_program PolyProgram.intAdd) (Automatic.Poly.pair hf hg)
@[fun_prop] theorem p_zsub {f g : α → ℤ} (hf : Poly f) (hg : Poly g) : Poly (fun x => f x - g x) :=
  Automatic.Poly.comp (Automatic.Poly.of_program PolyProgram.intSub) (Automatic.Poly.pair hf hg)
@[fun_prop] theorem p_zmul {f g : α → ℤ} (hf : Poly f) (hg : Poly g) : Poly (fun x => f x * g x) :=
  Automatic.Poly.comp (Automatic.Poly.of_program PolyProgram.intMul) (Automatic.Poly.pair hf hg)
@[fun_prop] theorem p_zlt {f g : α → ℤ} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => decide (f x < g x)) := Automatic.Poly.comp (Automatic.Poly.of_program PolyProgram.intLT) (Automatic.Poly.pair hf hg)
@[fun_prop] theorem p_zeq {f g : α → ℤ} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => decide (f x = g x)) := Automatic.Poly.comp (Automatic.Poly.of_program PolyProgram.intEQ) (Automatic.Poly.pair hf hg)
@[fun_prop] theorem p_zle {f g : α → ℤ} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => decide (f x ≤ g x)) := by
  have h := Automatic.Poly.comp Automatic.Poly.bool_not (p_zlt hg hf)
  refine pcongr h (fun x => ?_)
  by_cases hx : f x ≤ g x
  · have : ¬ g x < f x := not_lt.mpr hx
    simp [hx, this]
  · have : g x < f x := lt_of_not_ge hx
    simp [hx, this]
@[fun_prop] theorem p_natAbs {f : α → ℤ} (hf : Poly f) : Poly (fun x => (f x).natAbs) :=
  Automatic.Poly.comp (Automatic.Poly.of_program PolyProgram.intAbs) hf
@[fun_prop] theorem p_ncast {f : α → ℕ} (hf : Poly f) : Poly (fun x => ((f x : ℕ) : ℤ)) :=
  Automatic.Poly.comp (Automatic.Poly.of_program PolyProgram.intOfNat) hf
@[fun_prop] theorem p_zabs {f : α → ℤ} (hf : Poly f) : Poly (fun x => |f x|) := by
  have h := p_ncast (p_natAbs hf)
  refine pcongr h (fun x => ?_)
  simp
@[fun_prop] theorem p_toNat {f : α → ℤ} (hf : Poly f) : Poly (fun x => (f x).toNat) := by
  have h : Poly (fun x => if decide (f x < 0) then 0 else (f x).natAbs) :=
    Automatic.Poly.ite (p_zlt hf (Automatic.Poly.const 0)) (Automatic.Poly.const 0) (p_natAbs hf)
  refine pcongr h (fun x => ?_)
  by_cases hx : f x < 0
  · simp [hx]; omega
  · simp [hx]; omega
theorem p_zsum0 : Poly (fun l : List ℤ => l.sum) := by
  have h1 : Poly (fun l : List ℤ => l.map (fun x : ℤ => ((x : ℤ) : ℚ))) :=
    Automatic.Poly.list_map (f := fun (_ : List ℤ) (x : ℤ) => (x : ℚ)) (Automatic.Poly.comp Automatic.Poly.rat_ofInt Automatic.Poly.snd) Automatic.Poly.identity
  have h2 := Automatic.Poly.comp (Automatic.Poly.of_program PolyProgram.ratNum) (Automatic.Poly.comp (Automatic.Poly.of_program PolyProgram.ratSum) h1)
  refine pcongr h2 (fun l => ?_)
  have : (l.map (fun x : ℤ => ((x : ℤ) : ℚ))).sum = ((l.sum : ℤ) : ℚ) := by
    rw [Int.cast_list_sum]
  simp only [this, Rat.num_intCast]
@[fun_prop] theorem p_zsum {f : α → List ℤ} (hf : Poly f) : Poly (fun x => (f x).sum) :=
  Automatic.Poly.comp p_zsum0 hf
@[fun_prop] theorem p_range_len [Inhabited β] {f : α → List β} (hf : Poly f) :
    Poly (fun x => List.range (f x).length) :=
  Automatic.Poly.comp (f := fun xs : List β => List.range xs.length) Automatic.Poly.list_indices hf
@[fun_prop] theorem p_len [Inhabited β] {f : α → List β} (hf : Poly f) :
    Poly (fun x => (f x).length) := Automatic.Poly.comp Automatic.Poly.list_length hf
@[fun_prop] theorem p_take [Inhabited β] {f : α → List β} {g : α → ℕ} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => (f x).take (g x)) := Automatic.Poly.comp ⟨PolyProgram.listTake enc default⟩ (Automatic.Poly.pair hf hg)
@[fun_prop] theorem p_drop [Inhabited β] {f : α → List β} {g : α → ℕ} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => (f x).drop (g x)) := Automatic.Poly.comp ⟨PolyProgram.listDrop enc default⟩ (Automatic.Poly.pair hf hg)
@[fun_prop] theorem p_rev [Inhabited β] {f : α → List β} (hf : Poly f) :
    Poly (fun x => (f x).reverse) := Automatic.Poly.comp ⟨PolyProgram.listReverse enc default⟩ hf
@[fun_prop] theorem p_getD [Inhabited β] {f : α → List β} {g : α → ℕ} (d : β) (hf : Poly f) (hg : Poly g) :
    Poly (fun x => (f x).getD (g x) d) := by
  have h := Automatic.Poly.list_getD_comp d hf hg
  refine pcongr h (fun x => ?_)
  simp [List.getD_eq_getElem?_getD]
@[fun_prop] theorem p_isEmpty {f : α → List β} (hf : Poly f) : Poly (fun x => (f x).isEmpty) :=
  Automatic.Poly.comp Automatic.Poly.list_empty hf
@[fun_prop] theorem p_zip [Inhabited β] {γ : Type} [Coding γ] [Inhabited γ] {f : α → List β}
    {g : α → List γ} (hf : Poly f) (hg : Poly g) : Poly (fun x => (f x).zip (g x)) :=
  Automatic.Poly.comp Automatic.Poly.list_zip (Automatic.Poly.pair hf hg)
@[fun_prop] theorem p_cons {f : α → β} {g : α → List β} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => f x :: g x) := Automatic.Poly.comp Automatic.Poly.list_cons (Automatic.Poly.pair hf hg)
@[fun_prop] theorem p_and {f g : α → Bool} (hf : Poly f) (hg : Poly g) : Poly (fun x => f x && g x) :=
  Automatic.Poly.comp Automatic.Poly.bool_and (Automatic.Poly.pair hf hg)
@[fun_prop] theorem p_or {f g : α → Bool} (hf : Poly f) (hg : Poly g) : Poly (fun x => f x || g x) :=
  Automatic.Poly.comp Automatic.Poly.bool_or (Automatic.Poly.pair hf hg)
@[fun_prop] theorem p_not {f : α → Bool} (hf : Poly f) : Poly (fun x => !f x) :=
  Automatic.Poly.comp Automatic.Poly.bool_not hf
@[fun_prop] theorem p_headD (d : β) {f : α → List β} (hf : Poly f) : Poly (fun x => (f x).head?.getD d) :=
  Automatic.Poly.list_head_comp d hf
end
end FourBlockIP350.NF.DP
namespace FourBlockIP350.NF.DP
open FourBlockIP350.Main FourBlockIP350.NF
abbrev Arg := Inst × List ℤ × ℤ × ℕ × List Unit
abbrev Ent := (List ℤ × ℕ) × List (List ℤ)
def kList (a : Arg) : List ℤ := a.1.2.2.2.2.1.take a.1.1
def rngZ (a : Arg) : List ℤ :=
  ((List.range a.2.2.2.2.length).filter (fun t => decide (t < 2 * a.2.2.2.1 + 1))).map
    (fun t : ℕ => ((t : ℕ) : ℤ) - ((a.2.2.2.1 : ℕ) : ℤ))
def cubeStep (a : Arg) (L : List (List ℤ)) : List (List ℤ) :=
  (L.flatMap (fun v => (rngZ a).map (fun x => x :: v))).take a.2.2.2.2.length
def cube (a : Arg) : List (List ℤ) := (kList a).foldl (fun L _ => cubeStep a L) [[]]
def univ (a : Arg) : List (List ℤ) := (cube a).filter (fun h => decide (sumAbs h ≤ a.2.2.2.1))
def kn (a : Arg) : ℕ := (kList a).length
def okD (a : Arg) (i : ℕ) (h : List ℤ) : Bool :=
  ((mvL (a.1.2.2.2.1.getD i []) h).filter (fun x => !decide (x = 0))).isEmpty
def okB (a : Arg) (i : ℕ) (h : List ℤ) : Bool :=
  boxOK (blk (kn a) a.1.2.2.2.2.2.2.1 i) (blk (kn a) a.1.2.2.2.2.2.2.2 i)
    (vadd (blk (kn a) a.2.1 i) (smulL a.2.2.1 h))
def cand (a : Arg) (i : ℕ) : List (List ℤ) := (univ a).filter (fun h => okD a i h && okB a i h)
def costW (a : Arg) (w : List (List ℤ)) : ℤ := dotL (w.reverse.flatMap id) a.1.2.2.2.2.2.1
def push (a : Arg) (i : ℕ) (T : List Ent) : List Ent :=
  T.flatMap (fun e => (cand a i).map (fun h =>
    ((vadd e.1.1 (mvL (a.1.2.2.1.getD i []) h), e.1.2 + (sumAbs h).toNat), h :: e.2)))
def keep (a : Arg) (e : Ent) : Bool :=
  decide (e.1.2 ≤ a.2.2.2.1) &&
    (e.1.1.filter (fun x => decide (a.2.2.2.2.length < x.natAbs))).isEmpty
def eqZ (s t : List ℤ) : Bool :=
  decide (s.length = t.length) && ((s.zip t).filter (fun p => !decide (p.1 = p.2))).isEmpty
def beats (a : Arg) (q' q : Ent × ℕ) : Bool :=
  (eqZ q'.1.1.1 q.1.1.1 && decide (q'.1.1.2 = q.1.1.2)) &&
    (decide (costW a q'.1.2 < costW a q.1.2) ||
      (decide (costW a q'.1.2 = costW a q.1.2) && decide (q'.2 < q.2)))
def dedup (a : Arg) (P : List Ent) : List Ent :=
  ((P.zip (List.range P.length)).filter (fun q =>
    ((P.zip (List.range P.length)).filter (fun q' => beats a q' q)).isEmpty)).map Prod.fst
def step (a : Arg) (T : List Ent) (i : ℕ) : List Ent :=
  (dedup a ((push a i T).filter (keep a))).take a.2.2.2.2.length
def nList (a : Arg) : List ℕ := List.range (a.1.2.2.1.take a.1.2.1).length
def init (a : Arg) : List Ent := [(((kList a).map (fun _ => 0), 0), [])]
def table (a : Arg) : List Ent := (nList a).foldl (step a) (init a)
def final (a : Arg) : List Ent :=
  (table a).filter (fun e => (e.1.1.filter (fun x => !decide (x = 0))).isEmpty)
def best (a : Arg) : Ent :=
  ((final a).filter (fun e =>
    ((final a).filter (fun e' => decide (costW a e'.2 < costW a e.2))).isEmpty)).head?.getD (([], 0), [])
def bsDP (a : Arg) : ℤ × List ℤ := (costW a (best a).2, (best a).2.reverse.flatMap id)
end FourBlockIP350.NF.DP
namespace FourBlockIP350.NF.DP
open FourBlockIP350.Main FourBlockIP350.NF
theorem mem_dedup {a : Arg} {P : List Ent} {e : Ent} (h : e ∈ dedup a P) : e ∈ P := by
  unfold dedup at h
  rw [List.mem_map] at h
  obtain ⟨q, hq, rfl⟩ := h
  exact (List.of_mem_zip (List.mem_of_mem_filter hq)).1
theorem mem_push {a : Arg} {i : ℕ} {T : List Ent} {e : Ent} (h : e ∈ push a i T) :
    ∃ e0 ∈ T, ∃ v ∈ cand a i,
      e = ((vadd e0.1.1 (mvL (a.1.2.2.1.getD i []) v), e0.1.2 + (sumAbs v).toNat), v :: e0.2) := by
  unfold push at h
  rw [List.mem_flatMap] at h
  obtain ⟨e0, he0, hm⟩ := h
  rw [List.mem_map] at hm
  obtain ⟨v, hv, rfl⟩ := hm
  exact ⟨e0, he0, v, hv, rfl⟩
theorem cand_sub {a : Arg} {i : ℕ} {v : List ℤ} (h : v ∈ cand a i) : v ∈ univ a :=
  List.mem_of_mem_filter h
theorem keep_spec {a : Arg} {e : Ent} (h : keep a e = true) :
    e.1.2 ≤ a.2.2.2.1 ∧ ∀ x ∈ e.1.1, x.natAbs ≤ a.2.2.2.2.length := by
  unfold keep at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff, List.filter_eq_nil_iff] at h
  refine ⟨h.1, fun x hx => ?_⟩
  have := h.2 x hx
  simp only [not_lt] at this
  exact this
theorem vadd_length (s t : List ℤ) : (vadd s t).length = min s.length t.length := by
  unfold vadd; simp
end FourBlockIP350.NF.DP
namespace FourBlockIP350.NF.DP
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic FourBlockIP350.Main FourBlockIP350.NF
section
variable {α : Type} [Coding α]
theorem vadd_poly : Automatic.Poly (fun p : List ℤ × List ℤ => vadd p.1 p.2) := by
  unfold vadd; fun_prop
theorem smulL_poly : Automatic.Poly (fun p : ℤ × List ℤ => smulL p.1 p.2) := by
  unfold smulL; fun_prop
theorem dotL_poly : Automatic.Poly (fun p : List ℤ × List ℤ => dotL p.1 p.2) := by
  unfold dotL; fun_prop
theorem sumAbs_poly : Automatic.Poly (fun p : List ℤ => sumAbs p) := by
  unfold sumAbs; fun_prop
theorem mvL_poly : Automatic.Poly (fun p : List (List ℤ) × List ℤ => mvL p.1 p.2) := by
  unfold mvL
  exact Automatic.Poly.list_map (f := fun (p : List (List ℤ) × List ℤ) (row : List ℤ) => dotL row p.2)
    (Automatic.Poly.comp (f := fun p : List ℤ × List ℤ => dotL p.1 p.2)
      (g := fun x : (List (List ℤ) × List ℤ) × List ℤ => (x.2, x.1.2)) dotL_poly (by fun_prop)) (by fun_prop)
theorem boxOK_poly : Automatic.Poly (fun p : List ℤ × List ℤ × List ℤ => boxOK p.1 p.2.1 p.2.2) := by
  unfold boxOK; fun_prop
theorem blk_poly : Automatic.Poly (fun p : ℕ × List ℤ × ℕ => blk p.1 p.2.1 p.2.2) := by
  unfold blk; fun_prop
@[fun_prop] theorem p_vadd {f g : α → List ℤ} (hf : Automatic.Poly f) (hg : Automatic.Poly g) :
    Automatic.Poly (fun x => vadd (f x) (g x)) := Automatic.Poly.comp (f := fun p : List ℤ × List ℤ => vadd p.1 p.2) vadd_poly (Automatic.Poly.pair hf hg)
@[fun_prop] theorem p_smulL {f : α → ℤ} {g : α → List ℤ} (hf : Automatic.Poly f) (hg : Automatic.Poly g) :
    Automatic.Poly (fun x => smulL (f x) (g x)) := Automatic.Poly.comp (f := fun p : ℤ × List ℤ => smulL p.1 p.2) smulL_poly (Automatic.Poly.pair hf hg)
@[fun_prop] theorem p_dotL {f g : α → List ℤ} (hf : Automatic.Poly f) (hg : Automatic.Poly g) :
    Automatic.Poly (fun x => dotL (f x) (g x)) := Automatic.Poly.comp (f := fun p : List ℤ × List ℤ => dotL p.1 p.2) dotL_poly (Automatic.Poly.pair hf hg)
@[fun_prop] theorem p_sumAbs {f : α → List ℤ} (hf : Automatic.Poly f) :
    Automatic.Poly (fun x => sumAbs (f x)) := Automatic.Poly.comp (f := fun p : List ℤ => sumAbs p) sumAbs_poly hf
@[fun_prop] theorem p_mvL {f : α → List (List ℤ)} {g : α → List ℤ} (hf : Automatic.Poly f) (hg : Automatic.Poly g) :
    Automatic.Poly (fun x => mvL (f x) (g x)) := Automatic.Poly.comp (f := fun p : List (List ℤ) × List ℤ => mvL p.1 p.2) mvL_poly (Automatic.Poly.pair hf hg)
@[fun_prop] theorem p_boxOK {f g h : α → List ℤ} (hf : Automatic.Poly f) (hg : Automatic.Poly g) (hh : Automatic.Poly h) :
    Automatic.Poly (fun x => boxOK (f x) (g x) (h x)) :=
  Automatic.Poly.comp (f := fun p : List ℤ × List ℤ × List ℤ => boxOK p.1 p.2.1 p.2.2) boxOK_poly (Automatic.Poly.pair hf (Automatic.Poly.pair hg hh))
@[fun_prop] theorem p_blk {f : α → ℕ} {g : α → List ℤ} {h : α → ℕ} (hf : Automatic.Poly f) (hg : Automatic.Poly g) (hh : Automatic.Poly h) :
    Automatic.Poly (fun x => blk (f x) (g x) (h x)) :=
  Automatic.Poly.comp (f := fun p : ℕ × List ℤ × ℕ => blk p.1 p.2.1 p.2.2) blk_poly (Automatic.Poly.pair hf (Automatic.Poly.pair hg hh))
end
theorem kList_poly : Automatic.Poly kList := by unfold kList; fun_prop
@[fun_prop] theorem p_kList {α : Type} [Coding α] {f : α → Arg} (hf : Automatic.Poly f) :
    Automatic.Poly (fun x => kList (f x)) := Automatic.Poly.comp kList_poly hf
theorem kn_poly : Automatic.Poly kn := by unfold kn; fun_prop
@[fun_prop] theorem p_kn {α : Type} [Coding α] {f : α → Arg} (hf : Automatic.Poly f) :
    Automatic.Poly (fun x => kn (f x)) := Automatic.Poly.comp kn_poly hf
theorem rngZ_poly : Automatic.Poly rngZ := by unfold rngZ; fun_prop
@[fun_prop] theorem p_rngZ {α : Type} [Coding α] {f : α → Arg} (hf : Automatic.Poly f) :
    Automatic.Poly (fun x => rngZ (f x)) := Automatic.Poly.comp rngZ_poly hf
theorem cubeStep_poly : Automatic.Poly (fun p : Arg × List (List ℤ) => cubeStep p.1 p.2) := by
  unfold cubeStep; fun_prop
theorem okD_poly : Automatic.Poly (fun p : Arg × ℕ × List ℤ => okD p.1 p.2.1 p.2.2) := by
  unfold okD; fun_prop
theorem okB_poly : Automatic.Poly (fun p : Arg × ℕ × List ℤ => okB p.1 p.2.1 p.2.2) := by
  unfold okB; fun_prop
theorem costW_poly : Automatic.Poly (fun p : Arg × List (List ℤ) => costW p.1 p.2) := by
  unfold costW; fun_prop
@[fun_prop] theorem p_costW {α : Type} [Coding α] {f : α → Arg} {g : α → List (List ℤ)}
    (hf : Automatic.Poly f) (hg : Automatic.Poly g) :
    Automatic.Poly (fun x => costW (f x) (g x)) := Automatic.Poly.comp (f := fun p : Arg × List (List ℤ) => costW p.1 p.2) costW_poly (Automatic.Poly.pair hf hg)
theorem keep_poly : Automatic.Poly (fun p : Arg × Ent => keep p.1 p.2) := by
  unfold keep; fun_prop
theorem eqZ_poly : Automatic.Poly (fun p : List ℤ × List ℤ => eqZ p.1 p.2) := by
  unfold eqZ; fun_prop
@[fun_prop] theorem p_eqZ {α : Type} [Coding α] {f g : α → List ℤ}
    (hf : Automatic.Poly f) (hg : Automatic.Poly g) :
    Automatic.Poly (fun x => eqZ (f x) (g x)) := Automatic.Poly.comp (f := fun p : List ℤ × List ℤ => eqZ p.1 p.2) eqZ_poly (Automatic.Poly.pair hf hg)
theorem beats_poly : Automatic.Poly (fun p : Arg × (Ent × ℕ) × (Ent × ℕ) => beats p.1 p.2.1 p.2.2) := by
  unfold beats; fun_prop
@[fun_prop] theorem p_beats {α : Type} [Coding α] {f : α → Arg} {g h : α → Ent × ℕ}
    (hf : Automatic.Poly f) (hg : Automatic.Poly g) (hh : Automatic.Poly h) :
    Automatic.Poly (fun x => beats (f x) (g x) (h x)) :=
  Automatic.Poly.comp (f := fun p : Arg × (Ent × ℕ) × (Ent × ℕ) => beats p.1 p.2.1 p.2.2) beats_poly (Automatic.Poly.pair hf (Automatic.Poly.pair hg hh))
end FourBlockIP350.NF.DP
namespace FourBlockIP350.NF.DP
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic FourBlockIP350.Main FourBlockIP350.NF
theorem enc_list_bound {β : Type} [Coding β] (l : List β) (E : ℕ)
    (h : ∀ x ∈ l, (enc x).length ≤ E) : (enc l).length ≤ l.length * (2 * E + 1) :=
  EncodedList.length_bound enc l E h
theorem len_le_enc {β : Type} [Coding β] (l : List β) : l.length ≤ (enc l).length :=
  EncodedList.length_le enc l
theorem mem_enc_le {β : Type} [Coding β] {l : List β} {x : β} (h : x ∈ l) :
    (enc x).length ≤ (enc l).length := EncodedList.member_length enc l x h
theorem enc_pair_len {β γ : Type} [Coding β] [Coding γ] (x : β × γ) :
    (enc x).length = 2 * (enc x.1).length + 1 + (enc x.2).length := encodePair_length enc enc x
theorem enc_nat_len (n : ℕ) : (enc n).length = n.size := Nat.size_eq_bits_len n
theorem enc_int_len (z : ℤ) : (enc z).length = 3 + z.natAbs.size := by
  show (Signed.encode z).length = _
  rw [Signed.encode_length, Nat.size_eq_bits_len]
theorem size_le_self (n : ℕ) : n.size ≤ n := Nat.size_le.2 Nat.lt_two_pow_self
theorem pbound {β γ : Type} [Coding β] [Coding γ] {f : β → γ} (hf : Automatic.Poly f) (a : β) :
    (enc (f a)).length ≤ (hf.program.sizeBound).eval (enc a).length :=
  hf.program.length_bound a
def cubeInv (a : Arg) (k : ℕ) (L : List (List ℤ)) : Prop :=
  L.length ≤ a.2.2.2.2.length + 1 ∧ ∀ v ∈ L, v.length ≤ k ∧ ∀ x ∈ v, x ∈ rngZ a
theorem cubeInv_step (a : Arg) (k : ℕ) (L : List (List ℤ)) (h : cubeInv a k L) :
    cubeInv a (k + 1) (cubeStep a L) := by
  refine ⟨?_, ?_⟩
  · unfold cubeStep; rw [List.length_take]; omega
  · intro v hv
    unfold cubeStep at hv
    have hv' := List.mem_of_mem_take hv
    rw [List.mem_flatMap] at hv'
    obtain ⟨u, hu, hvu⟩ := hv'
    rw [List.mem_map] at hvu
    obtain ⟨x, hx, rfl⟩ := hvu
    obtain ⟨h1, h2⟩ := h.2 u hu
    refine ⟨by simp; omega, ?_⟩
    intro y hy
    rcases List.mem_cons.1 hy with rfl | hy
    · exact hx
    · exact h2 y hy
theorem cubeInv_fold (a : Arg) : ∀ (l : List ℤ) (k : ℕ) (L : List (List ℤ)), cubeInv a k L →
    cubeInv a (k + l.length) (l.foldl (fun L _ => cubeStep a L) L)
  | [], k, L, h => by simpa using h
  | x :: l, k, L, h => by
    rw [List.foldl_cons, List.length_cons, show k + (l.length + 1) = (k + 1) + l.length by omega]
    exact cubeInv_fold a l (k + 1) _ (cubeInv_step a k L h)
theorem cube_bound_of_inv (a : Arg) (k : ℕ) (L : List (List ℤ)) (h : cubeInv a k L) :
    (enc L).length ≤ (a.2.2.2.2.length + 1) * (2 * (k * (2 * (enc (rngZ a)).length + 1)) + 1) := by
  have h1 := enc_list_bound L (k * (2 * (enc (rngZ a)).length + 1)) (by
    intro v hv
    obtain ⟨hl, hm⟩ := h.2 v hv
    have := enc_list_bound v (enc (rngZ a)).length (fun x hx => mem_enc_le (hm x hx))
    calc (enc v).length ≤ v.length * (2 * (enc (rngZ a)).length + 1) := this
      _ ≤ _ := Nat.mul_le_mul_right _ hl)
  exact h1.trans (Nat.mul_le_mul_right _ h.1)
theorem pad_poly : Automatic.Poly (fun a : Arg => a.2.2.2.2) := by fun_prop
theorem cube_poly : Automatic.Poly cube := by
  unfold cube
  refine FptBridge.poly_foldl (op := fun (a : Arg) (L : List (List ℤ)) (_ : ℤ) => cubeStep a L)
    (xs := kList) (g0 := fun _ => [[]])
    (Automatic.Poly.comp (f := fun p : Arg × List (List ℤ) => cubeStep p.1 p.2) cubeStep_poly
      (g := fun p : Arg × (List (List ℤ) × ℤ) => (p.1, p.2.1)) (by fun_prop))
    kList_poly (Automatic.Poly.const _)
    ((pad_poly.program.sizeBound + 1) *
      (2 * (kList_poly.program.sizeBound * (2 * rngZ_poly.program.sizeBound + 1)) + 1)) ?_
  intro a pre suf hxs
  have hinv := cubeInv_fold a pre 0 [[]] ⟨by simp, by simp⟩
  have hb := cube_bound_of_inv a _ _ hinv
  have hpre : pre.length ≤ (kList a).length := by rw [hxs, List.length_append]; omega
  have e1 := pbound pad_poly a
  have e2 := pbound kList_poly a
  have e3 := pbound rngZ_poly a
  have l1 := len_le_enc a.2.2.2.2
  have l2 := len_le_enc (kList a)
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one, Polynomial.eval_ofNat]
  refine hb.trans ?_
  simp only [zero_add] at *
  gcongr <;> omega
@[fun_prop] theorem p_cube {α : Type} [Coding α] {f : α → Arg} (hf : Automatic.Poly f) :
    Automatic.Poly (fun x => cube (f x)) := Automatic.Poly.comp cube_poly hf
theorem univ_poly : Automatic.Poly univ := by unfold univ; fun_prop
@[fun_prop] theorem p_univ {α : Type} [Coding α] {f : α → Arg} (hf : Automatic.Poly f) :
    Automatic.Poly (fun x => univ (f x)) := Automatic.Poly.comp univ_poly hf
@[fun_prop] theorem p_okD {α : Type} [Coding α] {f : α → Arg} {g : α → ℕ} {h : α → List ℤ}
    (hf : Automatic.Poly f) (hg : Automatic.Poly g) (hh : Automatic.Poly h) :
    Automatic.Poly (fun x => okD (f x) (g x) (h x)) :=
  Automatic.Poly.comp (f := fun p : Arg × ℕ × List ℤ => okD p.1 p.2.1 p.2.2) okD_poly
    (Automatic.Poly.pair hf (Automatic.Poly.pair hg hh))
@[fun_prop] theorem p_okB {α : Type} [Coding α] {f : α → Arg} {g : α → ℕ} {h : α → List ℤ}
    (hf : Automatic.Poly f) (hg : Automatic.Poly g) (hh : Automatic.Poly h) :
    Automatic.Poly (fun x => okB (f x) (g x) (h x)) :=
  Automatic.Poly.comp (f := fun p : Arg × ℕ × List ℤ => okB p.1 p.2.1 p.2.2) okB_poly
    (Automatic.Poly.pair hf (Automatic.Poly.pair hg hh))
theorem cand_poly : Automatic.Poly (fun p : Arg × ℕ => cand p.1 p.2) := by unfold cand; fun_prop
@[fun_prop] theorem p_cand {α : Type} [Coding α] {f : α → Arg} {g : α → ℕ}
    (hf : Automatic.Poly f) (hg : Automatic.Poly g) :
    Automatic.Poly (fun x => cand (f x) (g x)) :=
  Automatic.Poly.comp (f := fun p : Arg × ℕ => cand p.1 p.2) cand_poly (Automatic.Poly.pair hf hg)
theorem push_poly : Automatic.Poly (fun p : Arg × ℕ × List Ent => push p.1 p.2.1 p.2.2) := by
  unfold push; fun_prop
@[fun_prop] theorem p_keep {α : Type} [Coding α] {f : α → Arg} {g : α → Ent}
    (hf : Automatic.Poly f) (hg : Automatic.Poly g) :
    Automatic.Poly (fun x => keep (f x) (g x)) :=
  Automatic.Poly.comp (f := fun p : Arg × Ent => keep p.1 p.2) keep_poly (Automatic.Poly.pair hf hg)
theorem dedup_poly : Automatic.Poly (fun p : Arg × List Ent => dedup p.1 p.2) := by
  unfold dedup; fun_prop
theorem step_poly : Automatic.Poly (fun p : Arg × (List Ent × ℕ) => step p.1 p.2.1 p.2.2) := by
  unfold step
  have h1 : Automatic.Poly (fun p : Arg × (List Ent × ℕ) => (push p.1 p.2.2 p.2.1).filter (keep p.1)) :=
    Automatic.Poly.list_filter (f := fun (p : Arg × (List Ent × ℕ)) (e : Ent) => keep p.1 e) (by fun_prop)
      (Automatic.Poly.comp (f := fun p : Arg × ℕ × List Ent => push p.1 p.2.1 p.2.2) push_poly
        (g := fun p : Arg × (List Ent × ℕ) => (p.1, p.2.2, p.2.1)) (by fun_prop))
  have h2 := Automatic.Poly.comp (f := fun p : Arg × List Ent => dedup p.1 p.2) dedup_poly
    (Automatic.Poly.pair (Automatic.Poly.fst) h1)
  exact p_take h2 (by fun_prop)
end FourBlockIP350.NF.DP
namespace FourBlockIP350.NF.DP
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic FourBlockIP350.Main FourBlockIP350.NF
def tabInv (a : Arg) (k : ℕ) (T : List Ent) : Prop :=
  T.length ≤ a.2.2.2.2.length + 1 ∧ ∀ e ∈ T, e.1.1.length ≤ kn a ∧
    (∀ x ∈ e.1.1, x.natAbs ≤ a.2.2.2.2.length) ∧ e.1.2 ≤ a.2.2.2.1 ∧ e.2.length ≤ k ∧
    ∀ v ∈ e.2, v ∈ univ a
theorem tabInv_step (a : Arg) (k : ℕ) (T : List Ent) (i : ℕ) (h : tabInv a k T) :
    tabInv a (k + 1) (step a T i) := by
  refine ⟨?_, ?_⟩
  · unfold step; rw [List.length_take]; omega
  · intro e he
    unfold step at he
    have he1 := mem_dedup (List.mem_of_mem_take he)
    have hk := keep_spec (List.of_mem_filter he1)
    obtain ⟨e0, he0, v, hv, rfl⟩ := mem_push (List.mem_of_mem_filter he1)
    obtain ⟨h1, -, -, h4, h5⟩ := h.2 e0 he0
    refine ⟨?_, hk.2, hk.1, ?_, ?_⟩
    · show (vadd _ _).length ≤ _
      rw [vadd_length]; exact (min_le_left _ _).trans h1
    · show e0.2.length + 1 ≤ k + 1; omega
    · intro w hw
      rcases List.mem_cons.1 hw with rfl | hw
      · exact cand_sub hv
      · exact h5 w hw
theorem tabInv_fold (a : Arg) : ∀ (l : List ℕ) (k : ℕ) (T : List Ent), tabInv a k T →
    tabInv a (k + l.length) (l.foldl (step a) T)
  | [], k, T, h => by simpa using h
  | x :: l, k, T, h => by
    rw [List.foldl_cons, List.length_cons, show k + (l.length + 1) = (k + 1) + l.length by omega]
    exact tabInv_fold a l (k + 1) _ (tabInv_step a k T x h)
theorem tabInv_init (a : Arg) : tabInv a 0 (init a) := by
  refine ⟨by simp [init], ?_⟩
  intro e he
  simp only [init, List.mem_singleton] at he
  subst he
  refine ⟨by simp [kn], ?_, by simp, by simp, by simp⟩
  intro x hx
  simp only [List.mem_map] at hx
  obtain ⟨_, _, rfl⟩ := hx
  simp
theorem ent_bound (a : Arg) (k : ℕ) (e : Ent) (h1 : e.1.1.length ≤ kn a)
    (h2 : ∀ x ∈ e.1.1, x.natAbs ≤ a.2.2.2.2.length) (h3 : e.1.2 ≤ a.2.2.2.1) (h4 : e.2.length ≤ k)
    (h5 : ∀ v ∈ e.2, v ∈ univ a) :
    (enc e).length ≤ 2 * (2 * (kn a * (2 * (3 + a.2.2.2.2.length) + 1)) + 1 + (enc a.2.2.2.1).length)
      + 1 + k * (2 * (enc (univ a)).length + 1) := by
  rw [enc_pair_len, enc_pair_len]
  have hs : (enc e.1.1).length ≤ kn a * (2 * (3 + a.2.2.2.2.length) + 1) := by
    refine (enc_list_bound _ (3 + a.2.2.2.2.length) (fun x hx => ?_)).trans (Nat.mul_le_mul_right _ h1)
    rw [enc_int_len]
    have := size_le_self x.natAbs
    have := h2 x hx
    omega
  have hu : (enc e.1.2).length ≤ (enc a.2.2.2.1).length := by
    rw [enc_nat_len, enc_nat_len]; exact Nat.size_le_size h3
  have hw : (enc e.2).length ≤ k * (2 * (enc (univ a)).length + 1) :=
    (enc_list_bound _ _ (fun v hv => mem_enc_le (h5 v hv))).trans (Nat.mul_le_mul_right _ h4)
  omega
theorem nList_poly : Automatic.Poly nList := by unfold nList; fun_prop
theorem init_poly : Automatic.Poly init := by unfold init; fun_prop
theorem G_poly : Automatic.Poly (fun a : Arg => a.2.2.2.1) := by fun_prop
theorem table_poly : Automatic.Poly table := by
  unfold table
  refine FptBridge.poly_foldl (op := fun (a : Arg) (T : List Ent) (i : ℕ) => step a T i)
    (xs := nList) (g0 := init) step_poly nList_poly init_poly
    ((pad_poly.program.sizeBound + 1) *
      (2 * (2 * (2 * (kList_poly.program.sizeBound * (2 * (3 + pad_poly.program.sizeBound) + 1)) + 1
        + G_poly.program.sizeBound) + 1 + nList_poly.program.sizeBound *
          (2 * univ_poly.program.sizeBound + 1)) + 1)) ?_
  intro a pre suf hxs
  have hinv := tabInv_fold a pre 0 (init a) (tabInv_init a)
  rw [zero_add] at hinv
  have hpre : pre.length ≤ (nList a).length := by rw [hxs, List.length_append]; omega
  have hT := enc_list_bound _ _ (fun e he => ent_bound a pre.length e (hinv.2 e he).1 (hinv.2 e he).2.1
    (hinv.2 e he).2.2.1 (hinv.2 e he).2.2.2.1 (hinv.2 e he).2.2.2.2)
  have e1 := pbound pad_poly a
  have e2 := pbound kList_poly a
  have e3 := pbound G_poly a
  have e4 := pbound univ_poly a
  have e5 := pbound nList_poly a
  have l1 := len_le_enc a.2.2.2.2
  have l2 := len_le_enc (kList a)
  have l3 := len_le_enc (nList a)
  have hkn : kn a = (kList a).length := rfl
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one, Polynomial.eval_ofNat]
  refine hT.trans ?_
  refine (Nat.mul_le_mul_right _ hinv.1).trans ?_
  gcongr <;> omega
theorem final_poly : Automatic.Poly final := by
  unfold final
  exact Automatic.Poly.list_filter
    (f := fun (_ : Arg) (e : Ent) => (e.1.1.filter (fun x => !decide (x = 0))).isEmpty)
    (by fun_prop) table_poly
theorem best_poly : Automatic.Poly best := by
  unfold best
  have hf := final_poly
  fun_prop
theorem bsDP_poly : Automatic.Poly bsDP := by
  unfold bsDP
  have hb := best_poly
  fun_prop
end FourBlockIP350.NF.DP
namespace FourBlockIP350.NF.DP
open FourBlockIP350.Main FourBlockIP350.NF
open scoped BigOperators
def full (R : List ℤ) : ℕ → List (List ℤ)
  | 0 => [[]]
  | j + 1 => (full R j).flatMap (fun v => R.map (fun x => x :: v))
theorem mem_full (R : List ℤ) : ∀ (j : ℕ) (v : List ℤ), v ∈ full R j ↔ v.length = j ∧ ∀ x ∈ v, x ∈ R
  | 0, v => by
    simp only [full, List.mem_singleton]
    constructor
    · rintro rfl; simp
    · rintro ⟨h, -⟩; exact List.eq_nil_of_length_eq_zero h
  | j + 1, v => by
    simp only [full, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨u, hu, x, hx, rfl⟩
      obtain ⟨h1, h2⟩ := (mem_full R j u).1 hu
      refine ⟨by simp [h1], ?_⟩
      intro y hy
      rcases List.mem_cons.1 hy with rfl | hy
      · exact hx
      · exact h2 y hy
    · rintro ⟨h1, h2⟩
      match v, h1 with
      | x :: u, h1 =>
        refine ⟨u, (mem_full R j u).2 ⟨by simpa using h1, fun y hy => h2 y (by simp [hy])⟩, x,
          h2 x (by simp), rfl⟩
theorem length_full (R : List ℤ) : ∀ j : ℕ, (full R j).length = R.length ^ j
  | 0 => by simp [full]
  | j + 1 => by
    simp only [full, List.length_flatMap, List.length_map]
    rw [List.map_const', List.sum_replicate, length_full R j, pow_succ]
    simp [mul_comm]
theorem eqZ_iff (s t : List ℤ) : eqZ s t = true ↔ s = t := by
  induction s generalizing t with
  | nil => cases t <;> simp [eqZ]
  | cons x s ih =>
    cases t with
    | nil => simp [eqZ]
    | cons y t =>
      have := ih t
      simp only [eqZ, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at this ⊢
      simp only [List.length_cons, add_left_inj, List.zip_cons_cons, List.filter_cons,
        List.cons.injEq]
      by_cases hxy : x = y
      · subst hxy; simpa [List.filter_eq_nil_iff] using this
      · simp [hxy]
theorem mem_zip_range {β : Type} {P : List β} {x : β} {j : ℕ}
    (h : (x, j) ∈ P.zip (List.range P.length)) : P[j]? = some x := by
  rw [List.mem_iff_getElem] at h
  obtain ⟨m, hm, he⟩ := h
  simp only [List.getElem_zip, List.getElem_range, Prod.mk.injEq] at he
  obtain ⟨h1, rfl⟩ := he
  simp only [List.length_zip, List.length_range, min_self] at hm
  rw [List.getElem?_eq_getElem hm, h1]
theorem mem_zip_range' {β : Type} {P : List β} {x : β} (h : x ∈ P) :
    ∃ j, (x, j) ∈ P.zip (List.range P.length) := by
  rw [List.mem_iff_getElem] at h
  obtain ⟨m, hm, rfl⟩ := h
  refine ⟨m, ?_⟩
  rw [List.mem_iff_getElem]
  refine ⟨m, by simp [hm], ?_⟩
  simp
theorem beats_iff (a : Arg) (q' q : Ent × ℕ) : beats a q' q = true ↔
    q'.1.1 = q.1.1 ∧ (costW a q'.1.2 < costW a q.1.2 ∨
      (costW a q'.1.2 = costW a q.1.2 ∧ q'.2 < q.2)) := by
  unfold beats
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, eqZ_iff]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨Prod.ext h1 h2, h3⟩
  · rintro ⟨h1, h3⟩; exact ⟨⟨by rw [h1], by rw [h1]⟩, h3⟩
theorem dedup_dom (a : Arg) (P : List Ent) (p : Ent) (hp : p ∈ P) :
    ∃ q ∈ dedup a P, q.1 = p.1 ∧ costW a q.2 ≤ costW a p.2 := by
  classical
  set Z := P.zip (List.range P.length) with hZ
  obtain ⟨j, hj⟩ := mem_zip_range' hp
  set S := (Z.filter (fun q => decide (q.1.1 = p.1))).toFinset with hS
  have hpS : (p, j) ∈ S := by
    rw [hS, List.mem_toFinset, List.mem_filter]; exact ⟨hj, by simp⟩
  obtain ⟨q1, hq1, hmin1⟩ := S.exists_min_image (fun q => costW a q.1.2) ⟨_, hpS⟩
  set S' := S.filter (fun q => costW a q.1.2 = costW a q1.1.2) with hS'
  have hq1S' : q1 ∈ S' := by simp [hS', hq1]
  obtain ⟨q, hq, hmin2⟩ := S'.exists_min_image (fun q => q.2) ⟨_, hq1S'⟩
  have hqS : q ∈ S := (Finset.mem_filter.1 hq).1
  have hqc : costW a q.1.2 = costW a q1.1.2 := (Finset.mem_filter.1 hq).2
  have hqZ : q ∈ Z := by
    have := hqS; simp only [hS, List.mem_toFinset, List.mem_filter] at this; exact this.1
  have hqk : q.1.1 = p.1 := by
    have := hqS; simp only [hS, List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at this
    exact this.2
  refine ⟨q.1, ?_, hqk, ?_⟩
  · unfold dedup
    rw [List.mem_map]
    refine ⟨q, ?_, rfl⟩
    rw [List.mem_filter]
    refine ⟨hqZ, ?_⟩
    rw [List.isEmpty_iff, List.filter_eq_nil_iff]
    intro q' hq' hb
    rw [beats_iff] at hb
    obtain ⟨hk, hc⟩ := hb
    have hq'S : q' ∈ S := by
      simp only [hS, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
      exact ⟨hq', hk.trans hqk⟩
    rcases hc with hc | ⟨hc, hi⟩
    · have := hmin1 q' hq'S; omega
    · have hq'S' : q' ∈ S' := by
        rw [hS', Finset.mem_filter]; exact ⟨hq'S, hc.trans hqc⟩
      have := hmin2 q' hq'S'; omega
  · have := hmin1 _ hpS
    simp only at this
    omega
theorem dedup_nodup (a : Arg) (P : List Ent) : ((dedup a P).map Prod.fst).Nodup := by
  classical
  unfold dedup
  rw [List.map_map]
  set Z := P.zip (List.range P.length) with hZ
  have hZn : Z.Nodup := by
    have : (Z.map Prod.snd).Nodup := by
      rw [hZ, List.map_snd_zip (by simp)]; exact List.nodup_range
    exact List.Nodup.of_map _ this
  refine List.Nodup.map_on ?_ (List.Nodup.filter _ hZn)
  intro x hx y hy hxy
  simp only [Function.comp] at hxy
  rw [List.mem_filter, List.isEmpty_iff, List.filter_eq_nil_iff] at hx hy
  have hxb := hx.2 y hy.1
  have hyb := hy.2 x hx.1
  rw [beats_iff] at hxb hyb
  simp only [not_and, not_or] at hxb hyb
  have h1 := hxb hxy.symm
  have h2 := hyb hxy
  have hc : costW a x.1.2 = costW a y.1.2 := by
    have := h1.1; have := h2.1; omega
  have hi : x.2 = y.2 := by
    have := h1.2 hc.symm; have := h2.2 hc; omega
  have ex := mem_zip_range (x := x.1) (j := x.2) hx.1
  have ey := mem_zip_range (x := y.1) (j := y.2) hy.1
  rw [hi, ey] at ex
  exact Prod.ext (Option.some.inj ex).symm hi
theorem best_spec (a : Arg) (h : final a ≠ []) :
    best a ∈ final a ∧ ∀ e ∈ final a, costW a (best a).2 ≤ costW a e.2 := by
  classical
  obtain ⟨e0, he0⟩ := List.exists_mem_of_ne_nil _ h
  obtain ⟨m, hm, hmin⟩ := (final a).toFinset.exists_min_image (fun e => costW a e.2)
    ⟨e0, List.mem_toFinset.2 he0⟩
  set M := (final a).filter (fun e =>
    ((final a).filter (fun e' => decide (costW a e'.2 < costW a e.2))).isEmpty) with hM
  have hmM : m ∈ M := by
    rw [hM, List.mem_filter]
    refine ⟨List.mem_toFinset.1 hm, ?_⟩
    rw [List.isEmpty_iff, List.filter_eq_nil_iff]
    intro e' he'
    have := hmin e' (List.mem_toFinset.2 he')
    simp only [decide_eq_true_eq, not_lt]; exact this
  have hne : M ≠ [] := List.ne_nil_of_mem hmM
  have hb : best a = M.head hne := by
    unfold best
    rw [← hM, List.head?_eq_some_head hne]
    rfl
  have hbM : best a ∈ M := hb ▸ List.head_mem hne
  rw [hM, List.mem_filter, List.isEmpty_iff, List.filter_eq_nil_iff] at hbM
  refine ⟨hbM.1, fun e he => ?_⟩
  have := hbM.2 e he
  simp only [decide_eq_true_eq, not_lt] at this
  exact this
theorem zip_map_map {γ : Type} (L : List γ) (f g : γ → ℤ) :
    (L.map f).zip (L.map g) = L.map (fun x => (f x, g x)) := by
  induction L with
  | nil => rfl
  | cons x L ih => simp [ih]
theorem dotL_map_map {γ : Type} (L : List γ) (f g : γ → ℤ) :
    dotL (L.map f) (L.map g) = (L.map (fun x => f x * g x)).sum := by
  unfold dotL; rw [zip_map_map, List.map_map]; rfl
theorem vadd_map_map {γ : Type} (L : List γ) (f g : γ → ℤ) :
    vadd (L.map f) (L.map g) = L.map (fun x => f x + g x) := by
  unfold vadd; rw [zip_map_map, List.map_map]; rfl
theorem smulL_map {γ : Type} (L : List γ) (t : ℤ) (f : γ → ℤ) :
    smulL t (L.map f) = L.map (fun x => t * f x) := by
  unfold smulL; rw [List.map_map]; rfl
theorem dotL_finRange {K : ℕ} (f g : Fin K → ℤ) :
    dotL ((List.finRange K).map f) ((List.finRange K).map g) = ∑ c, f c * g c := by
  rw [dotL_map_map, Fin.sum_univ_def]
theorem mvL_matL {K : ℕ} (M : Matrix (Fin K) (Fin K) ℤ) (h : Fin K → ℤ) :
    mvL (matL M) ((List.finRange K).map h) = (List.finRange K).map (fun r => ∑ c, M r c * h c) := by
  unfold mvL matL
  rw [List.map_map]
  apply List.map_congr_left
  intro r _
  simp only [Function.comp]
  exact dotL_finRange _ _
theorem sumAbs_finRange {K : ℕ} (h : Fin K → ℤ) :
    sumAbs ((List.finRange K).map h) = ∑ c, |h c| := by
  unfold sumAbs; rw [List.map_map, Fin.sum_univ_def]; rfl
theorem sumAbs_nonneg (v : List ℤ) : 0 ≤ sumAbs v := by
  unfold sumAbs
  exact List.sum_nonneg (fun x hx => by
    rw [List.mem_map] at hx; obtain ⟨y, -, rfl⟩ := hx; exact abs_nonneg y)
theorem abs_le_sumAbs {v : List ℤ} {x : ℤ} (h : x ∈ v) : |x| ≤ sumAbs v := by
  induction v with
  | nil => simp at h
  | cons y v ih =>
    unfold sumAbs at ih ⊢
    simp only [List.map_cons, List.sum_cons]
    have := sumAbs_nonneg v
    unfold sumAbs at this
    rcases List.mem_cons.1 h with rfl | h
    · linarith
    · have := ih h; linarith [abs_nonneg y]
theorem dotL_abs_le (Δ : ℤ) (hΔ : 0 ≤ Δ) : ∀ (row v : List ℤ), (∀ x ∈ row, |x| ≤ Δ) →
    |dotL row v| ≤ Δ * sumAbs v
  | [], v, _ => by
    simp only [dotL, List.zip_nil_left, List.map_nil, List.sum_nil, abs_zero]
    exact mul_nonneg hΔ (sumAbs_nonneg v)
  | _ :: _, [], _ => by simp [dotL, sumAbs]
  | x :: row, y :: v, h => by
    have ih := dotL_abs_le Δ hΔ row v (fun z hz => h z (by simp [hz]))
    have hx := h x (by simp)
    have hdot : dotL (x :: row) (y :: v) = x * y + dotL row v := by simp [dotL]
    have hs : sumAbs (y :: v) = |y| + sumAbs v := by simp [sumAbs]
    rw [hdot, hs]
    calc |x * y + dotL row v| ≤ |x * y| + |dotL row v| := abs_add_le _ _
      _ = |x| * |y| + |dotL row v| := by rw [abs_mul]
      _ ≤ Δ * |y| + Δ * sumAbs v := by gcongr
      _ = Δ * (|y| + sumAbs v) := by ring
theorem zip_append_left {β : Type} : ∀ (A B : List ℤ) (c : List β),
    (A ++ B).zip c = A.zip c ++ B.zip (c.drop A.length)
  | [], B, c => by simp
  | _ :: _, _, [] => by simp
  | x :: A, B, y :: c => by
    simp only [List.cons_append, List.zip_cons_cons, List.length_cons, List.drop_succ_cons]
    rw [zip_append_left A B c]
theorem dotL_append (A B c : List ℤ) : dotL (A ++ B) c = dotL A c + dotL B (c.drop A.length) := by
  unfold dotL; rw [zip_append_left]; simp
end FourBlockIP350.NF.DP
namespace FourBlockIP350.NF.DP
open FourBlockIP350.Main FourBlockIP350.NF
open scoped BigOperators
def Bm (a : Arg) (t : ℕ) : List (List ℤ) := a.1.2.2.1.getD t []
def keyR (a : Arg) : List (List ℤ) → List ℤ × ℕ
  | [] => ((kList a).map (fun _ => 0), 0)
  | v :: w => (vadd (keyR a w).1 (mvL (Bm a w.length) v), (keyR a w).2 + (sumAbs v).toNat)
def validR (a : Arg) : List (List ℤ) → Prop
  | [] => True
  | v :: w => validR a w ∧ v ∈ cand a w.length
structure Hyp (a : Arg) (K n Δ : ℕ) : Prop where
  hK : kn a = K
  huniv : ∀ v ∈ univ a, v.length = K
  hrow : ∀ t, ∀ row ∈ Bm a t, ∀ x ∈ row, |x| ≤ (Δ : ℤ)
  hBlen : ∀ t < n, (Bm a t).length = K
  hn : nList a = List.range n
  hpadΔ : Δ * a.2.2.2.1 ≤ a.2.2.2.2.length
  hcount : (2 * (Δ * a.2.2.2.1) + 1) ^ K * (a.2.2.2.1 + 1) ≤ a.2.2.2.2.length
theorem mem_vadd {s t : List ℤ} {x : ℤ} (h : x ∈ vadd s t) : ∃ y ∈ s, ∃ z ∈ t, x = y + z := by
  unfold vadd at h
  rw [List.mem_map] at h
  obtain ⟨p, hp, rfl⟩ := h
  exact ⟨p.1, (List.of_mem_zip hp).1, p.2, (List.of_mem_zip hp).2, rfl⟩
theorem mem_mvL {M : List (List ℤ)} {v : List ℤ} {x : ℤ} (h : x ∈ mvL M v) :
    ∃ row ∈ M, x = dotL row v := by
  unfold mvL at h
  rw [List.mem_map] at h
  obtain ⟨row, hr, rfl⟩ := h
  exact ⟨row, hr, rfl⟩
theorem keyR_bound {a : Arg} {K n Δ : ℕ} (H : Hyp a K n Δ) :
    ∀ w : List (List ℤ), ∀ x ∈ (keyR a w).1, |x| ≤ (Δ : ℤ) * ((keyR a w).2 : ℤ)
  | [], x, hx => by
    simp only [keyR, List.mem_map] at hx
    obtain ⟨_, _, rfl⟩ := hx
    simp [keyR]
  | v :: w, x, hx => by
    simp only [keyR] at hx ⊢
    obtain ⟨y, hy, z, hz, rfl⟩ := mem_vadd hx
    obtain ⟨row, hrow, rfl⟩ := mem_mvL hz
    have h1 := keyR_bound H w y hy
    have h2 := dotL_abs_le (Δ : ℤ) (by positivity) row v (H.hrow _ row hrow)
    have h3 : ((sumAbs v).toNat : ℤ) = sumAbs v := Int.toNat_of_nonneg (sumAbs_nonneg v)
    push_cast
    rw [h3]
    calc |y + dotL row v| ≤ |y| + |dotL row v| := abs_add_le _ _
      _ ≤ _ := by nlinarith
theorem keyR_len {a : Arg} {K n Δ : ℕ} (H : Hyp a K n Δ) :
    ∀ w : List (List ℤ), w.length ≤ n → (keyR a w).1.length = K
  | [], _ => by simp [keyR, ← H.hK, kn]
  | v :: w, hw => by
    simp only [keyR, vadd_length]
    simp only [List.length_cons] at hw
    rw [keyR_len H w (by omega)]
    unfold mvL
    rw [List.length_map, H.hBlen _ (by omega), min_self]
theorem valid_len {a : Arg} {K n Δ : ℕ} (H : Hyp a K n Δ) :
    ∀ w : List (List ℤ), validR a w → ∀ v ∈ w, v.length = K
  | [], _, v, hv => by simp at hv
  | u :: w, hw, v, hv => by
    rcases List.mem_cons.1 hv with rfl | hv
    · exact H.huniv _ (cand_sub hw.2)
    · exact valid_len H w hw.1 v hv
theorem flat_len (K : ℕ) : ∀ w : List (List ℤ), (∀ v ∈ w, v.length = K) →
    (w.reverse.flatMap id).length = K * w.length
  | [], _ => by simp
  | v :: w, h => by
    rw [List.reverse_cons, List.flatMap_append, List.length_append,
      flat_len K w (fun u hu => h u (by simp [hu]))]
    simp [h v (by simp), Nat.mul_succ]
theorem costW_cons (a : Arg) (v : List ℤ) (w : List (List ℤ)) :
    costW a (v :: w) = costW a w + dotL v (a.1.2.2.2.2.2.1.drop (w.reverse.flatMap id).length) := by
  unfold costW
  rw [List.reverse_cons, List.flatMap_append, dotL_append]
  simp
theorem keep_of {a : Arg} {K n Δ : ℕ} (H : Hyp a K n Δ) (w : List (List ℤ))
    (hu : (keyR a w).2 ≤ a.2.2.2.1) (e : Ent) (he : e.1 = keyR a w) : keep a e = true := by
  unfold keep
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff, List.filter_eq_nil_iff]
  rw [he]
  refine ⟨hu, fun x hx => ?_⟩
  have h1 := keyR_bound H w x hx
  have h2 : (Δ : ℤ) * ((keyR a w).2 : ℤ) ≤ (Δ : ℤ) * (a.2.2.2.1 : ℤ) := by
    gcongr
  have h3 : ((Δ * a.2.2.2.1 : ℕ) : ℤ) ≤ (a.2.2.2.2.length : ℤ) := by exact_mod_cast H.hpadΔ
  push_cast at h3
  simp only [not_lt]
  have : (x.natAbs : ℤ) = |x| := Int.natCast_natAbs x
  omega
def Real (a : Arg) (i : ℕ) (T : List Ent) : Prop :=
  ∀ e ∈ T, validR a e.2 ∧ e.2.length = i ∧ e.1 = keyR a e.2 ∧ e.1.2 ≤ a.2.2.2.1
def Dom (a : Arg) (i : ℕ) (T : List Ent) : Prop :=
  ∀ w, validR a w → w.length = i → (keyR a w).2 ≤ a.2.2.2.1 →
    ∃ e ∈ T, e.1 = keyR a w ∧ costW a e.2 ≤ costW a w
def Rb (M : ℕ) : List ℤ := (List.range (2 * M + 1)).map (fun t : ℕ => ((t : ℕ) : ℤ) - ((M : ℕ) : ℤ))
theorem mem_Rb {M : ℕ} {x : ℤ} (h : |x| ≤ (M : ℤ)) : x ∈ Rb M := by
  unfold Rb
  rw [List.mem_map]
  refine ⟨(x + M).toNat, ?_, ?_⟩
  · rw [List.mem_range]; rw [abs_le] at h; omega
  · rw [abs_le] at h; omega
theorem length_Rb (M : ℕ) : (Rb M).length = 2 * M + 1 := by simp [Rb]
theorem step_inv {a : Arg} {K n Δ : ℕ} (H : Hyp a K n Δ) (i : ℕ) (hi : i < n) (T : List Ent)
    (hR : Real a i T) (hD : Dom a i T) :
    Real a (i + 1) (step a T i) ∧ Dom a (i + 1) (step a T i) := by
  set P := (push a i T).filter (keep a) with hP
  have hPR : Real a (i + 1) P := by
    intro e he
    have hk := keep_spec (List.of_mem_filter he)
    obtain ⟨e0, he0, v, hv, rfl⟩ := mem_push (List.mem_of_mem_filter he)
    obtain ⟨r1, r2, r3, -⟩ := hR e0 he0
    refine ⟨⟨r1, by rw [r2]; exact hv⟩, by simp [r2], ?_, hk.1⟩
    simp only [keyR, r2, ← r3]; rfl
  have hlen : (dedup a P).length ≤ a.2.2.2.2.length := by
    have hnd := dedup_nodup a P
    have hsub : (dedup a P).map Prod.fst ⊆ full (Rb (Δ * a.2.2.2.1)) K ×ˢ List.range (a.2.2.2.1 + 1) := by
      intro k hk
      rw [List.mem_map] at hk
      obtain ⟨e, he, rfl⟩ := hk
      obtain ⟨r1, r2, r3, r4⟩ := hPR e (mem_dedup he)
      have hl := keyR_len H e.2 (by omega)
      have hb := keyR_bound H e.2
      rw [← r3] at hl hb
      have : e.1 = (e.1.1, e.1.2) := rfl
      rw [this, List.mem_product]
      refine ⟨(mem_full _ _ _).2 ⟨hl, fun x hx => mem_Rb ?_⟩, List.mem_range.2 (by omega)⟩
      have h1 := hb x hx
      have h2 : (Δ : ℤ) * (e.1.2 : ℤ) ≤ (Δ : ℤ) * (a.2.2.2.1 : ℤ) := by gcongr
      push_cast; linarith
    have := (hnd.subperm hsub).length_le
    rw [List.length_map, List.length_product, length_full, length_Rb, List.length_range] at this
    exact this.trans H.hcount
  have hstep : step a T i = dedup a P := by
    unfold step; rw [← hP]; exact List.take_of_length_le hlen
  rw [hstep]
  refine ⟨fun e he => hPR e (mem_dedup he), ?_⟩
  intro w hw hwl hwu
  match w, hw, hwl with
  | v :: w', hw, hwl =>
    simp only [List.length_cons, add_left_inj] at hwl
    have hu' : (keyR a w').2 ≤ a.2.2.2.1 := by simp only [keyR] at hwu; omega
    obtain ⟨e0, he0, hk0, hc0⟩ := hD w' hw.1 hwl hu'
    obtain ⟨r1, r2, r3, -⟩ := hR e0 he0
    have hvc : v ∈ cand a i := by rw [← hwl]; exact hw.2
    set p : Ent := ((vadd e0.1.1 (mvL (a.1.2.2.1.getD i []) v), e0.1.2 + (sumAbs v).toNat), v :: e0.2)
      with hp
    have hpk : p.1 = keyR a (v :: w') := by
      simp only [hp, keyR, hk0, hwl]; rfl
    have hpP : p ∈ P := by
      rw [hP, List.mem_filter]
      refine ⟨?_, keep_of H (v :: w') hwu p hpk⟩
      unfold push; rw [List.mem_flatMap]
      exact ⟨e0, he0, List.mem_map.2 ⟨v, hvc, rfl⟩⟩
    have hpc : costW a p.2 ≤ costW a (v :: w') := by
      simp only [hp]
      rw [costW_cons, costW_cons]
      have l1 := flat_len K e0.2 (valid_len H _ r1)
      have l2 := flat_len K w' (valid_len H _ hw.1)
      rw [l1, l2, r2, hwl]
      linarith
    obtain ⟨q, hq, hqk, hqc⟩ := dedup_dom a P p hpP
    exact ⟨q, hq, hqk.trans hpk, hqc.trans hpc⟩
theorem table_inv {a : Arg} {K n Δ : ℕ} (H : Hyp a K n Δ) :
    ∀ i ≤ n, Real a i ((List.range i).foldl (step a) (init a)) ∧
      Dom a i ((List.range i).foldl (step a) (init a))
  | 0, _ => by
    refine ⟨?_, ?_⟩
    · intro e he
      simp only [List.range_zero, List.foldl_nil, init, List.mem_singleton] at he
      subst he
      exact ⟨trivial, rfl, rfl, Nat.zero_le _⟩
    · intro w _ hwl _
      rw [List.length_eq_zero_iff] at hwl
      subst hwl
      exact ⟨_, List.mem_singleton.2 rfl, rfl, le_refl _⟩
  | i + 1, hi => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    obtain ⟨h1, h2⟩ := table_inv H i (by omega)
    exact step_inv H i (by omega) _ h1 h2
theorem allZero_iff (s : List ℤ) : (s.filter (fun x => !decide (x = 0))).isEmpty = true ↔ ∀ x ∈ s, x = 0 := by
  simp [List.filter_eq_nil_iff]
theorem final_real {a : Arg} {K n Δ : ℕ} (H : Hyp a K n Δ) (e : Ent) (he : e ∈ final a) :
    validR a e.2 ∧ e.2.length = n ∧ e.1 = keyR a e.2 ∧ e.1.2 ≤ a.2.2.2.1 ∧ ∀ x ∈ e.1.1, x = 0 := by
  unfold final at he
  rw [List.mem_filter, allZero_iff] at he
  have := (table_inv H n le_rfl).1 e (by unfold table at he; rw [H.hn] at he; exact he.1)
  exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2, he.2⟩
theorem final_dom {a : Arg} {K n Δ : ℕ} (H : Hyp a K n Δ) (w : List (List ℤ)) (hw : validR a w)
    (hwl : w.length = n) (hu : (keyR a w).2 ≤ a.2.2.2.1) (hz : ∀ x ∈ (keyR a w).1, x = 0) :
    ∃ e ∈ final a, costW a e.2 ≤ costW a w := by
  obtain ⟨e, he, hk, hc⟩ := (table_inv H n le_rfl).2 w hw hwl hu
  refine ⟨e, ?_, hc⟩
  unfold final table
  rw [H.hn, List.mem_filter, allZero_iff, hk]
  exact ⟨he, hz⟩
end FourBlockIP350.NF.DP
namespace FourBlockIP350.NF.DP
open FourBlockIP350.Main FourBlockIP350.NF
open scoped BigOperators
section
variable {K n : ℕ} (Q : BoundedNFold K n) (z : LocalCol K n → ℤ) (lam : ℤ) (G : ℕ) (pad : List Unit)
def argOf : Arg := (instData Q, vecOf z, lam, G, pad)
theorem kn_argOf : kn (argOf Q z lam G pad) = K := by
  unfold kn kList argOf instData
  simp only [List.length_take, List.length_map]
  have : K ≤ (blockOrder K n).length := by unfold blockOrder; simp
  omega
theorem rngZ_argOf (h : 2 * G + 1 ≤ pad.length) : rngZ (argOf Q z lam G pad) = Rb G := by
  unfold rngZ Rb argOf
  simp only
  congr 1
  rw [show pad.length = (2 * G + 1) + (pad.length - (2 * G + 1)) by omega, List.range_add,
    List.filter_append]
  rw [List.filter_eq_self.2 (by intro t ht; simpa using ht)]
  rw [List.filter_eq_nil_iff.2 (by intro t ht; simp at ht ⊢; omega)]
  simp
theorem cube_argOf (h1 : 2 * G + 1 ≤ pad.length) (h2 : (2 * G + 1) ^ K ≤ pad.length) :
    cube (argOf Q z lam G pad) = full (Rb G) K := by
  have key : ∀ (l : List ℤ) (i : ℕ), i + l.length ≤ K →
      l.foldl (fun L _ => cubeStep (argOf Q z lam G pad) L) (full (Rb G) i) = full (Rb G) (i + l.length) := by
    intro l
    induction l with
    | nil => intro i _; simp
    | cons x l ih =>
      intro i hi
      simp only [List.length_cons] at hi
      rw [List.foldl_cons]
      have hs : cubeStep (argOf Q z lam G pad) (full (Rb G) i) = full (Rb G) (i + 1) := by
        unfold cubeStep
        rw [rngZ_argOf Q z lam G pad h1]
        apply List.take_of_length_le
        show (full (Rb G) (i + 1)).length ≤ _
        rw [length_full, length_Rb]
        refine le_trans ?_ h2
        exact Nat.pow_le_pow_right (by omega) (by omega)
      rw [hs, ih (i + 1) (by omega)]
      simp only [List.length_cons]; congr 1; omega
  unfold cube
  have := key (kList (argOf Q z lam G pad)) 0 (by rw [zero_add]; exact (kn_argOf Q z lam G pad).le)
  rw [zero_add] at this
  rw [show ([[]] : List (List ℤ)) = full (Rb G) 0 from rfl, this, show (kList (argOf Q z lam G pad)).length = K from kn_argOf Q z lam G pad]
theorem kList_len : (kList (argOf Q z lam G pad)).length = K := kn_argOf Q z lam G pad
theorem mem_univ_argOf (h1 : 2 * G + 1 ≤ pad.length) (h2 : (2 * G + 1) ^ K ≤ pad.length)
    (v : List ℤ) : v ∈ univ (argOf Q z lam G pad) ↔ v.length = K ∧ sumAbs v ≤ G := by
  unfold univ
  rw [cube_argOf Q z lam G pad h1 h2, List.mem_filter, mem_full]
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨⟨h, -⟩, hs⟩; exact ⟨h, by simpa [argOf] using hs⟩
  · rintro ⟨h, hs⟩
    refine ⟨⟨h, fun x hx => mem_Rb ((abs_le_sumAbs hx).trans hs)⟩, by simpa [argOf] using hs⟩
theorem Bm_argOf (t : ℕ) (ht : t < n) :
    Bm (argOf Q z lam G pad) t = matL (Q.blocks.B ⟨t, ht⟩) := by
  unfold Bm argOf instData
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using ht)]
  simp [List.getElem_finRange]
theorem Bm_argOf_ge (t : ℕ) (ht : ¬ t < n) : Bm (argOf Q z lam G pad) t = [] := by
  unfold Bm argOf instData
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simpa using ht)]
  rfl
theorem Dm_argOf (t : ℕ) (ht : t < n) :
    (argOf Q z lam G pad).1.2.2.2.1.getD t [] = matL (Q.blocks.D ⟨t, ht⟩) := by
  unfold argOf instData
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using ht)]
  simp [List.getElem_finRange]
end
theorem drop_take_flatten {α : Type} (K : ℕ) : ∀ (L : List (List α)) (t : ℕ),
    (∀ l ∈ L, l.length = K) → (ht : t < L.length) → ((L.flatten.drop (t * K)).take K) = L[t]
  | [], t, _, ht => by simp at ht
  | l :: L, 0, h, _ => by
    simp only [List.flatten_cons, zero_mul, List.drop_zero, List.getElem_cons_zero]
    rw [List.take_append_of_le_length (by rw [h l (by simp)]), List.take_of_length_le (by rw [h l (by simp)])]
  | l :: L, t + 1, h, ht => by
    simp only [List.flatten_cons, List.getElem_cons_succ]
    have hl := h l (by simp)
    rw [List.drop_append, List.drop_eq_nil_of_le (by rw [hl]; nlinarith), List.nil_append, hl,
      show (t + 1) * K - K = t * K by rw [Nat.succ_mul]; omega]
    exact drop_take_flatten K L t (fun l hl => h l (by simp [hl])) (by simpa using ht)
theorem vecOf_eq {K n : ℕ} (f : LocalCol K n → ℤ) :
    vecOf f = ((List.finRange n).map (fun i => (List.finRange K).map (fun c => f (i, c)))).flatten := by
  unfold vecOf localOrder
  rw [List.map_flatMap, List.flatMap_def]
  congr 1
  apply List.map_congr_left
  intro i _
  rw [List.map_map]; rfl
theorem blk_vecOf {K n : ℕ} (f : LocalCol K n → ℤ) (t : ℕ) (ht : t < n) :
    blk K (vecOf f) t = (List.finRange K).map (fun c => f (⟨t, ht⟩, c)) := by
  unfold blk
  rw [vecOf_eq, drop_take_flatten K _ t (by intro l hl; simp at hl; obtain ⟨_, rfl⟩ := hl; simp)
    (by simpa using ht)]
  simp
theorem boxOK_map {γ : Type} (L : List γ) (f1 f2 f3 : γ → ℤ) :
    boxOK (L.map f1) (L.map f2) (L.map f3) = true ↔ ∀ x ∈ L, f1 x ≤ f3 x ∧ f3 x ≤ f2 x := by
  unfold boxOK
  rw [zip_map_map', zip_map_map'']
  simp [List.filter_eq_nil_iff]
where
  zip_map_map' : (L.map f2).zip (L.map f3) = L.map (fun x => (f2 x, f3 x)) := zip_map_map L f2 f3
  zip_map_map'' : (L.map f1).zip (L.map (fun x => (f2 x, f3 x))) =
      L.map (fun x => (f1 x, (f2 x, f3 x))) := by
    induction L with
    | nil => rfl
    | cons x L ih => simp [ih]
end FourBlockIP350.NF.DP
namespace FourBlockIP350.NF.DP
open FourBlockIP350.Main FourBlockIP350.NF
open scoped BigOperators
section
variable {K n : ℕ}
def gb (g : LocalCol K n → ℤ) (t : ℕ) (c : Fin K) : ℤ := if h : t < n then g (⟨t, h⟩, c) else 0
def brick (g : LocalCol K n → ℤ) (t : ℕ) : List ℤ := (List.finRange K).map (gb g t)
def wOf (g : LocalCol K n → ℤ) (i : ℕ) : List (List ℤ) := ((List.range i).map (brick g)).reverse
def gOf (w : List (List ℤ)) : LocalCol K n → ℤ := fun j => ((w.reverse).getD j.1 []).getD j.2 0
theorem wOf_succ (g : LocalCol K n → ℤ) (i : ℕ) : wOf g (i + 1) = brick g i :: wOf g i := by
  simp [wOf, List.range_succ]
theorem wOf_len (g : LocalCol K n → ℤ) (i : ℕ) : (wOf g i).length = i := by simp [wOf]
theorem brick_eq (g : LocalCol K n → ℤ) (t : ℕ) (ht : t < n) :
    brick g t = (List.finRange K).map (fun c => g (⟨t, ht⟩, c)) := by
  unfold brick gb; simp [ht]
theorem sum_flatMap_map {α γ : Type} (l : List α) (f : α → List γ) (h : γ → ℤ) :
    ((l.flatMap f).map h).sum = (l.map (fun x => ((f x).map h).sum)).sum := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [List.flatMap_cons, ih]
theorem sum_localOrder (f : LocalCol K n → ℤ) : ((localOrder K n).map f).sum = ∑ j, f j := by
  unfold localOrder
  rw [sum_flatMap_map, Fintype.sum_prod_type, Fin.sum_univ_def]
  congr 1
  apply List.map_congr_left
  intro i _
  rw [List.map_map, Fin.sum_univ_def]; rfl
theorem flat_wOf (g : LocalCol K n → ℤ) : (wOf g n).reverse.flatMap id = vecOf g := by
  unfold wOf
  rw [List.reverse_reverse, List.flatMap_map, ← List.map_coe_finRange_eq_range, List.flatMap_map]
  unfold vecOf localOrder
  rw [List.map_flatMap]
  apply List.flatMap_congr
  intro i _
  simp only [id, brick_eq g i.val i.isLt, List.map_map]
  rfl
theorem dotL_vecOf (f g : LocalCol K n → ℤ) : dotL (vecOf f) (vecOf g) = ∑ j, f j * g j := by
  unfold vecOf
  rw [dotL_map_map, sum_localOrder]
theorem wOf_gOf (w : List (List ℤ)) (hl : w.length = n) (hK : ∀ v ∈ w, v.length = K) :
    wOf (gOf (K := K) (n := n) w) n = w := by
  unfold wOf
  rw [List.reverse_eq_iff]
  apply List.ext_getElem (by simp [hl])
  intro t h1 h2
  simp only [List.length_map, List.length_range] at h1
  rw [List.getElem_map, List.getElem_range, brick_eq _ t h1]
  have hv : (w.reverse[t]).length = K := hK _ (List.mem_reverse.1 (List.getElem_mem _))
  apply List.ext_getElem (by rw [List.length_map, List.length_finRange, hv])
  intro c hc1 hc2
  simp only [List.getElem_map, gOf, List.getElem_finRange, Fin.cast_mk]
  rw [List.getD_eq_getElem _ _ h2, List.getD_eq_getElem _ _ hc2]
end
section
variable {K n : ℕ} (Q : BoundedNFold K n)
theorem mulVec_none (g : LocalCol K n → ℤ) (r : Fin K) :
    Q.blocks.matrix.mulVec g (none, r) = ∑ t, ∑ c, Q.blocks.B t r c * g (t, c) := by
  simp only [Matrix.mulVec, dotProduct, NFold.matrix, Fintype.sum_prod_type]
theorem mulVec_some (g : LocalCol K n → ℤ) (i : Fin n) (r : Fin K) :
    Q.blocks.matrix.mulVec g (some i, r) = ∑ c, Q.blocks.D i r c * g (i, c) := by
  simp only [Matrix.mulVec, dotProduct, NFold.matrix, Fintype.sum_prod_type, ite_mul, zero_mul]
  rw [Finset.sum_eq_single i]
  · simp
  · intro b _ hb
    apply Finset.sum_eq_zero
    intro c _
    rw [if_neg (Ne.symm hb)]
  · intro h; exact absurd (Finset.mem_univ i) h
theorem mulVec_zero_iff (g : LocalCol K n → ℤ) : Q.blocks.matrix.mulVec g = 0 ↔
    (∀ r, ∑ t, ∑ c, Q.blocks.B t r c * g (t, c) = 0) ∧
      ∀ i r, ∑ c, Q.blocks.D i r c * g (i, c) = 0 := by
  constructor
  · intro h
    refine ⟨fun r => ?_, fun i r => ?_⟩
    · rw [← mulVec_none]; rw [h]; rfl
    · rw [← mulVec_some]; rw [h]; rfl
  · rintro ⟨h1, h2⟩
    funext ⟨o, r⟩
    cases o with
    | none => rw [mulVec_none]; exact h1 r
    | some i => rw [mulVec_some]; exact h2 i r
theorem inBox_iff (z g : LocalCol K n → ℤ) (lam : ℤ) : inBox Q (z + lam • g) ↔
    ∀ j, Q.lower j ≤ z j + lam * g j ∧ z j + lam * g j ≤ Q.upper j := by
  unfold inBox; simp
theorem l1_eq (g : LocalCol K n → ℤ) : l1 g = ∑ t, ∑ c, |g (t, c)| := by
  unfold l1; rw [Fintype.sum_prod_type]
end
end FourBlockIP350.NF.DP
namespace FourBlockIP350.NF.DP
open FourBlockIP350.Main FourBlockIP350.NF
open scoped BigOperators
section
variable {K n : ℕ} (Q : BoundedNFold K n) (z : LocalCol K n → ℤ) (lam : ℤ) (G : ℕ) (pad : List Unit)
theorem brick_cand (h1 : 2 * G + 1 ≤ pad.length) (h2 : (2 * G + 1) ^ K ≤ pad.length)
    (g : LocalCol K n → ℤ) (t : ℕ) (ht : t < n) :
    brick g t ∈ cand (argOf Q z lam G pad) t ↔
      (∑ c, |g (⟨t, ht⟩, c)| ≤ (G : ℤ)) ∧
      (∀ r, ∑ c, Q.blocks.D ⟨t, ht⟩ r c * g (⟨t, ht⟩, c) = 0) ∧
      (∀ c, Q.lower (⟨t, ht⟩, c) ≤ z (⟨t, ht⟩, c) + lam * g (⟨t, ht⟩, c) ∧
        z (⟨t, ht⟩, c) + lam * g (⟨t, ht⟩, c) ≤ Q.upper (⟨t, ht⟩, c)) := by
  unfold cand
  rw [List.mem_filter, mem_univ_argOf Q z lam G pad h1 h2, brick_eq g t ht]
  simp only [List.length_map, List.length_finRange, true_and, Bool.and_eq_true]
  rw [sumAbs_finRange]
  unfold okD okB
  rw [Dm_argOf Q z lam G pad t ht, mvL_matL, kn_argOf]
  have hlo : (argOf Q z lam G pad).1.2.2.2.2.2.2.1 = vecOf Q.lower := rfl
  have hhi : (argOf Q z lam G pad).1.2.2.2.2.2.2.2 = vecOf Q.upper := rfl
  have hz : (argOf Q z lam G pad).2.1 = vecOf z := rfl
  have hl : (argOf Q z lam G pad).2.2.1 = lam := rfl
  rw [hlo, hhi, hz, hl, blk_vecOf _ t ht, blk_vecOf _ t ht, blk_vecOf _ t ht, smulL_map, vadd_map_map,
    boxOK_map]
  simp only [List.isEmpty_iff, List.filter_eq_nil_iff, List.mem_map, List.mem_finRange, true_and,
    forall_exists_index, forall_apply_eq_imp_iff, Bool.not_eq_eq_eq_not, Bool.not_true,
    decide_eq_false_iff_not, not_not, forall_const, implies_true]
theorem valid_wOf (h1 : 2 * G + 1 ≤ pad.length) (h2 : (2 * G + 1) ^ K ≤ pad.length)
    (g : LocalCol K n → ℤ) : ∀ i, validR (argOf Q z lam G pad) (wOf g i) ↔
      ∀ t < i, brick g t ∈ cand (argOf Q z lam G pad) t
  | 0 => by simp [wOf, validR]
  | i + 1 => by
    rw [wOf_succ, validR, valid_wOf h1 h2 g i, wOf_len]
    constructor
    · rintro ⟨ha, hb⟩ t ht
      rcases Nat.lt_succ_iff_lt_or_eq.1 ht with ht | rfl
      · exact ha t ht
      · exact hb
    · intro h; exact ⟨fun t ht => h t (by omega), h i (by omega)⟩
def Bf (t : ℕ) (r c : Fin K) : ℤ := if h : t < n then Q.blocks.B ⟨t, h⟩ r c else 0
theorem keyR_wOf (g : LocalCol K n → ℤ) : ∀ i ≤ n,
    keyR (argOf Q z lam G pad) (wOf g i) =
      ((List.finRange K).map (fun r => ∑ t ∈ Finset.range i, ∑ c, Bf Q t r c * gb g t c),
        ∑ t ∈ Finset.range i, (∑ c, |gb g t c|).toNat)
  | 0, _ => by
    simp only [wOf, List.range_zero, List.map_nil, List.reverse_nil, keyR, Finset.range_zero,
      Finset.sum_empty]
    congr 1
    rw [List.map_const', List.map_const', kList_len, List.length_finRange]
  | i + 1, hi => by
    rw [wOf_succ, keyR, keyR_wOf g i (by omega), wOf_len, Bm_argOf Q z lam G pad i (by omega),
      brick_eq g i (by omega), mvL_matL, vadd_map_map, sumAbs_finRange]
    simp only [Finset.sum_range_succ]
    congr 2
    · funext r
      congr 1
      apply Finset.sum_congr rfl
      intro c _
      simp [Bf, gb, show i < n by omega]
    · congr 2
      funext c
      simp [gb, show i < n by omega]
theorem sum_range_fin (F : ℕ → ℤ) (G' : Fin n → ℤ) (h : ∀ t : Fin n, F t = G' t) :
    ∑ t ∈ Finset.range n, F t = ∑ t, G' t := by
  rw [Finset.sum_range]; exact Finset.sum_congr rfl (fun t _ => h t)
theorem keyR_wOf_zero (g : LocalCol K n → ℤ) :
    (∀ x ∈ (keyR (argOf Q z lam G pad) (wOf g n)).1, x = 0) ↔
      ∀ r, ∑ t, ∑ c, Q.blocks.B t r c * g (t, c) = 0 := by
  rw [keyR_wOf Q z lam G pad g n le_rfl]
  simp only [List.mem_map, List.mem_finRange, true_and, forall_exists_index,
    forall_apply_eq_imp_iff]
  have : ∀ r, ∑ t ∈ Finset.range n, ∑ c, Bf Q t r c * gb g t c = ∑ t, ∑ c, Q.blocks.B t r c * g (t, c) :=
    fun r => sum_range_fin _ _ (fun t => by simp [Bf, gb, t.isLt])
  simp only [this]
theorem keyR_wOf_u (g : LocalCol K n → ℤ) :
    ((keyR (argOf Q z lam G pad) (wOf g n)).2 : ℤ) = l1 g := by
  rw [keyR_wOf Q z lam G pad g n le_rfl, l1_eq]
  simp only
  push_cast
  apply sum_range_fin
  intro t
  rw [Int.toNat_of_nonneg (Finset.sum_nonneg (fun c _ => abs_nonneg _))]
  simp [gb, t.isLt]
theorem costW_wOf (g : LocalCol K n → ℤ) :
    costW (argOf Q z lam G pad) (wOf g n) = ∑ j, Q.c j * g j := by
  unfold costW
  rw [flat_wOf]
  show dotL (vecOf g) (vecOf Q.c) = _
  rw [dotL_vecOf]
  exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)
end
end FourBlockIP350.NF.DP
namespace FourBlockIP350.NF
open FourBlockIP350.Main OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open scoped BigOperators
namespace DP
theorem dp_bounds (K Δ G L : ℕ) (h : dpNeed K Δ G ≤ L) :
    2 * G + 1 ≤ L ∧ (2 * G + 1) ^ K ≤ L ∧ Δ * G ≤ L ∧
      (2 * (Δ * G) + 1) ^ K * (G + 1) ≤ L := by
  unfold dpNeed at h
  set b := 2 * (Δ + 1) * (G + 1) + 1 with hb
  have hb1 : 1 ≤ b := by omega
  have hbG : 2 * G + 1 ≤ b := by nlinarith
  have hbΔ : 2 * (Δ * G) + 1 ≤ b := by nlinarith
  have hb2 : b ≤ b ^ (K + 2) := Nat.le_self_pow (by omega) b
  have hK : b ^ K * b ≤ b ^ (K + 2) := by
    rw [← pow_succ]; exact Nat.pow_le_pow_right hb1 (by omega)
  refine ⟨by omega, ?_, by nlinarith, ?_⟩
  · exact le_trans (Nat.pow_le_pow_left hbG K)
      (le_trans (Nat.pow_le_pow_right hb1 (by omega)) h)
  · refine le_trans ?_ (hK.trans h)
    exact Nat.mul_le_mul (Nat.pow_le_pow_left hbΔ K) (by omega)
theorem hyp_argOf {K n Δ : ℕ} (Q : BoundedNFold K n) (hQ : Q.blocks.Bounded Δ)
    (z : LocalCol K n → ℤ) (lam : ℤ) (G : ℕ) (pad : List Unit) (hpad : dpNeed K Δ G ≤ pad.length) :
    Hyp (argOf Q z lam G pad) K n Δ := by
  obtain ⟨h1, h2, h3, h4⟩ := dp_bounds K Δ G _ hpad
  refine ⟨kn_argOf Q z lam G pad, ?_, ?_, ?_, ?_, h3, h4⟩
  · intro v hv; exact ((mem_univ_argOf Q z lam G pad h1 h2 v).1 hv).1
  · intro t row hrow x hx
    by_cases ht : t < n
    · rw [Bm_argOf Q z lam G pad t ht] at hrow
      unfold matL at hrow
      simp only [List.mem_map, List.mem_finRange, true_and] at hrow
      obtain ⟨r, rfl⟩ := hrow
      simp only [List.mem_map, List.mem_finRange, true_and] at hx
      obtain ⟨c, rfl⟩ := hx
      exact (hQ _ r c).1
    · rw [Bm_argOf_ge Q z lam G pad t ht] at hrow; simp at hrow
  · intro t ht; rw [Bm_argOf Q z lam G pad t ht]; simp [matL]
  · simp [nList, argOf, instData]
theorem bsDP_spec (K n Δ : ℕ) (Q : BoundedNFold K n) (hQ : Q.blocks.Bounded Δ)
    (z : LocalCol K n → ℤ) (hz : inBox Q z) (lam : ℤ) (G : ℕ) (pad : List Unit)
    (hpad : dpNeed K Δ G ≤ pad.length) :
    ∃ g : LocalCol K n → ℤ,
      bsDP (instData Q, vecOf z, lam, G, pad) = (∑ j, Q.c j * g j, vecOf g) ∧
      l1 g ≤ G ∧ Q.blocks.matrix.mulVec g = 0 ∧ inBox Q (z + lam • g) ∧
      ∀ g' : LocalCol K n → ℤ, l1 g' ≤ G → Q.blocks.matrix.mulVec g' = 0 →
        inBox Q (z + lam • g') → ∑ j, Q.c j * g j ≤ ∑ j, Q.c j * g' j := by
  obtain ⟨h1, h2, -, -⟩ := dp_bounds K Δ G _ hpad
  have H := hyp_argOf Q hQ z lam G pad hpad
  set a := argOf Q z lam G pad with ha
  have hfeas : ∀ g' : LocalCol K n → ℤ, l1 g' ≤ G → Q.blocks.matrix.mulVec g' = 0 →
      inBox Q (z + lam • g') → ∃ e ∈ final a, costW a e.2 ≤ ∑ j, Q.c j * g' j := by
    intro g' hl hm hb
    rw [mulVec_zero_iff] at hm
    rw [inBox_iff] at hb
    have hv : validR a (wOf g' n) := by
      rw [valid_wOf Q z lam G pad h1 h2 g' n]
      intro t ht
      rw [brick_cand Q z lam G pad h1 h2 g' t ht]
      refine ⟨?_, fun r => hm.2 _ r, fun c => hb _⟩
      refine le_trans ?_ (show l1 g' ≤ G from hl)
      rw [l1_eq]
      exact Finset.single_le_sum (f := fun t => ∑ c, |g' (t, c)|)
        (fun t _ => Finset.sum_nonneg (fun c _ => abs_nonneg _)) (Finset.mem_univ (⟨t, ht⟩ : Fin n))
    have hu : (keyR a (wOf g' n)).2 ≤ a.2.2.2.1 := by
      have := keyR_wOf_u Q z lam G pad g'
      show _ ≤ G
      have : ((keyR a (wOf g' n)).2 : ℤ) ≤ G := by rw [this]; exact hl
      exact_mod_cast this
    have hzero := (keyR_wOf_zero Q z lam G pad g').2 hm.1
    obtain ⟨e, he, hc⟩ := final_dom H (wOf g' n) hv (wOf_len g' n) hu hzero
    exact ⟨e, he, hc.trans (le_of_eq (costW_wOf Q z lam G pad g'))⟩
  have hne : final a ≠ [] := by
    have h0 := hfeas (0 : LocalCol K n → ℤ) (by simp [l1]) (by simp) (by simpa using hz)
    obtain ⟨e, he, -⟩ := h0
    exact List.ne_nil_of_mem he
  obtain ⟨hbest, hmin⟩ := best_spec a hne
  obtain ⟨r1, r2, r3, r4, r5⟩ := final_real H _ hbest
  set w := (best a).2 with hw
  have hwK := valid_len H w r1
  set g : LocalCol K n → ℤ := gOf w with hg
  have hwg : wOf g n = w := wOf_gOf w r2 hwK
  have hv : validR a (wOf g n) := by rw [hwg]; exact r1
  rw [valid_wOf Q z lam G pad h1 h2 g n] at hv
  refine ⟨g, ?_, ?_, ?_, ?_, ?_⟩
  · show (costW a (best a).2, (best a).2.reverse.flatMap id) = _
    rw [← hw, ← hwg, costW_wOf, flat_wOf]
  · have := keyR_wOf_u Q z lam G pad g
    rw [hwg, ← r3] at this
    rw [← this]; exact_mod_cast r4
  · rw [mulVec_zero_iff]
    refine ⟨(keyR_wOf_zero Q z lam G pad g).1 (by rw [hwg, ← r3]; exact r5), fun i r => ?_⟩
    exact ((brick_cand Q z lam G pad h1 h2 g i i.isLt).1 (hv i i.isLt)).2.1 r
  · rw [inBox_iff]
    rintro ⟨i, c⟩
    exact ((brick_cand Q z lam G pad h1 h2 g i i.isLt).1 (hv i i.isLt)).2.2 c
  · intro g' hl hm hb
    obtain ⟨e, he, hc⟩ := hfeas g' hl hm hb
    have := hmin e he
    rw [← hwg, costW_wOf] at this
    linarith
end DP
theorem bestStep_exists' : ∃ bs : BS, Automatic.Poly bs ∧
    ∀ (K n Δ : ℕ) (Q : BoundedNFold K n), Q.blocks.Bounded Δ →
    ∀ z : LocalCol K n → ℤ, inBox Q z → ∀ lam : ℤ, 0 < lam →
    ∀ (G : ℕ) (pad : List Unit), dpNeed K Δ G ≤ pad.length →
      ∃ g : LocalCol K n → ℤ,
        bs (instData Q, vecOf z, lam, G, pad) = (∑ j, Q.c j * g j, vecOf g) ∧
        l1 g ≤ G ∧ Q.blocks.matrix.mulVec g = 0 ∧ inBox Q (z + lam • g) ∧
        ∀ g' : LocalCol K n → ℤ, l1 g' ≤ G → Q.blocks.matrix.mulVec g' = 0 →
          inBox Q (z + lam • g') → ∑ j, Q.c j * g j ≤ ∑ j, Q.c j * g' j :=
  ⟨DP.bsDP, DP.bsDP_poly, fun K n Δ Q hQ z hz lam _ G pad hpad =>
    DP.bsDP_spec K n Δ Q hQ z hz lam G pad hpad⟩
end FourBlockIP350.NF

open FourBlockIP350.Main FourBlockIP350.NF OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic in
theorem solution : ∃ bs : BS, Automatic.Poly bs ∧ BSSpec bs := by
  apply FourBlockIP350.NF.bestStep_exists' <;> assumption
