-- Prove2me | Definitions.hex_d5.hex_92.Def_CB_172
-- name    : CB_172
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T04:50:59.832547+00:00
-- url     : https://prove2.me/theorems/d59213b2-dd8c-5a9f-a3c0-a4dd39ed1d86
-- title:
--   Coordinating Boundaries library, part 172
-- statement:
--   Part of the formal library for the mission *Coordinating Boundaries: Improved Approximation Algorithms for Unweighted Non-Preemptive Throughput Maximization* (Tong–Xu). This unit concatenates the Lean modules `Solutions.ALG2.PolyA`, `Solutions.ALG2.PolyW` in dependency order (each in its own section). They provide the algorithmic components (polynomial-time list programs over Complexitylib encodings, the word-RAM bridge, LP solving, sampling and rounding lemmas) used in the proof of Theorem 1.1. It imports `Definitions.Def_CB_171`, `Definitions.Def_CB_28`, `Definitions.Def_CB_60`.
-- source:
--   Tong–Xu, Coordinating Boundaries (mission resources); modules listed in the description

import Definitions.hex_c1.hex_f6.Def_CB_171
import Definitions.hex_2e.hex_e8.Def_CB_28
import Definitions.hex_ab.hex_19.Def_CB_60

section
open Turing Turing.MultiTapeTM
namespace CoordBoundaries.Throughput
namespace ALG2
open Alg M1 M2 Smp
open CoordBoundaries.Throughput.M1.R1.Ex (getD_bin max_bin min_bin job_poly' len_encNat elem_le len_le_enc
  encList_append' enc_le_pair_left enc_le_pair_right size_mono encT encP2 encPP)
theorem lenU' {γ α : Type} {encIn : γ ↪ List Bool} {encA : α ↪ List Bool} {l : γ → List α}
    (hl : ComputableInPolyTime l encIn (encList encA)) :
    ComputableInPolyTime (fun x => (l x).length) encIn encUnary :=
  (ComputableInPolyTime.length_list encA).comp hl
theorem lenB' {γ α : Type} {encIn : γ ↪ List Bool} {encA : α ↪ List Bool} {l : γ → List α}
    (hl : ComputableInPolyTime l encIn (encList encA)) :
    ComputableInPolyTime (fun x => (l x).length) encIn encNat :=
  ComputableInPolyTime.unary_to_binary.comp (lenU' hl)
theorem rangeB' {γ : Type} {encIn : γ ↪ List Bool} {n : γ → ℕ}
    (hn : ComputableInPolyTime n encIn encUnary) :
    ComputableInPolyTime (fun x => List.range (n x)) encIn (encList encNat) := by
  have h1 := ComputableInPolyTime.range.comp hn
  have h2 : ComputableInPolyTime (fun p : γ × ℕ => p.2) (encPair encIn encUnary) encNat :=
    ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd encIn encUnary)
  have h3 := ComputableInPolyTime.mapWithInput (f := fun _ a => a) h1 h2
  simpa using h3
@[fun_prop]
theorem sumN' {γ : Type} {encIn : γ ↪ List Bool} {f : γ → List ℕ}
    (hf : ComputableInPolyTime f encIn (encList encNat)) :
    ComputableInPolyTime (fun x => (f x).sum) encIn encNat :=
  (ComputableInPolyTime.of_tidy ComputableTidilyInPolyTime.binary_sum).comp hf
theorem size_mul_le (a b : ℕ) : Nat.size (a * b) ≤ Nat.size a + Nat.size b := by
  rw [Nat.size_le, pow_add]
  exact Nat.mul_lt_mul'' (Nat.lt_size_self a) (Nat.lt_size_self b)
theorem prodL_poly : ComputableInPolyTime R3.prodL (encList encNat) encNat := by
  unfold R3.prodL
  refine ComputableInPolyTime.foldlWithInput_of_bounded_growth (encA := encNat) (encL := encList encNat)
    (list := fun l : List ℕ => l) (init := fun _ => 1) (step := fun _ c a => c * a)
    (by fun_prop) ⟨by fun_prop, by fun_prop, inferInstance, inferInstance⟩
    (growth := fun l => (encList encNat l).length)
    ⟨PolyBounded.of_forall_le 1 1 (fun L => by nlinarith), ?_⟩
  intro l c a ha
  simp only [len_encNat]
  have h1 := size_mul_le c a
  have h2 := elem_le encNat l a ha
  rw [len_encNat] at h2
  omega
@[fun_prop]
theorem prodL' {γ : Type} {encIn : γ ↪ List Bool} {l : γ → List ℕ}
    (hl : ComputableInPolyTime l encIn (encList encNat)) :
    ComputableInPolyTime (fun x => R3.prodL (l x)) encIn encNat :=
  prodL_poly.comp hl
@[fun_prop]
theorem cdw' {γ : Type} {encIn : γ ↪ List Bool} {l : γ → List (ℕ × ℕ)}
    (hl : ComputableInPolyTime l encIn (encList encP2)) :
    ComputableInPolyTime (fun x => R3.cdw (l x)) encIn (encList encNat) := by
  unfold R3.cdw
  have hp : ComputableInPolyTime (fun x => R3.prodL ((l x).map fun e => max e.2 1)) encIn encNat := by
    fun_prop
  have hf : ComputableInPolyTime (fun p : γ × (ℕ × ℕ) =>
      if p.2.2 = 0 then 0 else p.2.1 * (R3.prodL ((l p.1).map fun e => max e.2 1) / p.2.2))
      (encPair encIn encP2) encNat := by
    have hp' := hp.comp (ComputableInPolyTime.fst encIn encP2)
    fun_prop
  exact ComputableInPolyTime.mapWithInput hl hf
@[fun_prop]
theorem fixW' {γ : Type} {encIn : γ ↪ List Bool} {l : γ → List ℕ}
    (hl : ComputableInPolyTime l encIn (encList encNat)) :
    ComputableInPolyTime (fun x => R3.fixW (l x)) encIn (encList encNat) := by
  unfold R3.fixW; fun_prop
@[fun_prop]
theorem matchedB' {γ : Type} {encIn : γ ↪ List Bool} {X : γ → List (ℕ × ℕ)} {j : γ → ℕ}
    (hX : ComputableInPolyTime X encIn encPP) (hj : ComputableInPolyTime j encIn encNat) :
    ComputableInPolyTime (fun x => R3.matchedB (X x) (j x)) encIn encBool := by
  unfold R3.matchedB
  have ht : ComputableInPolyTime (fun p : γ × (ℕ × ℕ) => decide (p.2.1 = j p.1) || decide (p.2.2 = j p.1))
      (encPair encIn encP2) encBool := by fun_prop
  exact ComputableInPolyTime.anyWithInput hX ht
theorem pairsL' {γ : Type} {encIn : γ ↪ List Bool} {n : γ → ℕ}
    (hn : ComputableInPolyTime n encIn encUnary) :
    ComputableInPolyTime (fun x => R3.pairsL (n x)) encIn encPP := by
  unfold R3.pairsL
  have hr := rangeB' hn
  have hf : ComputableInPolyTime (fun p : γ × ℕ => (List.range (n p.1)).map fun k => (p.2, k))
      (encPair encIn encNat) encPP := by
    have hr' : ComputableInPolyTime (fun p : γ × ℕ => List.range (n p.1)) (encPair encIn encNat)
        (encList encNat) := rangeB' (hn.comp (ComputableInPolyTime.fst encIn encNat))
    have hg : ComputableInPolyTime (fun q : (γ × ℕ) × ℕ => (q.1.2, q.2))
        (encPair (encPair encIn encNat) encNat) encP2 := by fun_prop
    exact ComputableInPolyTime.mapWithInput hr' hg
  exact ComputableInPolyTime.flatMapWithInput hr hf
theorem mem_pairsL {n : ℕ} {e : ℕ × ℕ} (h : e ∈ R3.pairsL n) : e.1 < n ∧ e.2 < n := by
  unfold R3.pairsL at h
  obtain ⟨j, hj, he⟩ := List.mem_flatMap.1 h
  obtain ⟨k, hk, rfl⟩ := List.mem_map.1 he
  exact ⟨List.mem_range.1 hj, List.mem_range.1 hk⟩
theorem size_le_self' (n : ℕ) : Nat.size n ≤ n := by
  rw [Nat.size_le]; exact Nat.lt_two_pow_self
abbrev encYQ : List (List (ℕ × ℕ)) ↪ List Bool := encList (encList encP2)
@[fun_prop]
theorem hiP' {γ : Type} {encIn : γ ↪ List Bool} {pl : γ → PartL} {k : γ → ℕ}
    (hp : ComputableInPolyTime pl encIn encPL) (hk : ComputableInPolyTime k encIn encNat) :
    ComputableInPolyTime (fun x => hiP (pl x) (k x)) encIn encNat := by
  unfold hiP; fun_prop
@[fun_prop]
theorem loP' {γ : Type} {encIn : γ ↪ List Bool} {pl : γ → PartL} {k : γ → ℕ}
    (hp : ComputableInPolyTime pl encIn encPL) (hk : ComputableInPolyTime k encIn encNat) :
    ComputableInPolyTime (fun x => loP (pl x) (k x)) encIn encNat := by
  unfold loP; fun_prop
@[fun_prop]
theorem blN' {γ : Type} {encIn : γ ↪ List Bool} {pl : γ → PartL} {L : γ → LInst} {j : γ → ℕ}
    (hp : ComputableInPolyTime pl encIn encPL) (hL : ComputableInPolyTime L encIn encL)
    (hj : ComputableInPolyTime j encIn encNat) :
    ComputableInPolyTime (fun x => blN (pl x) (L x) (j x)) encIn encNat := by
  unfold blN
  have h1 : ComputableInPolyTime (fun x => (pl x).2) encIn (encList encNat) := by fun_prop
  have hr := rangeB' (lenU' h1)
  have ht : ComputableInPolyTime (fun p : γ × ℕ => decide (hiP (pl p.1) p.2 ≤ (job (L p.1) (j p.1)).2.1))
      (encPair encIn encNat) encBool := by fun_prop
  exact lenB' (ComputableInPolyTime.filterWithInput hr ht)
@[fun_prop]
theorem brN' {γ : Type} {encIn : γ ↪ List Bool} {pl : γ → PartL} {L : γ → LInst} {j : γ → ℕ}
    (hp : ComputableInPolyTime pl encIn encPL) (hL : ComputableInPolyTime L encIn encL)
    (hj : ComputableInPolyTime j encIn encNat) :
    ComputableInPolyTime (fun x => brN (pl x) (L x) (j x)) encIn encNat := by
  unfold brN
  have h1 : ComputableInPolyTime (fun x => (pl x).2) encIn (encList encNat) := by fun_prop
  have hr := rangeB' (lenU' h1)
  have ht : ComputableInPolyTime (fun p : γ × ℕ => decide (hiP (pl p.1) p.2 < (job (L p.1) (j p.1)).2.2))
      (encPair encIn encNat) encBool := by fun_prop
  exact lenB' (ComputableInPolyTime.filterWithInput hr ht)
@[fun_prop]
theorem yq' {γ : Type} {encIn : γ ↪ List Bool} {d : γ → OutL} {j t : γ → ℕ}
    (hd : ComputableInPolyTime d encIn encOut) (hj : ComputableInPolyTime j encIn encNat)
    (ht : ComputableInPolyTime t encIn encNat) :
    ComputableInPolyTime (fun x => yq (d x) (j x) (t x)) encIn encP2 := by
  unfold yq
  have h1 : ComputableInPolyTime (fun x => (d x).1) encIn encYQ := by fun_prop
  exact getD_bin _ (getD_bin _ h1 hj) ht
@[fun_prop]
theorem quarterB' {γ : Type} {encIn : γ ↪ List Bool} {e : γ → ℕ × ℕ}
    (he : ComputableInPolyTime e encIn encP2) :
    ComputableInPolyTime (fun x => quarterB (e x)) encIn encBool := by
  unfold quarterB; fun_prop
@[fun_prop]
theorem leQ' {γ : Type} {encIn : γ ↪ List Bool} {e f : γ → ℕ × ℕ}
    (he : ComputableInPolyTime e encIn encP2) (hf : ComputableInPolyTime f encIn encP2) :
    ComputableInPolyTime (fun x => leQ (e x) (f x)) encIn encBool := by
  unfold leQ; fun_prop
@[fun_prop]
theorem goodB' {γ : Type} {encIn : γ ↪ List Bool} {pl : γ → PartL} {d : γ → OutL} {L : γ → LInst}
    {j : γ → ℕ} (hp : ComputableInPolyTime pl encIn encPL) (hd : ComputableInPolyTime d encIn encOut)
    (hL : ComputableInPolyTime L encIn encL) (hj : ComputableInPolyTime j encIn encNat) :
    ComputableInPolyTime (fun x => goodB (pl x) (d x) (L x) (j x)) encIn encBool := by
  unfold goodB; fun_prop
@[fun_prop]
theorem sideB' {γ : Type} {encIn : γ ↪ List Bool} {pl : γ → PartL} {d : γ → OutL} {L : γ → LInst}
    {j : γ → ℕ} (hp : ComputableInPolyTime pl encIn encPL) (hd : ComputableInPolyTime d encIn encOut)
    (hL : ComputableInPolyTime L encIn encL) (hj : ComputableInPolyTime j encIn encNat) :
    ComputableInPolyTime (fun x => sideB (pl x) (d x) (L x) (j x)) encIn encBool := by
  unfold sideB; fun_prop
@[fun_prop]
theorem crossB' {γ : Type} {encIn : γ ↪ List Bool} {pl : γ → PartL} {L : γ → LInst} {j k : γ → ℕ}
    (hp : ComputableInPolyTime pl encIn encPL) (hL : ComputableInPolyTime L encIn encL)
    (hj : ComputableInPolyTime j encIn encNat) (hk : ComputableInPolyTime k encIn encNat) :
    ComputableInPolyTime (fun x => crossB (pl x) (L x) (j x) (k x)) encIn encBool := by
  unfold crossB; fun_prop
abbrev encPDL : (PartL × OutL × LInst) ↪ List Bool := encPair encPL (encPair encOut encL)
theorem Xl_poly : ComputableInPolyTime (fun x : PartL × OutL × LInst => Xl x.1 x.2.1 x.2.2) encPDL encPP := by
  unfold Xl
  refine ComputableInPolyTime.foldlWithInput_of_bounded_growth (encA := encP2) (encL := encPP)
    (list := fun x : PartL × OutL × LInst => R3.pairsL x.2.2.2.length) (init := fun _ => [])
    (step := fun x X e => stepX x.1 x.2.1 x.2.2 X e)
    (by fun_prop) ⟨pairsL' (lenU' (by fun_prop)), ?_, inferInstance, inferInstance⟩
    (growth := fun x => 10 * (encPDL x).length + 10)
    ⟨PolyBounded.of_forall_le 20 1 (fun L => by nlinarith), ?_⟩
  · unfold stepX; fun_prop
  intro x X e he
  have hb := mem_pairsL he
  have hn : x.2.2.2.length ≤ (encPDL x).length := by
    have h1 := len_le_enc (encPair encNat (encPair encNat encNat)) x.2.2.2
    have h2 := enc_le_pair_right encNat (encList (encPair encNat (encPair encNat encNat))) x.2.2
    have h3 := enc_le_pair_right encOut encL x.2
    have h4 := enc_le_pair_right encPL (encPair encOut encL) x
    exact h1.trans (h2.trans (h3.trans h4))
  have h6 : (encP2 e).length = 2 * Nat.size e.1 + 1 + Nat.size e.2 := by
    show (encPair encNat encNat e).length = _
    rw [length_encPair, len_encNat, len_encNat]
  have hs1 := (size_le_self' e.1).trans hb.1.le
  have hs2 := (size_le_self' e.2).trans hb.2.le
  unfold stepX
  split_ifs
  · rw [encList_append']
    have hs : (encList encP2 [e]).length = 2 * (encP2 e).length + 1 := by
      rw [encList_cons, List.length_append, length_frame,
        show (encList encP2 ([] : List (ℕ × ℕ))) = [] from rfl]
      simp
    change (encList encP2 X).length + (encList encP2 [e]).length ≤ (encList encP2 X).length + _
    rw [hs]; omega
  · omega
@[fun_prop]
theorem Xl' {γ : Type} {encIn : γ ↪ List Bool} {pl : γ → PartL} {d : γ → OutL} {L : γ → LInst}
    (hp : ComputableInPolyTime pl encIn encPL) (hd : ComputableInPolyTime d encIn encOut)
    (hL : ComputableInPolyTime L encIn encL) :
    ComputableInPolyTime (fun x => Xl (pl x) (d x) (L x)) encIn encPP := by
  have h := Xl_poly.comp (hp.prod (hd.prod hL))
  exact h
@[fun_prop]
theorem inHB' {γ : Type} {encIn : γ ↪ List Bool} {d : γ → OutL} {t j : γ → ℕ}
    (hd : ComputableInPolyTime d encIn encOut) (ht : ComputableInPolyTime t encIn encNat)
    (hj : ComputableInPolyTime j encIn encNat) :
    ComputableInPolyTime (fun x => inHB (d x) (t x) (j x)) encIn encBool := by
  unfold inHB
  have h1 : ComputableInPolyTime (fun x => (d x).2.1) encIn (encList (encList encNat)) := by fun_prop
  exact ComputableInPolyTime.decide_mem (getD_bin _ h1 ht) hj
@[fun_prop]
theorem Jl' {γ : Type} {encIn : γ ↪ List Bool} {pl : γ → PartL} {d : γ → OutL} {L : γ → LInst}
    (hp : ComputableInPolyTime pl encIn encPL) (hd : ComputableInPolyTime d encIn encOut)
    (hL : ComputableInPolyTime L encIn encL) :
    ComputableInPolyTime (fun x => Jl (pl x) (d x) (L x)) encIn (encList encNat) := by
  unfold Jl
  have hr := rangeB' (lenU' (show ComputableInPolyTime (fun x => (L x).2) encIn
    (encList (encPair encNat (encPair encNat encNat))) by fun_prop))
  have ht : ComputableInPolyTime (fun p : γ × ℕ => goodB (pl p.1) (d p.1) (L p.1) p.2 &&
      !R3.matchedB (Xl (pl p.1) (d p.1) (L p.1)) p.2 &&
      inHB (d p.1) (blN (pl p.1) (L p.1) p.2) p.2 && inHB (d p.1) (brN (pl p.1) (L p.1) p.2) p.2)
      (encPair encIn encNat) encBool := by fun_prop
  exact ComputableInPolyTime.filterWithInput hr ht
@[fun_prop]
theorem chl' {γ : Type} {encIn : γ ↪ List Bool} {pl : γ → PartL} {d : γ → OutL} {L : γ → LInst}
    (hp : ComputableInPolyTime pl encIn encPL) (hd : ComputableInPolyTime d encIn encOut)
    (hL : ComputableInPolyTime L encIn encL) :
    ComputableInPolyTime (fun x => chl (pl x) (d x) (L x)) encIn encPP := by
  unfold chl
  have hf : ComputableInPolyTime (fun p : γ × ℕ => (blN (pl p.1) (L p.1) p.2, brN (pl p.1) (L p.1) p.2))
      (encPair encIn encNat) encP2 := by fun_prop
  exact ComputableInPolyTime.mapWithInput (Jl' hp hd hL) hf
end ALG2
end CoordBoundaries.Throughput
end
section
open Turing Turing.MultiTapeTM
namespace CoordBoundaries.Throughput
namespace ALG2
open Alg M1 M2 Smp
open CoordBoundaries.Throughput.M1.R1.Ex (getD_bin max_bin min_bin job_poly' len_encNat elem_le len_le_enc
  encList_append' enc_le_pair_left enc_le_pair_right size_mono encT encP2 encPP)
def wStep (G : WDag) (st : ℕ × ℕ × Bool) (i : ℕ) : ℕ × ℕ × Bool :=
  if st.2.2 && decide (0 < st.2.1) && live G st.1 then (((outA G st.1).getD i dfltA).2.1, st.2.1 - 1, true)
  else (st.1, st.2.1, false)
def wFin (G : WDag) (st : ℕ × ℕ × Bool) : List ℕ :=
  if st.2.2 && decide (0 < st.2.1) then R3.fixW (wtsA G st.1) else [1]
theorem wfold_false (G : WDag) : ∀ (l : List ℕ) (st : ℕ × ℕ × Bool), st.2.2 = false →
    l.foldl (wStep G) st = st
  | [], _, _ => rfl
  | i :: l, st, h => by
    rw [List.foldl_cons]
    have : wStep G st i = st := by
      obtain ⟨a, b, c⟩ := st
      simp only at h; subst h
      unfold wStep; simp
    rw [this]; exact wfold_false G l st h
theorem wW_eq (G : WDag) : ∀ (f v : ℕ) (l : List ℕ), wW G f v l = wFin G (l.foldl (wStep G) (v, f, true))
  | 0, v, l => by
    have h0 : l.foldl (wStep G) (v, 0, true) = (v, 0, false) ∨ l.foldl (wStep G) (v, 0, true) = (v, 0, true) := by
      cases l with
      | nil => right; rfl
      | cons i l =>
        left
        rw [List.foldl_cons]
        have : wStep G (v, 0, true) i = (v, 0, false) := by unfold wStep; simp
        rw [this, wfold_false G l _ rfl]
    rcases h0 with h | h <;> rw [h] <;> simp [wW, wFin]
  | f + 1, v, [] => by simp [wW, wFin]
  | f + 1, v, i :: l => by
    rw [List.foldl_cons]
    by_cases hl : live G v = true
    · have : wStep G (v, f + 1, true) i = (((outA G v).getD i dfltA).2.1, f, true) := by
        unfold wStep; simp [hl]
      rw [this, ← wW_eq G f _ l]
      simp [wW, hl]
    · have : wStep G (v, f + 1, true) i = (v, f + 1, false) := by
        unfold wStep; simp [hl]
      rw [this, wfold_false G l _ rfl]
      simp [wW, hl, wFin]
def optL (o : Option ℕ) : List ℕ := if o.isSome then [o.getD 0] else []
theorem optL_eq (o : Option ℕ) : optL o = o.toList := by cases o <;> rfl
def fStep (G : WDag) (st : ℕ × ℕ × Bool × List ℕ) (i : ℕ) : ℕ × ℕ × Bool × List ℕ :=
  if st.2.2.1 && decide (0 < st.2.1) && live G st.1 then
    (((outA G st.1).getD i dfltA).2.1, st.2.1 - 1, true, st.2.2.2 ++ optL ((outA G st.1).getD i dfltA).2.2.1)
  else (st.1, st.2.1, false, st.2.2.2)
theorem ffold_false (G : WDag) : ∀ (l : List ℕ) (st : ℕ × ℕ × Bool × List ℕ), st.2.2.1 = false →
    l.foldl (fStep G) st = st
  | [], _, _ => rfl
  | i :: l, st, h => by
    rw [List.foldl_cons]
    have : fStep G st i = st := by
      obtain ⟨a, b, c, e⟩ := st
      simp only at h; subst h
      unfold fStep; simp
    rw [this]; exact ffold_false G l st h
theorem follow_eq (G : WDag) : ∀ (f v : ℕ) (l acc : List ℕ),
    (l.foldl (fStep G) (v, f, true, acc)).2.2.2 = acc ++ follow G f v l
  | 0, v, l, acc => by
    cases l with
    | nil => simp [follow]
    | cons i l =>
      rw [List.foldl_cons]
      have : fStep G (v, 0, true, acc) i = (v, 0, false, acc) := by unfold fStep; simp
      rw [this, ffold_false G l _ rfl]
      simp [follow]
  | f + 1, v, [], acc => by simp [follow]
  | f + 1, v, i :: l, acc => by
    rw [List.foldl_cons]
    by_cases hl : live G v = true
    · have : fStep G (v, f + 1, true, acc) i = (((outA G v).getD i dfltA).2.1, f, true,
          acc ++ ((outA G v).getD i dfltA).2.2.1.toList) := by
        unfold fStep; simp [hl, optL_eq]
      rw [this, follow_eq G f _ l]
      simp [follow, hl]
    · have : fStep G (v, f + 1, true, acc) i = (v, f + 1, false, acc) := by
        unfold fStep; simp [hl]
      rw [this, ffold_false G l _ rfl]
      simp [follow, hl]
abbrev encG : WDag ↪ List Bool := encList encWArc
@[fun_prop]
theorem outA' {γ : Type} {encIn : γ ↪ List Bool} {G : γ → WDag} {v : γ → ℕ}
    (hG : ComputableInPolyTime G encIn encG) (hv : ComputableInPolyTime v encIn encNat) :
    ComputableInPolyTime (fun x => outA (G x) (v x)) encIn encG := by
  unfold outA
  have ht : ComputableInPolyTime (fun p : γ × WArc => p.2.1 == v p.1) (encPair encIn encWArc) encBool := by
    fun_prop
  exact ComputableInPolyTime.filterWithInput hG ht
@[fun_prop]
theorem wtsA' {γ : Type} {encIn : γ ↪ List Bool} {G : γ → WDag} {v : γ → ℕ}
    (hG : ComputableInPolyTime G encIn encG) (hv : ComputableInPolyTime v encIn encNat) :
    ComputableInPolyTime (fun x => wtsA (G x) (v x)) encIn (encList encNat) := by
  unfold wtsA
  have hf : ComputableInPolyTime (fun p : γ × WArc => p.2.2.2.2) (encPair encIn encWArc) encP2 := by
    fun_prop
  exact cdw' (ComputableInPolyTime.mapWithInput (outA' hG hv) hf)
@[fun_prop]
theorem live' {γ : Type} {encIn : γ ↪ List Bool} {G : γ → WDag} {v : γ → ℕ}
    (hG : ComputableInPolyTime G encIn encG) (hv : ComputableInPolyTime v encIn encNat) :
    ComputableInPolyTime (fun x => live (G x) (v x)) encIn encBool := by
  unfold live; fun_prop
theorem getD_mem_or {α : Type} (l : List α) (i : ℕ) (d : α) : l.getD i d ∈ l ∨ l.getD i d = d := by
  by_cases h : i < l.length
  · left; rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem _
  · right; rw [List.getD_eq_default _ _ (by omega)]
theorem arc_size_le (G : WDag) (v i : ℕ) :
    Nat.size ((outA G v).getD i dfltA).2.1 ≤ (encG G).length ∧
    (encList encNat (optL ((outA G v).getD i dfltA).2.2.1)).length ≤ 2 * (encG G).length + 1 := by
  rw [optL_eq]
  rcases getD_mem_or (outA G v) i dfltA with h | h
  · set a := (outA G v).getD i dfltA
    have haG : a ∈ G := (List.mem_filter.1 h).1
    have h1 : ((encPair encNat (encPair encNat (encPair (encOption encNat) (encPair encNat encNat)))) a).length ≤
        (encG G).length := elem_le encWArc G a haG
    have h2 := enc_le_pair_right encNat (encPair encNat (encPair (encOption encNat) (encPair encNat encNat))) a
    have h3 := enc_le_pair_left encNat (encPair (encOption encNat) (encPair encNat encNat)) a.2
    have h4 := enc_le_pair_right encNat (encPair encNat (encPair (encOption encNat) (encPair encNat encNat))) a
    have h5 := enc_le_pair_right encNat (encPair (encOption encNat) (encPair encNat encNat)) a.2
    have h6 := enc_le_pair_left (encOption encNat) (encPair encNat encNat) a.2.2
    rw [len_encNat] at h3
    refine ⟨by omega, ?_⟩
    rcases hj : a.2.2.1 with _ | j
    · simp [show encList encNat ([] : List ℕ) = [] from rfl]
    · have hs : (encList encNat [j]).length = 2 * Nat.size j + 1 := by
        rw [encList_cons, List.length_append, length_frame,
          show (encList encNat ([] : List ℕ)) = [] from rfl, len_encNat]; simp
      have h7 : Nat.size j ≤ ((encOption encNat) a.2.2.1).length := by
        rw [hj, encOption_some, List.length_cons, len_encNat]; omega
      simp only [Option.toList_some, hs]
      omega
  · rw [h]; simp [dfltA, show encList encNat ([] : List ℕ) = [] from rfl]
abbrev encWIn : (WDag × ℕ × ℕ × List ℕ) ↪ List Bool := encPair encG (encPair encNat (encPair encNat (encList encNat)))
abbrev encWSt : (ℕ × ℕ × Bool) ↪ List Bool := encPair encNat (encPair encNat encBool)
abbrev encFSt : (ℕ × ℕ × Bool × List ℕ) ↪ List Bool :=
  encPair encNat (encPair encNat (encPair encBool (encList encNat)))
theorem wfold_poly : ComputableInPolyTime (fun x : WDag × ℕ × ℕ × List ℕ =>
    x.2.2.2.foldl (wStep x.1) (x.2.2.1, x.2.1, true)) encWIn encWSt := by
  refine ComputableInPolyTime.foldlWithInput_of_bounded_growth (encA := encNat) (encL := encList encNat)
    (list := fun x : WDag × ℕ × ℕ × List ℕ => x.2.2.2) (init := fun x => (x.2.2.1, x.2.1, true))
    (step := fun x st i => wStep x.1 st i)
    (by fun_prop) ⟨by fun_prop, ?_, inferInstance, inferInstance⟩
    (growth := fun x => 2 * (encWIn x).length + 5)
    ⟨PolyBounded.of_forall_le 5 1 (fun L => by nlinarith), ?_⟩
  · unfold wStep; fun_prop
  intro x st i _
  have hG : (encG x.1).length ≤ (encWIn x).length := enc_le_pair_left _ _ x
  have ha := arc_size_le x.1 st.1 i
  have hsub : Nat.size (st.2.1 - 1) ≤ Nat.size st.2.1 := size_mono (Nat.sub_le _ _)
  unfold wStep
  split_ifs
  · simp only [length_encPair, len_encNat, encBool_apply, List.length_singleton]
    omega
  · simp only [length_encPair, len_encNat, encBool_apply, List.length_singleton]
    omega
theorem wW_poly : ComputableInPolyTime (fun x : WDag × ℕ × ℕ × List ℕ => wW x.1 x.2.1 x.2.2.1 x.2.2.2)
    encWIn (encList encNat) := by
  have heq : (fun x : WDag × ℕ × ℕ × List ℕ => wW x.1 x.2.1 x.2.2.1 x.2.2.2) =
      fun x => wFin x.1 (x.2.2.2.foldl (wStep x.1) (x.2.2.1, x.2.1, true)) := by
    funext x; exact wW_eq _ _ _ _
  rw [heq]
  have h1 := wfold_poly
  have hG : ComputableInPolyTime (fun x : WDag × ℕ × ℕ × List ℕ => x.1) encWIn encG := by fun_prop
  unfold wFin
  have hb : ComputableInPolyTime (fun x : WDag × ℕ × ℕ × List ℕ =>
      (x.2.2.2.foldl (wStep x.1) (x.2.2.1, x.2.1, true)).2.2 &&
        decide (0 < (x.2.2.2.foldl (wStep x.1) (x.2.2.1, x.2.1, true)).2.1)) encWIn encBool := by
    fun_prop
  have hw : ComputableInPolyTime (fun x : WDag × ℕ × ℕ × List ℕ =>
      R3.fixW (wtsA x.1 (x.2.2.2.foldl (wStep x.1) (x.2.2.1, x.2.1, true)).1)) encWIn (encList encNat) := by
    fun_prop
  exact ComputableInPolyTime.ite' hb hw (by fun_prop)
@[fun_prop]
theorem wW' {γ : Type} {encIn : γ ↪ List Bool} {G : γ → WDag} {f v : γ → ℕ} {l : γ → List ℕ}
    (hG : ComputableInPolyTime G encIn encG) (hf : ComputableInPolyTime f encIn encNat)
    (hv : ComputableInPolyTime v encIn encNat) (hl : ComputableInPolyTime l encIn (encList encNat)) :
    ComputableInPolyTime (fun x => wW (G x) (f x) (v x) (l x)) encIn (encList encNat) := by
  have h := wW_poly.comp (hG.prod (hf.prod (hv.prod hl)))
  exact h
@[fun_prop]
theorem optL' {γ : Type} {encIn : γ ↪ List Bool} {o : γ → Option ℕ}
    (ho : ComputableInPolyTime o encIn (encOption encNat)) :
    ComputableInPolyTime (fun x => optL (o x)) encIn (encList encNat) := by
  unfold optL
  have h1 : ComputableInPolyTime (fun x => (o x).isSome) encIn encBool :=
    ComputableInPolyTime.optionIsSome ho
  have h2 : ComputableInPolyTime (fun x => (o x).getD 0) encIn encNat := by fun_prop
  have h3 : ComputableInPolyTime (fun x => [(o x).getD 0]) encIn (encList encNat) := by fun_prop
  exact ComputableInPolyTime.ite' h1 h3 (by fun_prop)
theorem fStep_poly : ComputableInPolyTime
    (fun p : ((WDag × ℕ × ℕ × List ℕ) × (ℕ × ℕ × Bool × List ℕ)) × ℕ => fStep p.1.1.1 p.1.2 p.2)
    (encPair (encPair encWIn encFSt) encNat) encFSt := by
  set E := encPair (encPair encWIn encFSt) encNat
  have hG : ComputableInPolyTime (fun p : ((WDag × ℕ × ℕ × List ℕ) × (ℕ × ℕ × Bool × List ℕ)) × ℕ =>
      p.1.1.1) E encG := by fun_prop
  have hst : ComputableInPolyTime (fun p : ((WDag × ℕ × ℕ × List ℕ) × (ℕ × ℕ × Bool × List ℕ)) × ℕ =>
      p.1.2) E encFSt := by fun_prop
  have hv := (ComputableInPolyTime.fst encNat (encPair encNat (encPair encBool (encList encNat)))).comp hst
  have hr1 := (ComputableInPolyTime.snd encNat (encPair encNat (encPair encBool (encList encNat)))).comp hst
  have hf := (ComputableInPolyTime.fst encNat (encPair encBool (encList encNat))).comp hr1
  have hr2 := (ComputableInPolyTime.snd encNat (encPair encBool (encList encNat))).comp hr1
  have hok := (ComputableInPolyTime.fst encBool (encList encNat)).comp hr2
  have hacc := (ComputableInPolyTime.snd encBool (encList encNat)).comp hr2
  have hi : ComputableInPolyTime (fun p : ((WDag × ℕ × ℕ × List ℕ) × (ℕ × ℕ × Bool × List ℕ)) × ℕ =>
      p.2) E encNat := by fun_prop
  have ha : ComputableInPolyTime (fun p : ((WDag × ℕ × ℕ × List ℕ) × (ℕ × ℕ × Bool × List ℕ)) × ℕ =>
      (outA p.1.1.1 p.1.2.1).getD p.2 dfltA) E encWArc := getD_bin _ (outA' hG hv) hi
  have hlv := live' hG hv
  have hc : ComputableInPolyTime (fun p : ((WDag × ℕ × ℕ × List ℕ) × (ℕ × ℕ × Bool × List ℕ)) × ℕ =>
      p.1.2.2.2.1 && decide (0 < p.1.2.2.1) && live p.1.1.1 p.1.2.1) E encBool := by
    have h0 : ComputableInPolyTime (fun p : ((WDag × ℕ × ℕ × List ℕ) × (ℕ × ℕ × Bool × List ℕ)) × ℕ =>
        decide (0 < p.1.2.2.1)) E encBool := by fun_prop
    fun_prop
  have hhead : ComputableInPolyTime (fun p : ((WDag × ℕ × ℕ × List ℕ) × (ℕ × ℕ × Bool × List ℕ)) × ℕ =>
      ((outA p.1.1.1 p.1.2.1).getD p.2 dfltA).2.1) E encNat := by fun_prop
  have hlab : ComputableInPolyTime (fun p : ((WDag × ℕ × ℕ × List ℕ) × (ℕ × ℕ × Bool × List ℕ)) × ℕ =>
      optL ((outA p.1.1.1 p.1.2.1).getD p.2 dfltA).2.2.1) E (encList encNat) := by
    have : ComputableInPolyTime (fun p : ((WDag × ℕ × ℕ × List ℕ) × (ℕ × ℕ × Bool × List ℕ)) × ℕ =>
        ((outA p.1.1.1 p.1.2.1).getD p.2 dfltA).2.2.1) E (encOption encNat) := by fun_prop
    exact optL' this
  have hf1 : ComputableInPolyTime (fun p : ((WDag × ℕ × ℕ × List ℕ) × (ℕ × ℕ × Bool × List ℕ)) × ℕ =>
      p.1.2.2.1 - 1) E encNat := by fun_prop
  have hacc' := ComputableInPolyTime.listAppend' hacc hlab
  have hyes := hhead.prod (hf1.prod ((show ComputableInPolyTime
    (fun _ : ((WDag × ℕ × ℕ × List ℕ) × (ℕ × ℕ × Bool × List ℕ)) × ℕ => true) E encBool by fun_prop).prod hacc'))
  have hno := hv.prod (hf.prod ((show ComputableInPolyTime
    (fun _ : ((WDag × ℕ × ℕ × List ℕ) × (ℕ × ℕ × Bool × List ℕ)) × ℕ => false) E encBool by fun_prop).prod hacc))
  have h := ComputableInPolyTime.ite' hc hyes hno
  unfold fStep
  exact h
theorem ffold_poly : ComputableInPolyTime (fun x : WDag × ℕ × ℕ × List ℕ =>
    x.2.2.2.foldl (fStep x.1) (x.2.2.1, x.2.1, true, [])) encWIn encFSt := by
  refine ComputableInPolyTime.foldlWithInput_of_bounded_growth (encA := encNat) (encL := encList encNat)
    (list := fun x : WDag × ℕ × ℕ × List ℕ => x.2.2.2) (init := fun x => (x.2.2.1, x.2.1, true, []))
    (step := fun x st i => fStep x.1 st i)
    (by fun_prop) ⟨by fun_prop, ?_, inferInstance, inferInstance⟩
    (growth := fun x => 4 * (encWIn x).length + 5)
    ⟨PolyBounded.of_forall_le 5 1 (fun L => by nlinarith), ?_⟩
  · exact fStep_poly
  intro x st i _
  have hG : (encG x.1).length ≤ (encWIn x).length := enc_le_pair_left _ _ x
  have ha := arc_size_le x.1 st.1 i
  have hsub : Nat.size (st.2.1 - 1) ≤ Nat.size st.2.1 := size_mono (Nat.sub_le _ _)
  unfold fStep
  split_ifs
  · simp only [length_encPair, len_encNat, encBool_apply, List.length_singleton, encList_append']
    omega
  · simp only [length_encPair, len_encNat, encBool_apply, List.length_singleton]
    omega
theorem follow_poly : ComputableInPolyTime (fun x : WDag × ℕ × ℕ × List ℕ => follow x.1 x.2.1 x.2.2.1 x.2.2.2)
    encWIn (encList encNat) := by
  have heq : (fun x : WDag × ℕ × ℕ × List ℕ => follow x.1 x.2.1 x.2.2.1 x.2.2.2) =
      fun x => (x.2.2.2.foldl (fStep x.1) (x.2.2.1, x.2.1, true, [])).2.2.2 := by
    funext x; rw [follow_eq]; simp
  rw [heq]
  have h := ffold_poly
  have h1 := (ComputableInPolyTime.snd encNat (encPair encNat (encPair encBool (encList encNat)))).comp h
  have h2 := (ComputableInPolyTime.snd encNat (encPair encBool (encList encNat))).comp h1
  have h3 := (ComputableInPolyTime.snd encBool (encList encNat)).comp h2
  exact h3
@[fun_prop]
theorem follow' {γ : Type} {encIn : γ ↪ List Bool} {G : γ → WDag} {f v : γ → ℕ} {l : γ → List ℕ}
    (hG : ComputableInPolyTime G encIn encG) (hf : ComputableInPolyTime f encIn encNat)
    (hv : ComputableInPolyTime v encIn encNat) (hl : ComputableInPolyTime l encIn (encList encNat)) :
    ComputableInPolyTime (fun x => follow (G x) (f x) (v x) (l x)) encIn (encList encNat) := by
  have h := follow_poly.comp (hG.prod (hf.prod (hv.prod hl)))
  exact h
end ALG2
end CoordBoundaries.Throughput
end


