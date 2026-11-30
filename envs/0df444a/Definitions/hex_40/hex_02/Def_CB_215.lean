-- Prove2me | Definitions.hex_40.hex_02.Def_CB_215
-- name    : CB_215
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T04:46:44.313924+00:00
-- url     : https://prove2.me/theorems/4002e830-b564-56e8-8659-2af8d38a19a7
-- title:
--   Coordinating Boundaries library, part 215
-- statement:
--   Part of the formal library for the mission *Coordinating Boundaries: Improved Approximation Algorithms for Unweighted Non-Preemptive Throughput Maximization* (Tong–Xu). This unit concatenates the Lean modules `Solutions.SLP.Poly1`, `Solutions.SLP.Poly2`, `Solutions.SLP.Poly3`, `Solutions.SLP.Poly4` in dependency order (each in its own section). They provide the algorithmic components (polynomial-time list programs over Complexitylib encodings, the word-RAM bridge, LP solving, sampling and rounding lemmas) used in the proof of Theorem 1.1. It imports `Definitions.Def_CB_129`, `Definitions.Def_CB_28`, `Definitions.Def_CB_60`, `Definitions.Def_CB_21`.
-- source:
--   Tong–Xu, Coordinating Boundaries (mission resources); modules listed in the description

import Definitions.hex_95.hex_82.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_EraseDupsBy
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Definitions.hex_7b.hex_e3.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Int_Binary
import Definitions.hex_03.hex_a6.Def_CB_129
import Definitions.hex_2e.hex_e8.Def_CB_28
import Definitions.hex_ab.hex_19.Def_CB_60
import Definitions.hex_d5.hex_0d.Def_CB_21

section
open Turing Turing.MultiTapeTM
namespace CoordBoundaries.Throughput.SLP
open Alg M1 M2 M1.R1.Ex
local notation "T" => ComputableTidilyInPolyTime
abbrev encK : Key ↪ List Bool := encPair encNat (encPair (encList encNat) (encList (encList encNat)))
section Gen
variable {γ α : Type} {enc : γ ↪ List Bool} {encA : α ↪ List Bool}
@[fun_prop]
theorem getD_u {l : γ → List α} {i : γ → ℕ} (d : α) (hl : T l enc (encList encA)) (hi : T i enc encUnary) :
    T (fun x => (l x).getD (i x) d) enc encA :=
  (ComputableTidilyInPolyTime.listGetD d).comp (hl.prod hi)
end Gen
theorem Us_bin : T (fun n => Us n) encUnary (encList (encList encNat)) := by
  have h0 : T (fun n => Us n) encUnary (encList (encList encUnary)) := by unfold Us; fun_prop
  have h := (ComputableTidilyInPolyTime.map (ComputableTidilyInPolyTime.map
    ComputableTidilyInPolyTime.unary_to_binary)).comp h0
  simpa [Function.comp_def] using h
theorem disjL_t : T (fun p : List ℕ × List ℕ => disjL p.1 p.2) (encPair (encList encNat) (encList encNat)) encBool := by
  unfold disjL; fun_prop
@[fun_prop]
theorem disjL_b {γ : Type} {enc : γ ↪ List Bool} {a b : γ → List ℕ} (ha : T a enc (encList encNat))
    (hb : T b enc (encList encNat)) : T (fun x => disjL (a x) (b x)) enc encBool := disjL_t.comp (ha.prod hb)
theorem djT_t : T djT (encList (encList encNat)) encBool := by
  unfold djT; fun_prop
@[fun_prop]
theorem djT_b {γ : Type} {enc : γ ↪ List Bool} {a : γ → List (List ℕ)} (ha : T a enc (encList (encList encNat))) :
    T (fun x => djT (a x)) enc encBool := djT_t.comp ha
theorem restr_t : T (fun p : List ℕ × List ℕ × List (List ℕ) => restr p.1 p.2.1 p.2.2)
    (encPair (encList encNat) (encPair (encList encNat) (encList (encList encNat)))) (encList (encList encNat)) := by
  unfold restr
  have := ComputableTidilyInPolyTime.idxOf encNat
  fun_prop
@[fun_prop]
theorem restr_b {γ : Type} {enc : γ ↪ List Bool} {U V : γ → List ℕ} {a : γ → List (List ℕ)}
    (hU : T U enc (encList encNat)) (hV : T V enc (encList encNat)) (ha : T a enc (encList (encList encNat))) :
    T (fun x => restr (U x) (V x) (a x)) enc (encList (encList encNat)) := restr_t.comp (hU.prod (hV.prod ha))
section Gen2
variable {γ α : Type} {enc : γ ↪ List Bool} {encA : α ↪ List Bool}
@[fun_prop]
theorem range_b {n : γ → ℕ} (hn : T n enc encUnary) : T (fun x => List.range (n x)) enc (encList encNat) := by
  have h := (ComputableTidilyInPolyTime.map ComputableTidilyInPolyTime.unary_to_binary).comp
    (ComputableTidilyInPolyTime.range.comp hn)
  simpa [Function.comp_def] using h
@[fun_prop]
theorem getD_b {l : γ → List α} {i : γ → ℕ} (d : α) (hl : T l enc (encList encA)) (hi : T i enc encNat) :
    T (fun x => (l x).getD (i x) d) enc encA :=
  ComputableTidilyInPolyTime.listGetD_binary d hl hi
theorem len_b {l : γ → List α} (hl : T l enc (encList encA)) : T (fun x => (l x).length) enc encNat :=
  ComputableTidilyInPolyTime.unary_to_binary.comp ((ComputableTidilyInPolyTime.length_list encA).comp hl)
end Gen2
theorem maxL_poly : ComputableInPolyTime (fun l : List ℕ => l.foldl max 0) (encList encNat) encNat := by
  refine ComputableInPolyTime.foldlWithInput_of_bounded_growth (encA := encNat) (encL := encList encNat)
    (list := fun l : List ℕ => l) (init := fun _ => 0) (step := fun _ c t => max c t)
    (by fun_prop) ⟨by fun_prop, by fun_prop, inferInstance, inferInstance⟩
    (growth := fun l => (encList encNat l).length) ⟨PolyBounded.of_forall_le 1 1 (fun l => by nlinarith), ?_⟩
  intro l c t ht
  simp only [len_encNat]
  have h1 := size_max c t
  have h2 := elem_le encNat l t ht
  rw [len_encNat] at h2
  omega
theorem foldl_max_eq : ∀ (l : List ℕ) (a : ℕ), l.foldl max a = max a (l.foldr max 0) := by
  intro l
  induction l with
  | nil => intro a; simp
  | cons b l ih => intro a; simp only [List.foldl_cons, List.foldr_cons, ih]; omega
theorem foldr_max_eq (l : List ℕ) : l.foldr max 0 = l.foldl max 0 := by
  rw [foldl_max_eq]; simp
@[fun_prop]
theorem Us_b {γ : Type} {enc : γ ↪ List Bool} {n : γ → ℕ} (hn : T n enc encUnary) :
    T (fun x => Us (n x)) enc (encList (encList encNat)) := Us_bin.comp hn
theorem subs_t : T (fun p : ℕ × List ℕ => subs p.1 p.2) (encPair encUnary (encList encNat)) (encList (encList encNat)) := by
  unfold subs; fun_prop
@[fun_prop]
theorem subs_b {γ : Type} {enc : γ ↪ List Bool} {n : γ → ℕ} {U : γ → List ℕ}
    (hn : T n enc encUnary) (hU : T U enc (encList encNat)) :
    T (fun x => subs (n x) (U x)) enc (encList (encList encNat)) := subs_t.comp (hn.prod hU)
theorem labC_t : T labC (encOption encNat) encNat := by
  have h : T (fun o : Option ℕ => o.elim 0 (fun j => j + 1)) (encOption encNat) encNat := by
    refine ComputableTidilyInPolyTime.optionElimWithInput (encB := encNat) (body := fun _ j => j + 1) ?_ ?_ ?_
    · exact ComputableTidilyInPolyTime.id'
    · exact ComputableTidilyInPolyTime.const 0
    · fun_prop
  exact h
@[fun_prop]
theorem labC_b {γ : Type} {enc : γ ↪ List Bool} {o : γ → Option ℕ} (ho : T o enc (encOption encNat)) :
    T (fun x => labC (o x)) enc encNat := labC_t.comp ho
abbrev encArc' : Arc ↪ List Bool := encPair encNat (encPair encNat (encOption encNat))
theorem nodes_t : T nodes (encList encArc') (encList encNat) := by
  unfold nodes
  simp only [foldr_max_eq]
  have hl : T (fun G : List Arc => G.map (·.1) ++ G.map (·.2.1)) (encList encArc') (encList encNat) := by fun_prop
  have he : T (fun G : List Arc => (G.map (·.1) ++ G.map (·.2.1)).eraseDupsBy (fun a b => decide (a = b)))
      (encList encArc') (encList encNat) := by
    refine (ComputableInPolyTime.eraseDupsByWithInput (r := fun _ a b => decide (a = b)) hl.computableInPolyTime ?_).tidy
    apply ComputableTidilyInPolyTime.computableInPolyTime
    fun_prop
  have hm : T (fun G : List Arc => (G.map fun a => a.2.1).foldl max 0) (encList encArc') encNat :=
    maxL_poly.tidy.comp (by fun_prop)
  refine ComputableTidilyInPolyTime.filterWithInput (test := fun G v => decide (v ≠ 0) && decide (v ≠ (G.map fun a => a.2.1).foldl max 0)) he ?_
  have hm' := hm.comp (ComputableTidilyInPolyTime.fst (encList encArc') encNat)
  fun_prop
@[fun_prop]
theorem nodes_b {γ : Type} {enc : γ ↪ List Bool} {G : γ → List Arc} (hG : T G enc (encList encArc')) :
    T (fun x => nodes (G x)) enc (encList encNat) := nodes_t.comp hG
theorem subsC_states (fuel : ℕ) (l : List ℕ) (i : ℕ) :
    ∀ s ∈ (l.take i).foldl (fun acc a => (acc ++ acc.map (· ++ [a])).take fuel) [[]], s.Sublist l := by
  intro s hs
  obtain ⟨B, hB, C, hC, rfl⟩ := subs_step_sub fuel _ _ s hs
  simp at hB; subst hB
  simpa using hC.trans (List.take_sublist i l)
theorem subsC_len (fuel : ℕ) (l : List ℕ) (i : ℕ) :
    ((l.take i).foldl (fun acc a => (acc ++ acc.map (· ++ [a])).take fuel) [[]]).length ≤ fuel + 1 := by
  generalize l.take i = m
  cases m using List.reverseRecOn with
  | nil => simp
  | append_singleton m a _ => simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_take]; omega
theorem encL_sublist (s l : List ℕ) (h : s.Sublist l) : (encList encNat s).length ≤ (encList encNat l).length := by
  rw [length_encList, length_encList]
  exact (h.map _).sum_le_sum (fun _ _ => Nat.zero_le _)
theorem subsC_t : T (fun p : ℕ × List ℕ => subsC p.1 p.2) (encPair encUnary (encList encNat)) (encList (encList encNat)) := by
  unfold subsC
  have hs : T (fun p : (ℕ × List (List ℕ)) × ℕ => (p.1.2 ++ p.1.2.map (· ++ [p.2])).take p.1.1)
      (encPair (encPair encUnary (encList (encList encNat))) encNat) (encList (encList encNat)) := by fun_prop
  have h1 := (ComputableTidilyInPolyTime.fst encUnary (encList encNat)).polyBounded_length
  have h2 := (ComputableTidilyInPolyTime.snd encUnary (encList encNat)).polyBounded_length
  refine ComputableTidilyInPolyTime.foldlWith (par := Prod.fst) (list := Prod.snd) (init := fun _ => [[]])
    (step := fun fuel acc a => (acc ++ acc.map (· ++ [a])).take fuel) (encP := encUnary) (encA := encNat)
    (encL := encList encNat) (ComputableTidilyInPolyTime.fst _ _) (ComputableTidilyInPolyTime.snd _ _)
    (ComputableTidilyInPolyTime.const _) hs
    (B := fun p => ((encUnary p.1).length + 1) * (2 * (encList encNat p.2).length + 1))
    ((h1.add (PolyBounded.const 1)).mul ((PolyBounded.const 2).mul h2 |>.add (PolyBounded.const 1))) ?_
  intro p i _
  rw [length_encList]
  have hlen := subsC_len p.1 p.2 i
  have hall : ∀ s ∈ ((p.2.take i).foldl (fun acc a => (acc ++ acc.map (· ++ [a])).take p.1) [[]]).map
      (fun a => 2 * (encList encNat a).length + 1), s ≤ 2 * (encList encNat p.2).length + 1 := by
    intro s hs
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hs
    have := encL_sublist a p.2 (subsC_states p.1 p.2 i a ha)
    omega
  have := List.sum_le_card_nsmul _ _ hall
  simp only [List.length_map, smul_eq_mul, encUnary_apply, List.length_replicate] at this ⊢
  calc _ ≤ _ := this
    _ ≤ _ := Nat.mul_le_mul_right _ hlen
@[fun_prop]
theorem subsC_b {γ : Type} {enc : γ ↪ List Bool} {f : γ → ℕ} {l : γ → List ℕ}
    (hf : T f enc encUnary) (hl : T l enc (encList encNat)) :
    T (fun x => subsC (f x) (l x)) enc (encList (encList encNat)) := subsC_t.comp (hf.prod hl)
end CoordBoundaries.Throughput.SLP
end
section
open Turing Turing.MultiTapeTM
namespace CoordBoundaries.Throughput.SLP
open Alg M1 M2 M1.R1.Ex
local notation "T" => ComputableTidilyInPolyTime
abbrev encSIn : SIn ↪ List Bool :=
  encPair (encPair encNat (encPair encNat (encPair encNat encUnary)))
    (encPair encPL (encPair encRho (encPair (encList (encList (encList encNat))) encL)))
abbrev encDI : (ℕ × ℕ) × PartL × List (List ℕ) × ℕ × List ℕ × List ℕ × LInst ↪ List Bool :=
  encPair (encPair encNat encUnary) (encPair encPL (encPair encRho (encPair encNat
    (encPair (encList encNat) (encPair (encList encNat) encL)))))
section Acc
variable {γ : Type} {enc : γ ↪ List Bool} {x : γ → SIn}
@[fun_prop] theorem qX_t (hx : T x enc encSIn) : T (fun g => qX (x g)) enc encNat := hx.fst'.fst'
@[fun_prop] theorem ΔX_t (hx : T x enc encSIn) : T (fun g => ΔX (x g)) enc encNat := hx.fst'.snd'.fst'
@[fun_prop] theorem KX_t (hx : T x enc encSIn) : T (fun g => KX (x g)) enc encNat := hx.fst'.snd'.snd'.fst'
@[fun_prop] theorem fuelX_t (hx : T x enc encSIn) : T (fun g => fuelX (x g)) enc encUnary := hx.fst'.snd'.snd'.snd'
@[fun_prop] theorem plX_t (hx : T x enc encSIn) : T (fun g => plX (x g)) enc encPL := hx.snd'.fst'
@[fun_prop] theorem ρX_t (hx : T x enc encSIn) : T (fun g => ρX (x g)) enc encRho := hx.snd'.snd'.fst'
@[fun_prop] theorem HsX_t (hx : T x enc encSIn) : T (fun g => HsX (x g)) enc (encList (encList (encList encNat))) :=
  hx.snd'.snd'.snd'.fst'
@[fun_prop] theorem LX_t (hx : T x enc encSIn) : T (fun g => LX (x g)) enc encL := hx.snd'.snd'.snd'.snd'
@[fun_prop] theorem lenX_t (hx : T x enc encSIn) : T (fun g => lenX (x g)) enc encUnary :=
  (ComputableTidilyInPolyTime.length_list encNat).comp hx.snd'.fst'.snd'
@[fun_prop] theorem nX_t (hx : T x enc encSIn) : T (fun g => nX (x g)) enc encUnary :=
  (ComputableTidilyInPolyTime.length_list _).comp hx.snd'.snd'.snd'.snd'.snd'
@[fun_prop] theorem mX_t (hx : T x enc encSIn) : T (fun g => mX (x g)) enc encNat := hx.snd'.snd'.snd'.snd'.fst'
@[fun_prop] theorem nsX_t (hx : T x enc encSIn) : T (fun g => nsX (x g)) enc encNat := by
  unfold nsX
  refine len_b (encA := encNat) ?_
  refine (ComputableInPolyTime.eraseDupsByWithInput (r := fun _ a b => decide (a = b))
    hx.snd'.fst'.snd'.computableInPolyTime ?_).tidy
  apply ComputableTidilyInPolyTime.computableInPolyTime
  fun_prop
@[fun_prop] theorem cps_t (hx : T x enc encSIn) : T (fun g => cps (x g)) enc (encList (encList (encList encNat))) := by
  unfold cps
  have h1 := HsX_t hx
  have h2 := lenX_t hx
  refine ComputableTidilyInPolyTime.ite_decide ?_ ?_ h1
  · exact ComputableTidilyInPolyTime.decide_eq' ((ComputableTidilyInPolyTime.length_list _).comp h1)
      (ComputableTidilyInPolyTime.const 0)
  · exact ComputableTidilyInPolyTime.cons' (ComputableTidilyInPolyTime.replicate h2 (ComputableTidilyInPolyTime.const _))
      (ComputableTidilyInPolyTime.const _)
@[fun_prop] theorem ncX_t (hx : T x enc encSIn) : T (fun g => ncX (x g)) enc encUnary :=
  (ComputableTidilyInPolyTime.length_list _).comp (cps_t hx)
@[fun_prop] theorem hX_t (hx : T x enc encSIn) : T (fun g => hX (x g)) enc encNat := by
  unfold hX
  have := ComputableTidilyInPolyTime.unary_to_binary.comp (nX_t hx)
  have := ComputableTidilyInPolyTime.unary_to_binary.comp (lenX_t hx)
  fun_prop
variable {c k : γ → ℕ} {A : γ → List ℕ}
@[fun_prop] theorem hAt_t (hx : T x enc encSIn) (hc : T c enc encNat) (hk : T k enc encNat) :
    T (fun g => hAt (x g) (c g) (k g)) enc (encList encNat) := by
  unfold hAt
  exact getD_b [] (getD_b [] (cps_t hx) hc) hk
@[fun_prop] theorem canon_t (hx : T x enc encSIn) (hc : T c enc encNat) (hk : T k enc encNat) :
    T (fun g => canon (x g) (c g) (k g)) enc (encList encNat) := by
  unfold canon
  refine ComputableTidilyInPolyTime.filterWithInput (test := fun g j => decide (j ∈ hAt (x g) (c g) (k g)))
    (range_b (nX_t hx)) ?_
  exact ComputableTidilyInPolyTime.decide_mem
    (hAt_t (hx.comp (ComputableTidilyInPolyTime.fst _ _)) (hc.comp (ComputableTidilyInPolyTime.fst _ _))
      (hk.comp (ComputableTidilyInPolyTime.fst _ _))) (ComputableTidilyInPolyTime.snd _ _)
@[fun_prop] theorem stl_t (hx : T x enc encSIn) (hc : T c enc encNat) (hk : T k enc encNat) :
    T (fun g => stl (x g) (c g) (k g)) enc (encList (encList encNat)) := by
  unfold stl
  exact subsC_b (fuelX_t hx) (canon_t hx hc hk)
variable {dg : DagF}
@[fun_prop] theorem dagOf_t (hdg : T dg encDI (encList encArc)) (hx : T x enc encSIn) (hc : T c enc encNat)
    (hk : T k enc encNat) (hA : T A enc (encList encNat)) :
    T (fun g => dagOf (x g) dg (c g) (k g) (A g)) enc (encList encArc) := by
  unfold dagOf
  exact hdg.comp (((KX_t hx).prod (fuelX_t hx)).prod ((plX_t hx).prod ((ρX_t hx).prod (hk.prod
    ((canon_t hx hc hk).prod (hA.prod (LX_t hx)))))))
end Acc
section Keys
variable {γ : Type} {enc : γ ↪ List Bool} {x : γ → SIn} {dg : DagF}
variable {c k : γ → ℕ} {A : γ → List ℕ} {U : γ → List ℕ}
@[fun_prop] theorem tupS_t (hx : T x enc encSIn) (hc : T c enc encNat) (hU : T U enc (encList encNat)) :
    T (fun g => tupS (x g) (c g) (U g)) enc (encList (encList (encList encNat))) := by
  unfold tupS tupsRaw
  have hl := (ComputableTidilyInPolyTime.length_list encNat).comp hU
  fun_prop
theorem keysY_t (hx : T x enc encSIn) : T (fun g => keysY (x g)) enc (encList encK) := by
  unfold keysY yK; fun_prop
theorem keysT_t (hx : T x enc encSIn) : T (fun g => keysT (x g)) enc (encList encK) := by
  unfold keysT tK; fun_prop
theorem keysP_t (hx : T x enc encSIn) : T (fun g => keysP (x g)) enc (encList encK) := by
  unfold keysP pK; fun_prop
@[fun_prop] theorem fK_t {e : γ → ℕ} {a : γ → Arc} (hc : T c enc encNat) (hk : T k enc encNat)
    (hA : T A enc (encList encNat)) (he : T e enc encNat) (ha : T a enc encArc) :
    T (fun g => fK (c g) (k g) (A g) (e g) (a g)) enc encK := by
  unfold fK; fun_prop
theorem fstT {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool} {f : γ → β} (hf : T f enc encB) :
    T (fun p : γ × α => f p.1) (encPair enc encA) encB := hf.comp (ComputableTidilyInPolyTime.fst _ _)
theorem arcsK_t (hdg : T dg encDI (encList encArc)) (hx : T x enc encSIn) (hc : T c enc encNat)
    (hk : T k enc encNat) (hA : T A enc (encList encNat)) :
    T (fun g => arcsK (x g) dg (c g) (k g) (A g)) enc (encList encK) := by
  unfold arcsK
  have hD := dagOf_t hdg hx hc hk hA
  refine ComputableTidilyInPolyTime.mapWithInput (range_b ((ComputableTidilyInPolyTime.length_list _).comp hD)) ?_
  have hD' := fstT (encA := encNat) hD
  have ha := getD_b (0, 0, none) hD' (ComputableTidilyInPolyTime.snd enc encNat)
  exact fK_t (fstT hc) (fstT hk) (fstT hA) (ComputableTidilyInPolyTime.snd enc encNat) ha
theorem keysF_t (hdg : T dg encDI (encList encArc)) (hx : T x enc encSIn) :
    T (fun g => keysF (x g) dg) enc (encList encK) := by
  unfold keysF
  refine ComputableTidilyInPolyTime.flatMapWithInput (range_b (ncX_t hx)) ?_
  have hx1 := fstT (encA := encNat) hx
  refine ComputableTidilyInPolyTime.flatMapWithInput (range_b (lenX_t hx1)) ?_
  have hx2 := fstT (encA := encNat) hx1
  have hc2 : T (fun p : (γ × ℕ) × ℕ => p.1.2) (encPair (encPair enc encNat) encNat) encNat := by fun_prop
  refine ComputableTidilyInPolyTime.flatMapWithInput (stl_t hx2 hc2 (ComputableTidilyInPolyTime.snd _ _)) ?_
  exact arcsK_t hdg (fstT hx2) (fstT hc2) (fstT (ComputableTidilyInPolyTime.snd _ _))
    (ComputableTidilyInPolyTime.snd _ _)
theorem keysPi_t (hx : T x enc encSIn) : T (fun g => keysPi (x g)) enc (encList encK) := by
  unfold keysPi πK; fun_prop
theorem keys_t (hdg : T dg encDI (encList encArc)) (hx : T x enc encSIn) :
    T (fun g => keys (x g) dg) enc (encList encK) := by
  unfold keys
  exact ComputableTidilyInPolyTime.listAppend' (ComputableTidilyInPolyTime.listAppend'
    (ComputableTidilyInPolyTime.listAppend' (ComputableTidilyInPolyTime.listAppend' (keysY_t hx) (keysT_t hx))
      (keysP_t hx)) (keysF_t hdg hx)) (keysPi_t hx)
end Keys
end CoordBoundaries.Throughput.SLP
end
section
open Turing Turing.MultiTapeTM
namespace CoordBoundaries.Throughput.SLP
open Alg M1 M2 M1.R1.Ex
local notation "T" => ComputableTidilyInPolyTime
section Gen
variable {γ : Type} {enc : γ ↪ List Bool}
@[fun_prop] theorem natCast_b {f : γ → ℕ} (hf : T f enc encNat) : T (fun g => ((f g : ℕ) : ℤ)) enc encIntBin :=
  ComputableTidilyInPolyTime.intBin_natCast.comp hf
@[fun_prop] theorem neg_b {f : γ → ℤ} (hf : T f enc encIntBin) : T (fun g => -(f g)) enc encIntBin :=
  ComputableTidilyInPolyTime.intBin_neg.comp hf
theorem rowsOf_t {D : Type} {encD : D ↪ List Bool} {ks : γ → List Key} {ds : γ → List D}
    {cf : D → Key → ℤ} {bd : D → ℤ} (hks : T ks enc (encList encK)) (hds : T ds enc (encList encD))
    (hcf : T (fun p : D × Key => cf p.1 p.2) (encPair encD encK) encIntBin) (hbd : T bd encD encIntBin) :
    T (fun g => rowsOf (ks g) (ds g) cf bd) enc (encList (encPair (encList encIntBin) encIntBin)) := by
  unfold rowsOf
  refine ComputableTidilyInPolyTime.mapWithInput hds ?_
  refine ComputableTidilyInPolyTime.prod ?_ (hbd.comp (ComputableTidilyInPolyTime.snd _ _))
  refine ComputableTidilyInPolyTime.mapWithInput (hks.comp (ComputableTidilyInPolyTime.fst _ _)) ?_
  exact hcf.comp (((ComputableTidilyInPolyTime.fst _ _).snd').prod (ComputableTidilyInPolyTime.snd _ _))
end Gen
abbrev encD4 : ℕ × ℕ × ℕ × ℕ ↪ List Bool := encPair encNat (encPair encNat (encPair encNat encNat))
abbrev encDN : ℤ × ℕ × ℕ ↪ List Bool := encPair encIntBin (encPair encNat encNat)
abbrev encDL : ℤ × ℕ × ℕ × ℕ ↪ List Bool := encPair encIntBin (encPair encNat (encPair encNat encNat))
abbrev encDR : ℤ × ℕ × ℕ × List ℕ ↪ List Bool := encPair encIntBin (encPair encNat (encPair encNat (encList encNat)))
abbrev encDC : ℤ × ℕ × ℕ × List ℕ × ℕ ↪ List Bool :=
  encPair encIntBin (encPair encNat (encPair encNat (encPair (encList encNat) encNat)))
abbrev encDP : ℤ × ℕ × List ℕ ↪ List Bool := encPair encIntBin (encPair encNat (encList encNat))
abbrev encDM : ℤ × ℕ × List ℕ × List ℕ × List (List ℕ) ↪ List Bool :=
  encPair encIntBin (encPair encNat (encPair (encList encNat) (encPair (encList encNat) (encList (encList encNat)))))
theorem cJob_t : T (fun p : ℕ × Key => cJob p.1 p.2) (encPair encNat encK) encIntBin := by
  unfold cJob; fun_prop
theorem cDen_t : T (fun p : ℤ × Key => cDen p.2) (encPair encIntBin encK) encIntBin := by
  unfold cDen; fun_prop
theorem cEpi_t : T (fun p : (ℕ × ℕ × ℕ × ℕ) × Key => cEpi p.1 p.2) (encPair encD4 encK) encIntBin := by
  unfold cEpi yK tK; fun_prop
theorem cNorm_t : T (fun p : (ℤ × ℕ × ℕ) × Key => cNorm p.1 p.2) (encPair encDN encK) encIntBin := by
  unfold cNorm; fun_prop
theorem isArc_t : T (fun p : (ℕ × ℕ) × Key => isArc p.1.1 p.1.2 p.2) (encPair (encPair encNat encNat) encK) encBool := by
  unfold isArc
  have : T (fun p : (ℕ × ℕ) × Key => p.2.2.1.take 2) (encPair (encPair encNat encNat) encK) (encList encNat) :=
    ComputableTidilyInPolyTime.listTakeWithInput (by fun_prop) (ComputableTidilyInPolyTime.const 2)
  fun_prop
@[fun_prop] theorem isArc_b {γ : Type} {enc : γ ↪ List Bool} {c k : γ → ℕ} {key : γ → Key}
    (hc : T c enc encNat) (hk : T k enc encNat) (hkey : T key enc encK) :
    T (fun g => isArc (c g) (k g) (key g)) enc encBool := isArc_t.comp ((hc.prod hk).prod hkey)
theorem cLab_t : T (fun p : (ℤ × ℕ × ℕ × ℕ) × Key => cLab p.1 p.2) (encPair encDL encK) encIntBin := by
  unfold cLab yK; fun_prop
theorem cRoot_t : T (fun p : (ℤ × ℕ × ℕ × List ℕ) × Key => cRoot p.1 p.2) (encPair encDR encK) encIntBin := by
  unfold cRoot pK; fun_prop
theorem cCons_t : T (fun p : (ℤ × ℕ × ℕ × List ℕ × ℕ) × Key => cCons p.1 p.2) (encPair encDC encK) encIntBin := by
  unfold cCons; fun_prop
theorem cPN_t : T (fun p : (ℤ × ℕ × List ℕ) × Key => cPN p.1 p.2) (encPair encDP encK) encIntBin := by
  unfold cPN; fun_prop
theorem cPM_t : T (fun p : (ℤ × ℕ × List ℕ × List ℕ × List (List ℕ)) × Key => cPM p.1 p.2)
    (encPair encDM encK) encIntBin := by
  unfold cPM πK; fun_prop
theorem cPS_t : T (fun p : (ℤ × ℕ × ℕ × List ℕ) × Key => cPS p.1 p.2) (encPair encDR encK) encIntBin := by
  unfold cPS πK pK; fun_prop
theorem cObj_t : T (fun p : ℕ × Key => cObj p.1 p.2) (encPair encNat encK) encIntBin := by
  unfold cObj; fun_prop
section Desc
variable {γ : Type} {enc : γ ↪ List Bool} {x : γ → SIn} {dg : DagF}
@[fun_prop] theorem minH_t (hx : T x enc encSIn) : T (fun g => min (hX (x g) + 1) (fuelX (x g))) enc encUnary := by
  have h := (ComputableInPolyTime.binary_min_unary.tidy).comp ((fuelX_t hx).prod
    (ComputableTidilyInPolyTime.binary_add' (hX_t hx) (ComputableTidilyInPolyTime.const 1)))
  simpa [Function.comp_def, min_comm] using h
theorem dJob_t (hx : T x enc encSIn) : T (fun g => dJob (x g)) enc (encList encNat) := by
  unfold dJob; fun_prop
theorem dDen_t (hx : T x enc encSIn) : T (fun g => dDen (x g)) enc (encList encIntBin) := by
  unfold dDen
  have := ComputableTidilyInPolyTime.unary_to_binary.comp (lenX_t hx)
  fun_prop
theorem dEpi_t (hx : T x enc encSIn) : T (fun g => dEpi (x g)) enc (encList encD4) := by
  unfold dEpi; fun_prop
theorem dNorm_t (hx : T x enc encSIn) : T (fun g => dNorm (x g)) enc (encList encDN) := by
  unfold dNorm sgns; fun_prop
theorem dLab_t (hx : T x enc encSIn) : T (fun g => dLab (x g)) enc (encList encDL) := by
  unfold dLab sgns; fun_prop
theorem dRoot_t (hx : T x enc encSIn) : T (fun g => dRoot (x g)) enc (encList encDR) := by
  unfold dRoot sgns; fun_prop
theorem dPN_t (hx : T x enc encSIn) : T (fun g => dPN (x g)) enc (encList encDP) := by
  unfold dPN sgns; fun_prop
theorem dPM_t (hx : T x enc encSIn) : T (fun g => dPM (x g)) enc (encList encDM) := by
  unfold dPM sgns; fun_prop
theorem dPS_t (hx : T x enc encSIn) : T (fun g => dPS (x g)) enc (encList encDR) := by
  unfold dPS sgns; fun_prop
end Desc
end CoordBoundaries.Throughput.SLP
end

section
open Turing Turing.MultiTapeTM
namespace CoordBoundaries.Throughput.SLP
open Alg M1 M2 M1.R1.Ex
local notation "T" => ComputableTidilyInPolyTime
abbrev encRow : List ℤ × ℤ ↪ List Bool := encPair (encList encIntBin) encIntBin
abbrev encLP : (List (List ℤ) × List ℤ × List ℤ) ↪ List Bool :=
  encPair (encList (encList encIntBin)) (encPair (encList encIntBin) (encList encIntBin))
abbrev encSol : List (ℕ × ℕ) ↪ List Bool := encList (encPair encNat encNat)
section Rows
variable {γ : Type} {enc : γ ↪ List Bool} {x : γ → SIn} {dg : DagF}
theorem dCons_t (hdg : T dg encDI (encList encArc)) (hx : T x enc encSIn) :
    T (fun g => dCons (x g) dg) enc (encList encDC) := by
  unfold dCons sgns
  refine ComputableTidilyInPolyTime.flatMapWithInput (encA := encIntBin) (ComputableTidilyInPolyTime.const _) ?_
  have hx1 : T (fun p : γ × ℤ => x p.1) (encPair enc encIntBin) encSIn := hx.comp (by fun_prop)
  refine ComputableTidilyInPolyTime.flatMapWithInput (range_b (ncX_t hx1)) ?_
  have hx2 : T (fun p : (γ × ℤ) × ℕ => x p.1.1) (encPair (encPair enc encIntBin) encNat) encSIn := hx.comp (by fun_prop)
  refine ComputableTidilyInPolyTime.flatMapWithInput (range_b (lenX_t hx2)) ?_
  have hx3 : T (fun p : ((γ × ℤ) × ℕ) × ℕ => x p.1.1.1)
      (encPair (encPair (encPair enc encIntBin) encNat) encNat) encSIn := hx.comp (by fun_prop)
  have hc3 : T (fun p : ((γ × ℤ) × ℕ) × ℕ => p.1.2)
      (encPair (encPair (encPair enc encIntBin) encNat) encNat) encNat := by fun_prop
  refine ComputableTidilyInPolyTime.flatMapWithInput (stl_t hx3 hc3 (ComputableTidilyInPolyTime.snd _ _)) ?_
  have hx4 : T (fun p : (((γ × ℤ) × ℕ) × ℕ) × List ℕ => x p.1.1.1.1)
      (encPair (encPair (encPair (encPair enc encIntBin) encNat) encNat) (encList encNat)) encSIn := hx.comp (by fun_prop)
  have hc4 : T (fun p : (((γ × ℤ) × ℕ) × ℕ) × List ℕ => p.1.1.2)
      (encPair (encPair (encPair (encPair enc encIntBin) encNat) encNat) (encList encNat)) encNat := by fun_prop
  have hk4 : T (fun p : (((γ × ℤ) × ℕ) × ℕ) × List ℕ => p.1.2)
      (encPair (encPair (encPair (encPair enc encIntBin) encNat) encNat) (encList encNat)) encNat := by fun_prop
  refine ComputableTidilyInPolyTime.mapWithInput (nodes_b (dagOf_t hdg hx4 hc4 hk4 (ComputableTidilyInPolyTime.snd _ _))) ?_
  fun_prop
theorem rows_t (hdg : T dg encDI (encList encArc)) (hx : T x enc encSIn) :
    T (fun g => rows (x g) dg) enc (encList encRow) := by
  unfold rows
  have hk := keys_t hdg hx
  refine ComputableTidilyInPolyTime.listAppend' (ComputableTidilyInPolyTime.listAppend'
    (ComputableTidilyInPolyTime.listAppend' (ComputableTidilyInPolyTime.listAppend'
    (ComputableTidilyInPolyTime.listAppend' (ComputableTidilyInPolyTime.listAppend'
    (ComputableTidilyInPolyTime.listAppend' (ComputableTidilyInPolyTime.listAppend'
    (ComputableTidilyInPolyTime.listAppend' ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
  · exact rowsOf_t hk (dJob_t hx) cJob_t (ComputableTidilyInPolyTime.const 1)
  · exact rowsOf_t hk (dDen_t hx) cDen_t ComputableTidilyInPolyTime.id'
  · exact rowsOf_t hk (dEpi_t hx) cEpi_t (by fun_prop)
  · exact rowsOf_t hk (dNorm_t hx) cNorm_t (by fun_prop)
  · exact rowsOf_t hk (dLab_t hx) cLab_t (ComputableTidilyInPolyTime.const 0)
  · exact rowsOf_t hk (dRoot_t hx) cRoot_t (ComputableTidilyInPolyTime.const 0)
  · exact rowsOf_t hk (dCons_t hdg hx) cCons_t (ComputableTidilyInPolyTime.const 0)
  · exact rowsOf_t hk (dPN_t hx) cPN_t (by fun_prop)
  · exact rowsOf_t hk (dPM_t hx) cPM_t (ComputableTidilyInPolyTime.const 0)
  · exact rowsOf_t hk (dPS_t hx) cPS_t (ComputableTidilyInPolyTime.const 0)
theorem lpData_t (hdg : T dg encDI (encList encArc)) (hx : T x enc encSIn) :
    T (fun g => lpData (x g) dg) enc encLP := by
  unfold lpData
  have hr := rows_t hdg hx
  refine ComputableTidilyInPolyTime.prod ?_ (ComputableTidilyInPolyTime.prod ?_ ?_)
  · exact (ComputableTidilyInPolyTime.map (ComputableTidilyInPolyTime.fst _ _)).comp hr
  · exact (ComputableTidilyInPolyTime.map (ComputableTidilyInPolyTime.snd _ _)).comp hr
  · refine ComputableTidilyInPolyTime.mapWithInput (keys_t hdg hx) ?_
    exact cObj_t.comp ((qX_t (hx.comp (ComputableTidilyInPolyTime.fst _ _))).prod (ComputableTidilyInPolyTime.snd _ _))
end Rows
theorem lookup_dec {α β : Type} [DecidableEq α] (l : List (α × β)) (a : α) :
    @List.lookup α β instBEqOfDecidableEq a l = (l.find? (fun e => decide (e.1 = a))).map Prod.snd := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    obtain ⟨k, b⟩ := e
    by_cases h : a = k
    · subst h; simp [List.lookup, List.find?]
    · have h1 : (@BEq.beq α instBEqOfDecidableEq a k) = false := by simp [h]
      have h2 : decide (k = a) = false := by simp [Ne.symm h]
      simp only [List.lookup, h1, List.find?, h2, ih]
theorem lookup_lawful' {α β : Type} [i1 : BEq α] [LawfulBEq α] [DecidableEq α] (k : α) (l : List (α × β)) :
    @List.lookup α β i1 k l = @List.lookup α β instBEqOfDecidableEq k l := by
  congr; exact lawful_beq_subsingleton _ _
theorem solV_eq (ks : List Key) (sol : List (ℕ × ℕ)) (k : Key) :
    solV ks sol k = ((ks.zip sol).find? (fun e => decide (e.1 = k))).elim (0, 1) Prod.snd := by
  unfold solV
  rw [lookup_lawful' (i1 := instBEqProd), lookup_dec]
  cases (ks.zip sol).find? (fun e => decide (e.1 = k)) <;> rfl
section Dec
variable {γ : Type} {enc : γ ↪ List Bool}
@[fun_prop] theorem solV_t {ks : γ → List Key} {sol : γ → List (ℕ × ℕ)} {k : γ → Key}
    (hks : T ks enc (encList encK)) (hsol : T sol enc encSol) (hk : T k enc encK) :
    T (fun g => solV (ks g) (sol g) (k g)) enc (encPair encNat encNat) := by
  simp only [solV_eq]
  have hz : T (fun g => (ks g).zip (sol g)) enc (encList (encPair encK (encPair encNat encNat))) :=
    (ComputableTidilyInPolyTime.zip encK (encPair encNat encNat)).comp (hks.prod hsol)
  refine ComputableTidilyInPolyTime.optionElimWithInput (body := fun _ e => e.2)
    (ComputableTidilyInPolyTime.findWithInput hz ?_) (ComputableTidilyInPolyTime.const _) (by fun_prop)
  exact ComputableTidilyInPolyTime.decide_eq' (ComputableTidilyInPolyTime.snd _ _).fst'
    (hk.comp (ComputableTidilyInPolyTime.fst _ _))
theorem withW_eq (G : List Arc) (ws : List (ℕ × ℕ)) :
    withW G ws = (G.zip ws).map (fun p => (p.1.1, p.1.2.1, p.1.2.2, p.2)) := by
  unfold withW
  rw [List.zip_eq_zipWith, List.map_zipWith]
@[fun_prop] theorem withW_t {G : γ → List Arc} {ws : γ → List (ℕ × ℕ)}
    (hG : T G enc (encList encArc)) (hws : T ws enc encSol) :
    T (fun g => withW (G g) (ws g)) enc (encList encWArc) := by
  simp only [withW_eq]
  have hz : T (fun g => (G g).zip (ws g)) enc (encList (encPair encArc (encPair encNat encNat))) :=
    (ComputableTidilyInPolyTime.zip encArc (encPair encNat encNat)).comp (hG.prod hws)
  have hm : T (fun p : Arc × (ℕ × ℕ) => (p.1.1, p.1.2.1, p.1.2.2, p.2)) (encPair encArc (encPair encNat encNat))
      encWArc := by fun_prop
  exact (ComputableTidilyInPolyTime.map hm).comp hz
theorem yK_t {j k : γ → ℕ} (hj : T j enc encNat) (hk : T k enc encNat) : T (fun g => yK (j g) (k g)) enc encK := by
  unfold yK; fun_prop
theorem pK_t {c k : γ → ℕ} {A : γ → List ℕ} (hc : T c enc encNat) (hk : T k enc encNat)
    (hA : T A enc (encList encNat)) : T (fun g => pK (c g) (k g) (A g)) enc encK := by
  unfold pK; fun_prop
theorem πK_t {c : γ → ℕ} {U : γ → List ℕ} {As : γ → List (List ℕ)} (hc : T c enc encNat)
    (hU : T U enc (encList encNat)) (hA : T As enc (encList (encList encNat))) :
    T (fun g => πK (c g) (U g) (As g)) enc encK := by
  unfold πK; fun_prop
variable {x : γ → SIn} {dg : DagF} {sol : γ → List (ℕ × ℕ)} {c : γ → ℕ}
theorem decY_t (hdg : T dg encDI (encList encArc)) (hx : T x enc encSIn) (hs : T sol enc encSol) :
    T (fun g => (List.range (nX (x g))).map (fun j => (List.range (lenX (x g))).map
      (fun k => solV (keys (x g) dg) (sol g) (yK j k)))) enc (encList (encList (encPair encNat encNat))) := by
  refine ComputableTidilyInPolyTime.mapWithInput (range_b (nX_t hx)) ?_
  have hx1 : T (fun p : γ × ℕ => x p.1) (encPair enc encNat) encSIn := hx.comp (by fun_prop)
  refine ComputableTidilyInPolyTime.mapWithInput (range_b (lenX_t hx1)) ?_
  have hx2 : T (fun p : (γ × ℕ) × ℕ => x p.1.1) (encPair (encPair enc encNat) encNat) encSIn := hx.comp (by fun_prop)
  have hs2 : T (fun p : (γ × ℕ) × ℕ => sol p.1.1) (encPair (encPair enc encNat) encNat) encSol := hs.comp (by fun_prop)
  exact solV_t (keys_t hdg hx2) hs2 (yK_t (ComputableTidilyInPolyTime.fst _ _).snd' (ComputableTidilyInPolyTime.snd _ _))
theorem decS_t (hdg : T dg encDI (encList encArc)) (hx : T x enc encSIn) (hs : T sol enc encSol)
    (hc : T c enc encNat) :
    T (fun g => (List.range (lenX (x g))).map (fun k => (stl (x g) (c g) k).map (fun A =>
      (A, solV (keys (x g) dg) (sol g) (pK (c g) k A),
        withW (dagOf (x g) dg (c g) k A) ((arcsK (x g) dg (c g) k A).map (solV (keys (x g) dg) (sol g)))))))
      enc (encList (encList encSt)) := by
  refine ComputableTidilyInPolyTime.mapWithInput (range_b (lenX_t hx)) ?_
  have hx1 : T (fun p : γ × ℕ => x p.1) (encPair enc encNat) encSIn := hx.comp (by fun_prop)
  have hc1 : T (fun p : γ × ℕ => c p.1) (encPair enc encNat) encNat := hc.comp (by fun_prop)
  refine ComputableTidilyInPolyTime.mapWithInput (stl_t hx1 hc1 (ComputableTidilyInPolyTime.snd _ _)) ?_
  have hx2 : T (fun p : (γ × ℕ) × List ℕ => x p.1.1) (encPair (encPair enc encNat) (encList encNat)) encSIn :=
    hx.comp (by fun_prop)
  have hs2 : T (fun p : (γ × ℕ) × List ℕ => sol p.1.1) (encPair (encPair enc encNat) (encList encNat)) encSol :=
    hs.comp (by fun_prop)
  have hc2 : T (fun p : (γ × ℕ) × List ℕ => c p.1.1) (encPair (encPair enc encNat) (encList encNat)) encNat :=
    hc.comp (by fun_prop)
  have hk2 : T (fun p : (γ × ℕ) × List ℕ => p.1.2) (encPair (encPair enc encNat) (encList encNat)) encNat := by
    fun_prop
  have hA2 : T (fun p : (γ × ℕ) × List ℕ => p.2) (encPair (encPair enc encNat) (encList encNat)) (encList encNat) := by
    fun_prop
  have hK := keys_t hdg hx2
  refine ComputableTidilyInPolyTime.prod hA2 (ComputableTidilyInPolyTime.prod ?_ ?_)
  · exact solV_t hK hs2 (pK_t hc2 hk2 hA2)
  · refine withW_t (dagOf_t hdg hx2 hc2 hk2 hA2) ?_
    refine ComputableTidilyInPolyTime.mapWithInput (arcsK_t hdg hx2 hc2 hk2 hA2) ?_
    exact solV_t (hK.comp (ComputableTidilyInPolyTime.fst _ _)) (hs2.comp (ComputableTidilyInPolyTime.fst _ _))
      (ComputableTidilyInPolyTime.snd _ _)
theorem decP_t (hdg : T dg encDI (encList encArc)) (hx : T x enc encSIn) (hs : T sol enc encSol)
    (hc : T c enc encNat) :
    T (fun g => (Us (lenX (x g))).flatMap (fun U => (tupS (x g) (c g) U).map (fun As =>
      ((U, As), solV (keys (x g) dg) (sol g) (πK (c g) U As))))) enc encPiA := by
  refine ComputableTidilyInPolyTime.flatMapWithInput (Us_b (lenX_t hx)) ?_
  have hx1 : T (fun p : γ × List ℕ => x p.1) (encPair enc (encList encNat)) encSIn := hx.comp (by fun_prop)
  have hc1 : T (fun p : γ × List ℕ => c p.1) (encPair enc (encList encNat)) encNat := hc.comp (by fun_prop)
  refine ComputableTidilyInPolyTime.mapWithInput (tupS_t hx1 hc1 (ComputableTidilyInPolyTime.snd _ _)) ?_
  have hx2 : T (fun p : (γ × List ℕ) × List (List ℕ) => x p.1.1)
      (encPair (encPair enc (encList encNat)) (encList (encList encNat))) encSIn := hx.comp (by fun_prop)
  have hs2 : T (fun p : (γ × List ℕ) × List (List ℕ) => sol p.1.1)
      (encPair (encPair enc (encList encNat)) (encList (encList encNat))) encSol := hs.comp (by fun_prop)
  have hc2 : T (fun p : (γ × List ℕ) × List (List ℕ) => c p.1.1)
      (encPair (encPair enc (encList encNat)) (encList (encList encNat))) encNat := hc.comp (by fun_prop)
  have hU2 : T (fun p : (γ × List ℕ) × List (List ℕ) => p.1.2)
      (encPair (encPair enc (encList encNat)) (encList (encList encNat))) (encList encNat) :=
    (ComputableTidilyInPolyTime.fst _ _).snd'
  have hA2 : T (fun p : (γ × List ℕ) × List (List ℕ) => p.2)
      (encPair (encPair enc (encList encNat)) (encList (encList encNat))) (encList (encList encNat)) :=
    ComputableTidilyInPolyTime.snd _ _
  exact ComputableTidilyInPolyTime.prod (hU2.prod hA2) (solV_t (keys_t hdg hx2) hs2 (πK_t hc2 hU2 hA2))
theorem decodeC_t (hdg : T dg encDI (encList encArc)) (hx : T x enc encSIn) (hs : T sol enc encSol)
    (hc : T c enc encNat) : T (fun g => decodeC (x g) dg (sol g) (c g)) enc encOut := by
  unfold decodeC
  exact (decY_t hdg hx hs).prod ((getD_b [] (cps_t hx) hc).prod ((decS_t hdg hx hs hc).prod (decP_t hdg hx hs hc)))
theorem decode_t (hdg : T dg encDI (encList encArc)) (hx : T x enc encSIn) (hs : T sol enc encSol) :
    T (fun g => decode (x g) dg (sol g)) enc encOut := by
  unfold decode
  refine decodeC_t hdg hx hs ?_
  exact len_b (encA := encList (encList encNat)) (cps_t hx) |>.binary_sub' (ComputableTidilyInPolyTime.const 1)
end Dec
theorem slpF_t (dg : DagF) (hdg : ComputableInPolyTime dg encDI (encList encArc)) :
    ComputableInPolyTime (fun x => slpF x dg LPS.lpF) encSIn (encOption encOut) := by
  apply ComputableInPolyTime.of_tidy
  have hd := hdg.tidy
  have hx : T (fun x : SIn => x) encSIn encSIn := ComputableTidilyInPolyTime.id'
  have hv : T (fun x : SIn => LPS.lpF (lpData x dg)) encSIn (encOption encSol) :=
    LPS.lpF_polytime.tidy.comp (lpData_t hd hx)
  have hb : T (fun p : SIn × List (ℕ × ℕ) => some (decode p.1 dg p.2)) (encPair encSIn encSol) (encOption encOut) :=
    (ComputableTidilyInPolyTime.optionSome encOut).comp
      (decode_t hd (ComputableTidilyInPolyTime.fst _ _) (ComputableTidilyInPolyTime.snd _ _))
  have h := ComputableTidilyInPolyTime.optionElimWithInput (body := fun x sol => some (decode x dg sol)) hv
    (ComputableTidilyInPolyTime.const none) hb
  convert h using 1
  funext x
  unfold slpF
  cases LPS.lpF (lpData x dg) <;> rfl
end CoordBoundaries.Throughput.SLP
end


