-- Prove2me | Definitions.hex_f3.hex_e3.Def_HRC_CACHE3
-- name    : HRC_CACHE3
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T17:08:29.023174+00:00
-- url     : https://prove2.me/theorems/f3e38d87-cd9d-4547-a98e-178b2a41e233
-- title:
--   Hypergraph recovery library, part CACHE3 (CACHE)
-- statement:
--   Part `HRC_CACHE3` of the Lean library behind the formalization of the main theorem (Theorem 1.1) of *Hypergraph Recovery from Anonymous Projection Streams* (Zhang, Chen, Shen; STOC 2027). The library implements the paper's linear sketches and decoders as explicit, computable algorithms on lists, bits and naturals, and proves their correctness, resource bounds and success probabilities. This file contains only definitions and fully proved lemmas (no axioms, no `sorry`).
--
--   Modules contained in this part, in dependency order (each in its own `section`):
--
--   - `Solutions.CACHE.RegDefs`: CACHE / RegDefs — register coefficient functions (register convention of CORE.Regs)
--
--   - `Solutions.CACHE.Inst`: CACHE / Inst — the power-sum decoders `psd` (PADE `padeLam` + SYN trace-splitting roots) and `cf` (PADE Forney `padeCoef` with the locator built from the known roots), with `RootSpec`/`CoefSpec`. Space: lists of length `O(w)` only (no `w × w` systems).
--
--   It builds on the parts `HRC_CACHE1`, `HRC_ORC1`, `HRC_SYN1`.
-- source:
--   Zhang–Chen–Shen, Hypergraph Recovery from Anonymous Projection Streams, STOC 2027 #167, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/167.pdf;

import Mathlib
import Definitions.hex_78.hex_18.Def_HRC_CACHE1
import Definitions.hex_74.hex_4d.Def_HRC_ORC1
import Definitions.hex_ea.hex_b8.Def_HRC_SYN1

section
namespace HypRecov.CACHE
open HypRecov HypRecov.ALG HypRecov.MEAS HypRecov.GF
variable {F : Type} [Field F] [DecidableEq F]
def pairsOfL : List ℕ → List (ℕ × ℕ)
  | [] => []
  | a :: t => t.map (fun b => (a, b)) ++ pairsOfL t
def gSc (p r q : ℕ) (c : ℕ × ℕ → ZMod p) (A : List ℕ) : ℕ :=
  (((pairsOfL A).map c).sum * ((((r - 2).choose (q - 2) : ℕ) : ZMod p))⁻¹).val
def fPL (n : ℕ) (elt : ℕ → F) (t : List F) (c m : ℕ) (cp : ℕ × ℕ → Fin m → F)
    (C : List (Fin n)) : F :=
  ((pairsOfL (C.map Fin.val)).map (fun f =>
    ∑ j : Fin m, cp f j * momN c (tripL n elt t f (C.map Fin.val)) j)).sum
def FnP (n : ℕ) (elt : ℕ → F) (tf : Fin n → F) (c m : ℕ) (cp : ℕ × ℕ → Fin m → F)
    (X : Finset (Fin n)) : F :=
  ∑ u : Fin n, ∑ v : Fin n, if u < v ∧ u ∈ X ∧ v ∈ X then
    ∑ j : Fin m, cp (u.val, v.val) j * momN c (tripF n elt tf (u.val, v.val) X) j else 0
def MomDeg (c m q : ℕ) : Prop :=
  ∀ j < m, (j < 2 * c → popcount j + 2 ≤ q) ∧ (2 * c ≤ j → j < 3 * c → popcount (j - 2 * c) + 3 ≤ q) ∧
    (3 * c ≤ j → popcount (j - 3 * c) + 3 ≤ q)
set_option linter.unusedSectionVars false in
theorem degLE_momN_trip [CharP F 2] (n : ℕ) (elt : ℕ → F) (tf : Fin n → F) (c : ℕ)
    (f : ℕ × ℕ) (j d : ℕ)
    (h1 : j < 2 * c → popcount j ≤ d)
    (h2 : 2 * c ≤ j → j < 3 * c → popcount (j - 2 * c) + 1 ≤ d)
    (h3 : 3 * c ≤ j → popcount (j - 3 * c) + 1 ≤ d) :
    DegLE (fun X : Finset (Fin n) => momN c (tripF n elt tf f X) j) d := by
  unfold momN tripF tagF betaF
  by_cases hj1 : j < 2 * c
  · simp only [hj1, if_true]
    exact (degLE_alpha_pow j tf).mono (h1 hj1)
  · simp only [hj1, if_false]
    by_cases hj2 : j < 3 * c
    · simp only [hj2, if_true]
      have := (degLE_additive (fun w : Fin n => (elt (ptIdx n f.1 f.2 0) - elt w.val)⁻¹)).mul
        (degLE_alpha_pow (j - 2 * c) tf)
      exact this.mono (by have := h2 (by omega) hj2; omega)
    · simp only [hj2, if_false]
      have := (degLE_additive (fun w : Fin n => (elt (ptIdx n f.1 f.2 1) - elt w.val)⁻¹)).mul
        (degLE_alpha_pow (j - 3 * c) tf)
      exact this.mono (by have := h3 (by omega); omega)
theorem degLE_FnP [CharP F 2] (n : ℕ) (elt : ℕ → F) (tf : Fin n → F) (c m q : ℕ)
    (cp : ℕ × ℕ → Fin m → F) (hq : MomDeg c m q) : DegLE (FnP n elt tf c m cp) q := by
  have hfun : FnP n elt tf c m cp = fun X => ∑ u : Fin n, ∑ v : Fin n, ∑ j : Fin m,
      (if u < v then cp (u.val, v.val) j else 0) *
        (((if u ∈ X then (1 : F) else 0) * (if v ∈ X then (1 : F) else 0)) *
          momN c (tripF n elt tf (u.val, v.val) X) j) := by
    funext X
    unfold FnP
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    by_cases huv : u < v <;> by_cases hu : u ∈ X <;> by_cases hv : v ∈ X <;> simp [huv, hu, hv]
  rw [hfun]
  refine DegLE.sum _ fun u _ => DegLE.sum _ fun v _ => DegLE.sum _ fun j _ => ?_
  refine DegLE.smul _ ?_
  have hj := hq j.val j.isLt
  have hm := degLE_momN_trip n elt tf c (u.val, v.val) j.val (q - 2)
    (fun h => by have := hj.1 h; omega) (fun h h' => by have := hj.2.1 h h'; omega)
    (fun h => by have := hj.2.2 h; omega)
  have h2 := ((degLE_indicator (R := F) u).mul (degLE_indicator (R := F) v)).mul hm
  refine h2.mono ?_
  by_cases h : j.val < 2 * c
  · have := hj.1 h; omega
  · by_cases h' : j.val < 3 * c
    · have := hj.2.1 (by omega) h'; omega
    · have := hj.2.2 (by omega); omega
end HypRecov.CACHE

end
section
namespace HypRecov.CACHE
open HypRecov HypRecov.LA HypRecov.PADE HypRecov.SYN Polynomial
section Gen
variable {F : Type} [Field F] [DecidableEq F]
def lamOf (xs : List F) : List F := xs.foldr (fun x acc => pMul [1, -x] acc) [1]
def psdTr (D : ℕ) (bs : List F) (w : ℕ) (s : List F) : Option (List F) :=
  (padeLam w s).bind (fun lam => (rootsTr D bs (pMonic lam)).map (List.map (·⁻¹)))
def cfFor (w : ℕ) (s : List F) (xs : List F) : List F := xs.map (padeCoef w s (lamOf xs))
theorem toPoly_lamOf (xs : List F) : toPoly (lamOf xs) = (xs.map (fun x => 1 - C x * X)).prod := by
  induction xs with
  | nil => simp [lamOf]
  | cons x xs ih =>
    simp only [lamOf, List.foldr_cons] at ih ⊢
    rw [toPoly_pMul, ih]
    have : toPoly [1, -x] = 1 - C x * X := by simp; ring
    rw [this, List.map_cons, List.prod_cons]
theorem prod_fin_get {α M : Type*} [CommMonoid M] (l : List α) (g : α → M) :
    ∏ j : Fin l.length, g (l.get j) = (l.map g).prod := by
  rw [← List.prod_ofFn]
  congr 1
  apply List.ext_get <;> simp
theorem getD_take_lt (l : List F) {K i : ℕ} (h : i < K) : (l.take K).getD i 0 = l.getD i 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_take, if_pos h, ← List.getD_eq_getElem?_getD]
theorem getD_take_ge (l : List F) {K i : ℕ} (h : ¬ i < K) : (l.take K).getD i 0 = 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_take, if_neg h]; rfl
theorem padeCoef_congr (K : ℕ) (s s' lam : List F) (h : ∀ j < K, s.getD j 0 = s'.getD j 0) (y : F) :
    padeCoef K s lam y = padeCoef K s' lam y := by
  unfold padeCoef
  have : toPoly (padeOmega K s lam) = toPoly (padeOmega K s' lam) := by
    apply toPoly_ext
    intro i
    unfold padeOmega
    by_cases hi : i < K
    · rw [getD_take_lt _ hi, getD_take_lt _ hi, ← coeff_toPoly, ← coeff_toPoly, toPoly_pMul,
        toPoly_pMul, coeff_mul, coeff_mul]
      apply Finset.sum_congr rfl
      intro q hq
      have := Finset.HasAntidiagonal.mem_antidiagonal.1 hq
      rw [coeff_toPoly, coeff_toPoly, coeff_toPoly, h q.2 (by omega)]
    · rw [getD_take_ge _ hi, getD_take_ge _ hi]
  simp only [pEval_eq, this]
omit [DecidableEq F] in
theorem zip_sum_range (g : F → F → F) : ∀ (xs cs : List F), xs.length = cs.length →
    ((xs.zip cs).map (fun q => g q.1 q.2)).sum =
      ∑ i ∈ Finset.range xs.length, g (xs.getD i 0) (cs.getD i 0)
  | [], _, _ => by simp
  | _ :: _, [], h => by simp at h
  | x :: xs, c :: cs, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    rw [List.zip_cons_cons, List.map_cons, List.sum_cons, zip_sum_range g xs cs h, List.length_cons,
      Finset.sum_range_succ']
    simp [add_comm]
omit [Field F] [DecidableEq F] in
theorem injective_get_of_nodup {xs : List F} (h : xs.Nodup) :
    Function.Injective (fun i : Fin xs.length => xs[i]) := by
  intro i j hij
  exact (List.Nodup.get_inj_iff h).1 (by simpa using hij)
theorem rootSpec_psdTr [CharP F 2] (D : ℕ) (bs : List F)
    (h01 : ∀ y : F, trF D y = 0 ∨ trF D y = 1)
    (hsep : ∀ x : F, x ≠ 0 → ∃ b ∈ bs, trF D (b * x) ≠ 0) : RootSpec (psdTr D bs) := by
  intro xs hnd hx0 s hs
  set x : Fin xs.length → F := fun i => xs[i] with hxdef
  have hx : Function.Injective x := injective_get_of_nodup hnd
  have hx0' : ∀ i, x i ≠ 0 := fun i => hx0 _ (List.getElem_mem _)
  obtain ⟨lam, hlam, hlamP, -, -⟩ := padeLam_spec xs.length s x (fun _ => (1 : F)) hx hx0'
    (fun _ => one_ne_zero) le_rfl (by
      intro j hj
      rw [hs j hj, ← sum_fin_get]
      simp [hxdef])
  have hM := toPoly_pMonic_lam x hx0' lam hlamP
  have hzs : (List.ofFn fun i => (x i)⁻¹).Nodup := by
    rw [List.nodup_ofFn]
    intro i j hij
    exact hx (inv_injective hij)
  obtain ⟨ws, hws, hperm⟩ := rootsTr_spec D bs h01 hsep (pMonic lam) _ hzs hM
  refine ⟨ws.map (·⁻¹), ?_, ?_⟩
  · simp [psdTr, hlam, hws]
  · have h1 := hperm.map (·⁻¹)
    have h2 : (List.ofFn fun i => (x i)⁻¹).map (·⁻¹) = xs := by
      rw [List.map_ofFn]
      simp only [Function.comp_def, inv_inv, hxdef]
      exact List.ofFn_getElem
    rwa [h2] at h1
theorem coefSpec_cfFor : CoefSpec (cfFor (F := F)) := by
  intro xs cs hlen hnd hx0 s hs
  set x : Fin xs.length → F := fun i => xs[i] with hxdef
  set c : Fin xs.length → F := fun i => cs[i.1]'(hlen ▸ i.2) with hcdef
  have hx : Function.Injective x := injective_get_of_nodup hnd
  have hx0' : ∀ i, x i ≠ 0 := fun i => hx0 _ (List.getElem_mem _)
  set s' : List F := List.ofFn (fun j : Fin (2 * xs.length) => ∑ i, c i * x i ^ (j : ℕ)) with hs'def
  have hs' : ∀ j < 2 * xs.length, s'.getD j 0 = ∑ i, c i * x i ^ j := by
    intro j hj
    rw [hs'def, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
    simp [hj]
  have hlam : toPoly (lamOf xs) = ∏ i, (1 - C (x i) * X) := by
    rw [toPoly_lamOf, ← prod_fin_get]
    simp [hxdef]
  have hcongr : ∀ y, padeCoef xs.length s (lamOf xs) y = padeCoef xs.length s' (lamOf xs) y := by
    apply padeCoef_congr
    intro j hj
    rw [hs j hj, hs' j (by omega), zip_sum_range (fun a b => b * a ^ j) xs cs hlen,
      ← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro i _
    have hi2 : i.1 < cs.length := hlen ▸ i.2
    simp [hcdef, hxdef, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hi2]
  apply List.ext_get
  · simp [cfFor, hlen]
  · intro i h1 h2
    simp only [cfFor, List.get_eq_getElem, List.getElem_map]
    rw [hcongr]
    have hi : i < xs.length := by simpa [cfFor] using h1
    exact padeCoef_spec xs.length s' x c hx hx0' le_rfl hs' (lamOf xs) hlam ⟨i, hi⟩
end Gen
def gBs (l : ℕ) : List (G l) := (List.range (GF.d l)).map (gRoot l ^ ·)
def psdG (l : ℕ) : ℕ → List (G l) → Option (List (G l)) := psdTr (GF.d l) (gBs l)
theorem rootSpec_psdG (l : ℕ) : RootSpec (psdG l) := by
  apply rootSpec_psdTr
  · exact trF_G_01 l
  · intro x hx
    obtain ⟨t, ht, h⟩ := trF_G_sep l x hx
    exact ⟨gRoot l ^ t, List.mem_map.2 ⟨t, List.mem_range.2 ht, rfl⟩, h⟩
theorem coefSpec_cfG (l : ℕ) : CoefSpec (cfFor (F := G l)) := coefSpec_cfFor
end HypRecov.CACHE

end


