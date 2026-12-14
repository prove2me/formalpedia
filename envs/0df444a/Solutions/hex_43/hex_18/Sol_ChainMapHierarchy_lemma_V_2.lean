-- Prove2me | solution 1 for ChainMapHierarchy.lemma_V_2
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T07:05:24.789335+00:00
-- url     : https://prove2.me/submissions/dc260909-7336-429f-8ff4-84713f56225e

import Mathlib
import Definitions.hex_0c.hex_4f.Def_ChainMapHierarchy_CupProduct

set_option autoImplicit false

noncomputable section

open Matrix
open scoped Classical

open ChainMapHierarchy
open ChainMapHierarchy.BasedComplex

namespace P2M_43184baa

theorem pair_cobd (C : F2Complex) (a b : C.ι → ZMod 2) :
    C.pair (C.cobdMap a) b = C.pair a (C.bdMap b) := by
  unfold BasedComplex.pair BasedComplex.cobdMap BasedComplex.bdMap
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

theorem pair_add_left (C : F2Complex) (a a' b : C.ι → ZMod 2) :
    C.pair (a + a') b = C.pair a b + C.pair a' b := by
  unfold BasedComplex.pair
  simp [add_mul, Finset.sum_add_distrib]

theorem pair_add_right (C : F2Complex) (a b b' : C.ι → ZMod 2) :
    C.pair a (b + b') = C.pair a b + C.pair a b' := by
  unfold BasedComplex.pair
  simp [mul_add, Finset.sum_add_distrib]

theorem pair_zero_left (C : F2Complex) (b : C.ι → ZMod 2) : C.pair 0 b = 0 := by
  simp [BasedComplex.pair]

theorem pair_zero_right (C : F2Complex) (a : C.ι → ZMod 2) : C.pair a 0 = 0 := by
  simp [BasedComplex.pair]

theorem cobd_cobd (C : F2Complex) (hC : C.IsChainComplex) (v : C.ι → ZMod 2) :
    C.cobdMap (C.cobdMap v) = 0 := by
  unfold BasedComplex.cobdMap
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]
  rw [← Matrix.transpose_mul, hC.2, Matrix.transpose_zero, Matrix.zero_mulVec]

theorem nestCup_cocycle (C : F2Complex) (P : CupProduct C) :
    ∀ (n : ℕ) (a : Fin (n + 1) → C.ι → ZMod 2),
      (∀ j, C.cobdMap (a j) = 0) → C.cobdMap (nestCup P.toCochainProduct n a) = 0
  | 0, a, h => by simpa [nestCup] using h 0
  | n + 1, a, h => by
      simp only [nestCup]
      rw [P.leibniz, h 0, nestCup_cocycle C P n (Fin.tail a) (fun j => h j.succ)]
      simp

theorem nestCup_diff (C : F2Complex) (P : CupProduct C) :
    ∀ (n : ℕ) (a a' : Fin (n + 1) → C.ι → ZMod 2),
      (∀ j, C.cobdMap (a j) = 0) → (∀ j, C.cobdMap (a' j) = 0) →
      (∀ j, a' j - a j ∈ LinearMap.range C.cobdMap) →
      nestCup P.toCochainProduct n a' - nestCup P.toCochainProduct n a ∈
        LinearMap.range C.cobdMap
  | 0, a, a', _, _, hd => by simpa [nestCup] using hd 0
  | n + 1, a, a', h, h', hd => by
      simp only [nestCup]
      obtain ⟨f, hf⟩ := hd 0
      obtain ⟨g, hg⟩ := nestCup_diff C P n (Fin.tail a) (Fin.tail a')
        (fun j => h j.succ) (fun j => h' j.succ) (fun j => hd j.succ)
      have hX' := nestCup_cocycle C P n (Fin.tail a') (fun j => h' j.succ)
      refine ⟨P.mul f (nestCup P.toCochainProduct n (Fin.tail a')) +
        P.mul (a 0) g, ?_⟩
      rw [map_add, P.leibniz, P.leibniz, hf, hg, h 0, hX']
      simp only [map_sub, map_zero, LinearMap.sub_apply, LinearMap.zero_apply]
      abel

end P2M_43184baa

open P2M_43184baa in
theorem solution (C : F2Complex) (hC : C.IsChainComplex) (P : CupProduct C) (n : ℕ)
    (p : Fin (n + 1) → ℤ) (hp : ∑ j, p j = (n : ℤ) + 1)
    (γ γ' : Fin (n + 1) → C.ι → ZMod 2) (hγ : ∀ j, γ j ∈ C.cocycles (p j))
    (hγ' : ∀ j, γ' j - γ j ∈ C.coboundaries (p j))
    (M M' : C.ι → ZMod 2) (hM : M ∈ C.cycles ((n : ℤ) + 1))
    (hM' : M' - M ∈ C.boundaries ((n : ℤ) + 1)) :
    invariant P.toCochainProduct n γ' M' = invariant P.toCochainProduct n γ M := by
  have hc : ∀ j, C.cobdMap (γ j) = 0 := fun j => (hγ j).2
  have hd : ∀ j, γ' j - γ j ∈ LinearMap.range C.cobdMap := fun j => (hγ' j).2
  have hc' : ∀ j, C.cobdMap (γ' j) = 0 := by
    intro j
    obtain ⟨f, hf⟩ := hd j
    have hj : γ' j = γ j + C.cobdMap f := by rw [hf]; abel
    rw [hj, map_add, hc j, cobd_cobd C hC, add_zero]
  obtain ⟨g, hg⟩ := nestCup_diff C P n γ γ' hc hc' hd
  obtain ⟨c, hcM⟩ := hM'.2
  have hM2 : C.bdMap M = 0 := hM.2
  unfold invariant
  have hM'eq : M' = M + C.bdMap c := by rw [hcM]; abel
  have hX'eq : nestCup P.toCochainProduct n γ' =
      nestCup P.toCochainProduct n γ + C.cobdMap g := by rw [hg]; abel
  rw [hM'eq, pair_add_right, ← pair_cobd, nestCup_cocycle C P n γ' hc', pair_zero_left,
    add_zero, hX'eq, pair_add_left, pair_cobd C g, hM2, pair_zero_right, add_zero]
