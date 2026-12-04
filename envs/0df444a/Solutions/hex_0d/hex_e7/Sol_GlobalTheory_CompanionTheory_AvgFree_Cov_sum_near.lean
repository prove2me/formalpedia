-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.AvgFree.Cov.sum_near
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T16:09:30.209222+00:00
-- url     : https://prove2.me/submissions/f2cd56af-fc51-43c6-a7e5-cc6a410e2471

import Mathlib
import Definitions.hex_58.hex_29.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EMatMulNegCol
import Definitions.hex_82.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FibreMassEq
import Definitions.hex_94.hex_7e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SchwartzBilinear_Imports
import Definitions.hex_db.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalLatticeCharacterIntegral
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal ENNReal TensorProduct
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.WhitFree GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.AvgFree MeasureTheory
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AvgFree GlobalTheory.CompanionTheory.AvgFree.Cov
namespace GlobalTheory.CompanionTheory.AvgFree.Cov
theorem _root_.solution {K : Type} [CommRing K] (O : Subring K) (L : Submodule O K) (s : K) {n M : ℕ}
    (X : Fin n → Fin M → K) (hX : ∀ i k, X i k ∈ L) (l : Fin n) (a a0 : Fin n → K) (hl : a l = a0 l)
    (h : ∀ i, i ≠ l → ∃ o ∈ O, a i - a0 i = s * o) (k : Fin M)
    (h0 : ∑ i, X i k * a0 i ∈ (fun x => s * x) '' (L : Set K)) :
    ∑ i, X i k * a i ∈ (fun x => s * x) '' (L : Set K) := by
  let T : AddSubgroup K := L.toAddSubgroup.map (AddMonoidHom.mulLeft s)
  have hT : ∀ x, x ∈ T ↔ x ∈ (fun x => s * x) '' (L : Set K) := by
    intro x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y, hy, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y, hy, rfl⟩
  rw [← hT] at h0 ⊢
  have e : ∑ i, X i k * a i = ∑ i, X i k * a0 i + ∑ i, X i k * (a i - a0 i) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e]
  refine T.add_mem h0 (T.sum_mem fun i _ => ?_)
  by_cases hi : i = l
  · subst hi
    rw [hl, sub_self, mul_zero]
    exact T.zero_mem
  · obtain ⟨o, ho, hoe⟩ := h i hi
    rw [hT, hoe]
    refine ⟨(⟨o, ho⟩ : O) • X i k, L.smul_mem _ (hX i k), ?_⟩
    show s * (o * X i k) = X i k * (s * o)
    ring
end GlobalTheory.CompanionTheory.AvgFree.Cov
