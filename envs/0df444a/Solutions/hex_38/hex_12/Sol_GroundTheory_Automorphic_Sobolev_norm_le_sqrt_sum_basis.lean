-- Prove2me | solution 1 for GroundTheory.Automorphic.Sobolev.norm_le_sqrt_sum_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T13:42:04.013713+00:00
-- url     : https://prove2.me/submissions/88cd4caf-c8ec-4c80-992b-53ccc0ee6687

import Mathlib
import Definitions.hex_5f.hex_f4.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoBasic
import Definitions.hex_ed.hex_d0.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoCalc
import Theorems.hex_34.hex_1f.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_convolutionCLM
import Theorems.hex_ae.hex_a7.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_lineDerivCLM
import Theorems.hex_ea.hex_2b.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_sub
import Theorems.hex_a4.hex_1b.Thm_GroundTheory_Automorphic_Sobolev_dualEquiv_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.Sobolev.SobolevSpace.toDistribution_convolutionCLM
attribute [local simp] GroundTheory.Automorphic.Sobolev.SobolevSpace.toDistribution_lineDerivCLM
attribute [local simp] GroundTheory.Automorphic.Sobolev.SobolevSpace.toDistribution_sub
attribute [local simp] GroundTheory.Automorphic.Sobolev.dualEquiv_apply



set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.Sobolev
open scoped ContDiff
noncomputable section
variable {n : ℕ}
local notation "𝔼" => EuclideanSpace ℝ (Fin n)
namespace GroundTheory.Automorphic.Sobolev
theorem _root_.solution {k : ℕ}
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ 𝔼) ℂ) :
    ‖T‖ ≤ Real.sqrt (∑ J : Fin k → Fin n, ‖T (fun l ↦ ev (J l))‖ ^ 2) := by
  classical
  refine T.opNorm_le_bound (Real.sqrt_nonneg _) fun m ↦ ?_
  have hm : ∀ l, m l = ∑ i, (m l i) • ev i := fun l ↦ by
    simpa [ev] using ((EuclideanSpace.basisFun (Fin n) ℝ).sum_repr (m l)).symm
  have hT : T m = ∑ J : Fin k → Fin n, (∏ l, m l (J l)) • T (fun l ↦ ev (J l)) := by
    conv_lhs => rw [show m = fun l ↦ ∑ i, (m l i) • ev i from funext hm]
    rw [T.map_sum]
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    rw [T.map_smul_univ]
  have hprod : ∑ J : Fin k → Fin n, (∏ l, m l (J l)) ^ 2 = ∏ l, ‖m l‖ ^ 2 := by
    have : ∀ l, ‖m l‖ ^ 2 = ∑ i, m l i ^ 2 := fun l ↦ by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      simp
    simp_rw [this, Finset.prod_univ_sum, ← Finset.prod_pow]
    simp
  calc ‖T m‖ ≤ ∑ J : Fin k → Fin n, ‖(∏ l, m l (J l)) • T (fun l ↦ ev (J l))‖ := by
        rw [hT]; exact norm_sum_le _ _
    _ = ∑ J : Fin k → Fin n, |∏ l, m l (J l)| * ‖T (fun l ↦ ev (J l))‖ :=
        Finset.sum_congr rfl fun J _ ↦ by rw [norm_smul, Real.norm_eq_abs]
    _ ≤ Real.sqrt (∑ J : Fin k → Fin n, |∏ l, m l (J l)| ^ 2) *
          Real.sqrt (∑ J : Fin k → Fin n, ‖T (fun l ↦ ev (J l))‖ ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ = Real.sqrt (∑ J : Fin k → Fin n, ‖T (fun l ↦ ev (J l))‖ ^ 2) * ∏ l, ‖m l‖ := by
        have e : ∑ J : Fin k → Fin n, |∏ l, m l (J l)| ^ 2 = (∏ l, ‖m l‖) ^ 2 := by
          simp_rw [sq_abs]
          rw [hprod, Finset.prod_pow]
        rw [e, Real.sqrt_sq (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _), mul_comm]
end GroundTheory.Automorphic.Sobolev
