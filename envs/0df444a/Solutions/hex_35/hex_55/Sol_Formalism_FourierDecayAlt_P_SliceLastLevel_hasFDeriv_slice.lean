-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.SliceLastLevel.hasFDeriv_slice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T08:14:28.253716+00:00
-- url     : https://prove2.me/submissions/ec239d56-dc55-4c34-b71d-39b552bbffaf

import Definitions.hex_04.hex_3c.Def_Formalism_HermitianCurvature_StatementJF
import Definitions.hex_84.hex_9f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Block3MulBlocks
import Definitions.hex_83.hex_f1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PhiBoundPartsOfRadicalParametrisation
import Definitions.hex_32.hex_80.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DilationUnipotentWeylMeasure
import Definitions.hex_44.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BetaSesquilinearity
import Definitions.hex_11.hex_39.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LongWeylElement
import Definitions.hex_e8.hex_08.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SettingExistence
import Definitions.hex_d0.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OppositeWeylSubgroupClosed
import Definitions.hex_25.hex_96.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermitianFormFactor
import Definitions.hex_ff.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TwoByOneBlock
import Definitions.hex_03.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CompactGroupHaarExists
import Definitions.hex_5b.hex_0e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SmoothnessOnGoodSet
import Definitions.hex_5e.hex_fa.Def_Formalism_FormalDegreeBessel_FinalBF
import Definitions.hex_47.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormDiagonalEntryDilationGeneratorLeOne
import Definitions.hex_23.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RegularisedPairingViaPhase
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_11.hex_d6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SliceLastLevel
import Theorems.hex_0a.hex_fd.Thm_Formalism_FourierDecayAlt_P_SliceLastLevel_bmap_mem
import Theorems.hex_b0.hex_fd.Thm_Formalism_FourierDecayAlt_P_SliceLastLevel_bmap_diff
import Theorems.hex_60.hex_52.Thm_Formalism_FourierDecayAlt_P_SliceLastLevel_bmap_tangent
import Theorems.hex_b8.hex_84.Thm_Formalism_FourierDecayAlt_P_SliceLastLevel_aB_apply
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_84.hex_59.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_gv_inv
import Theorems.hex_1f.hex_d5.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_gv_mul
import Theorems.hex_a7.hex_19.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_lie_conj
import Theorems.hex_c4.hex_45.Thm_Formalism_FourierDecayAlt_P_Ux10_Lt_unit
import Theorems.hex_5b.hex_42.Thm_Formalism_FourierDecayAlt_P_Ux10_expandL
import Theorems.hex_be.hex_6d.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_isUnit_of_uh
import Theorems.hex_66.hex_bf.Thm_P2M_Formalism_FourierDecayAlt_P_B4_op_eq_op__514f38137870
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_first_eq_one
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_last_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_first_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_last
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_F
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_L
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_res



set_option autoImplicit false
noncomputable section
open Matrix Filter Topology
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.SliceLastLevel
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.JF
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r d : ℕ} {O : Set (Fin d → ℝ)} {cx : (Fin d → ℝ) → Fin r → ℂ} {μx : (Fin d → ℝ) → B.Mat k 0}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
namespace Formalism.FourierDecayAlt.P.SliceLastLevel
theorem _root_.solution (hO : IsOpen O) (hcx : ContDiffOn ℝ ∞ cx O) (hμx : ContDiffOn ℝ ∞ μx O)
    (hx : ∀ x ∈ O, (∀ a, cx x a ≠ 0) ∧ μx x ∈ B.GV k 0) {H : B.Mat k r → E}
    (hH : B.CkOn ((1 : ℕ) : ℕ∞) (B.GV k r) H) {n n' : B.Mat k r} (hn : n ∈ B.GV k r) (hn' : n' ∈ B.GV k r)
    {x : Fin d → ℝ} (hxO : x ∈ O) :
    HasFDerivAt (fun y => H (n⁻¹ * bmap k r cx μx y * n'))
      (∑ i, (aB k r cx μx i x).smulRight
        (Formalism.FourierDecayAlt.P.B4.op false (n'⁻¹ * Formalism.FourierDecayAlt.P.Ux10.Lt i * n') H (n⁻¹ * bmap k r cx μx x * n'))) x := by
  have hx1 : ∀ x ∈ O, ∀ a, cx x a ≠ 0 := fun x hxO => (hx x hxO).1
  set b := bmap k r cx μx x with hbdef
  have hbG : b ∈ B.GV k r := bmap_mem hx x hxO
  have hbu : IsUnit b.det := Formalism.QuantumDeterminants.WeylGroupFacts.isUnit_of_uh hbG
  have hnu : IsUnit n'.det := Formalism.QuantumDeterminants.WeylGroupFacts.isUnit_of_uh hn'
  set c := n⁻¹ * b * n' with hc
  have hcG : c ∈ B.GV k r := Formalism.FourierDecayAlt.P.BetaSesquilinearity.gv_mul (Formalism.FourierDecayAlt.P.BetaSesquilinearity.gv_mul (Formalism.FourierDecayAlt.P.BetaSesquilinearity.gv_inv hn) hbG) hn'
  have hγG : ∀ y ∈ O, n⁻¹ * bmap k r cx μx y * n' ∈ B.GV k r := fun y hy =>
    Formalism.FourierDecayAlt.P.BetaSesquilinearity.gv_mul (Formalism.FourierDecayAlt.P.BetaSesquilinearity.gv_mul (Formalism.FourierDecayAlt.P.BetaSesquilinearity.gv_inv hn) (bmap_mem hx y hy)) hn'
  obtain ⟨U, h', hU, hcU, hcd, hff⟩ := hH c hcG
  have hdiff : DifferentiableAt ℝ h' c :=
    (hcd.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hcU)

  set Mc : B.Mat k r →L[ℝ] B.Mat k r :=
    (Formalism.FourierDecayAlt.P.B4.mulL (n⁻¹)).comp (Formalism.FourierDecayAlt.P.B4.mulR n') with hMc
  have hMc_apply : ∀ M, Mc M = n⁻¹ * M * n' := by
    intro M
    rw [Matrix.mul_assoc]
    rfl
  have hbd := (bmap_diff hO hcx hμx hx1 hxO).hasFDerivAt
  have hγd : HasFDerivAt (fun y => n⁻¹ * bmap k r cx μx y * n') (Mc.comp (fderiv ℝ (bmap k r cx μx) x)) x := by
    have := Mc.hasFDerivAt.comp x hbd
    refine this.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
    simp [hMc_apply]
  have hcomp : HasFDerivAt (fun y => h' (n⁻¹ * bmap k r cx μx y * n'))
      ((fderiv ℝ h' c).comp (Mc.comp (fderiv ℝ (bmap k r cx μx) x))) x :=
    hdiff.hasFDerivAt.comp x hγd
  have heq : (fun y => H (n⁻¹ * bmap k r cx μx y * n')) =ᶠ[𝓝 x] (fun y => h' (n⁻¹ * bmap k r cx μx y * n')) := by
    filter_upwards [hγd.continuousAt.preimage_mem_nhds (hU.mem_nhds hcU), hO.mem_nhds hxO] with y h1 h2
    exact hff _ h1 (hγG y h2)
  refine (hcomp.congr_of_eventuallyEq heq).congr_fderiv ?_
  ext1 e
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, _root_.sum_apply]
  simp only [ContinuousLinearMap.smulRight_apply]
  have hop : ∀ i, Formalism.FourierDecayAlt.P.B4.op false (n'⁻¹ * Formalism.FourierDecayAlt.P.Ux10.Lt i * n') H c =
      fderiv ℝ h' c (c * (n'⁻¹ * Formalism.FourierDecayAlt.P.Ux10.Lt i * n')) := fun i =>
    Formalism.FourierDecayAlt.P.B4.op_eq_op' 0 false hU (by simpa using hcd) hff
      (Formalism.FourierDecayAlt.P.BetaSesquilinearity.lie_conj (Formalism.FourierDecayAlt.P.Ux10.Lt_unit i).1 hn') c hcU hcG
  simp_rw [hop, ← map_smul, ← map_sum]
  congr 1
  set T := fderiv ℝ (bmap k r cx μx) x e with hT
  set Xv := b⁻¹ * T with hXv
  have hXl : B.inLie k r Xv := bmap_tangent hO hcx hμx hx hxO e
  have hA : ∀ i, aB k r cx μx i x e = Formalism.FourierDecayAlt.P.Ux10.kc i Xv := fun i => aB_apply i x e
  have hbX : b * Xv = T := by rw [hXv, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hbu, Matrix.one_mul]
  have hnn : n' * n'⁻¹ = 1 := Matrix.mul_nonsing_inv _ hnu
  rw [hMc_apply]
  calc n⁻¹ * T * n' = n⁻¹ * (b * Xv) * n' := by rw [hbX]
    _ = n⁻¹ * (b * (∑ i, Formalism.FourierDecayAlt.P.Ux10.kc i Xv • Formalism.FourierDecayAlt.P.Ux10.Lt i)) * n' := by
        rw [← Formalism.FourierDecayAlt.P.Ux10.expandL hXl]
    _ = ∑ i, aB k r cx μx i x e • (c * (n'⁻¹ * Formalism.FourierDecayAlt.P.Ux10.Lt i * n')) := by
        simp only [hA, hc, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        congr 1
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc n' n'⁻¹, hnn, Matrix.one_mul]
end Formalism.FourierDecayAlt.P.SliceLastLevel
