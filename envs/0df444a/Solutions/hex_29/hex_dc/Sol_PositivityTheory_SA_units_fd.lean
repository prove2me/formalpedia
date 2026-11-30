-- Prove2me | solution 1 for PositivityTheory.SA.units_fd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:09:31.619145+00:00
-- url     : https://prove2.me/submissions/373be84b-25ba-4a16-956c-54f8a3575c32

import Definitions.hex_9b.hex_24.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_CayleyTransformUnitarySkewInvolutive
import Definitions.hex_f1.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUnitaryClassRepTrivialAtCm
import Definitions.hex_76.hex_7c.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_UnitaryDensity_Cayley
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_b7.hex_80.Thm_Formalism_MainNotions_GL3Theta_TwistedThetaTheorem_mono
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_a7.hex_c5.Thm_Formalism_MainNotions_WeightAlgebra_DomAt_mono
import Theorems.hex_f9.hex_da.Thm_Formalism_MainNotions_WeightFamilies_PointsLemma_mono
import Theorems.hex_31.hex_bc.Thm_Formalism_MainNotions_WeightFamilies_QBoundFamilyGivenPolynomials_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.SA
open Matrix Filter Topology
namespace PositivityTheory.SA
theorem _root_.solution (k R : Type) [Field k] [TopologicalSpace k] [IsTopologicalDivisionRing k] [T1Space k] [CommRing R]
    [Algebra k R] [Module.Finite k R] [TopologicalSpace R] [IsModuleTopology k R] (x : R) (hx : IsUnit x) :
    (∀ᶠ y in 𝓝 x, IsUnit y) ∧ ContinuousAt Ring.inverse x := by
  let b := Module.finBasis k R
  have := IsModuleTopology.toContinuousAdd k R
  have cL : Continuous (Algebra.leftMulMatrix b) :=
    IsModuleTopology.continuous_of_linearMap (Algebra.leftMulMatrix b).toLinearMap
  let f : R → R := fun y => b.equivFun.symm ((Algebra.leftMulMatrix b y)⁻¹ *ᵥ b.repr 1)
  have hf : ∀ y, (Algebra.leftMulMatrix b y).det ≠ 0 → y * f y = 1 := fun y hy => by
    apply b.equivFun.injective
    have := Algebra.leftMulMatrix_mulVec_repr b y (f y)
    rw [show ⇑(b.repr (f y)) = (Algebra.leftMulMatrix b y)⁻¹ *ᵥ b.repr 1 from b.equivFun.apply_symm_apply _, mulVec_mulVec,
      mul_nonsing_inv _ hy.isUnit, one_mulVec] at this
    exact this.symm
  have h0 : (Algebra.leftMulMatrix b x).det ≠ 0 := ((isUnit_iff_isUnit_det _).1 (hx.map _)).ne_zero
  have ev : ∀ᶠ y in 𝓝 x, (Algebra.leftMulMatrix b y).det ≠ 0 := cL.matrix_det.continuousAt.eventually_ne h0
  refine ⟨ev.mono fun y hy => IsUnit.of_mul_eq_one _ (hf y hy), ContinuousAt.congr (f := f) ?_ (ev.mono fun y hy => ?_)⟩
  · have c1 : Continuous b.equivFun.symm := IsModuleTopology.continuous_of_linearMap b.equivFun.symm.toLinearMap
    have c2 : ContinuousAt (fun y => (Algebra.leftMulMatrix b y)⁻¹) x :=
      ContinuousAt.comp (f := Algebra.leftMulMatrix b)
        (continuousAt_matrix_inv _ (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ h0)) cL.continuousAt
    exact c1.continuousAt.comp ((continuous_id.matrix_mulVec continuous_const).continuousAt.comp c2)
  · exact (Ring.eq_mul_inverse_iff_mul_eq _ _ _ (IsUnit.of_mul_eq_one _ (hf y hy))).2
      ((mul_comm _ _).trans (hf y hy)) |>.trans (one_mul _)
end PositivityTheory.SA
