-- Prove2me | solution 1 for PositivityTheory.TfC.CuspProjectionOrthogonality.inner_clsL_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-19T02:02:04.049471+00:00
-- url     : https://prove2.me/submissions/68332448-1047-4836-8aff-4a7eacf4a866

import Definitions.hex_27.hex_ad.Def_GroundTheory_AutomorphicForms_L2LocalComponents
import Definitions.hex_36.hex_75.Def_GroundTheory_AutomorphicForms_MultiplicityOne_FiniteLevelGroups
import Definitions.hex_0d.hex_81.Def_GroundTheory_AutomorphicForms_StrongApproximationSLDense
import Definitions.hex_1b.hex_88.Def_GroundTheory_AutomorphicForms_SmoothRep
import Definitions.hex_79.hex_01.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_Smooth
import Definitions.hex_12.hex_51.Def_Development_WeilBound_CuspidalAdmissibility_OccLocSpan
import Definitions.hex_d8.hex_d5.Def_Development_WeilBound_CuspidalAdmissibility_CuspProjectionOrthogonality
import Theorems.hex_e8.hex_86.Thm_PositivityTheory_TfC_CuspProjectionOrthogonality_famL_self
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_38.hex_13.Thm_GroundTheory_Global_RayClassGroup_finite
import Theorems.hex_29.hex_fb.Thm_PositivityTheory_TfC_OccursIff_Span_span_core


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField IsDedekindDomain
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.CuspidalSpectrum
open PositivityTheory PositivityTheory.TfC PositivityTheory.TfC.CuspProjectionOrthogonality
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
namespace PositivityTheory.TfC.CuspProjectionOrthogonality
theorem _root_.solution (μ : Measure (normOneGL K n)) [μ.IsHaarMeasure]
    (P : CuspidalAutomorphicRepresentation K n) (D : AdelicDecomposition P.toModule)
    (w : HeightOneSpectrum (𝓞 K)) (u : Lp ℂ 2 (quotientMeasure (rationalGLOne K n) μ))
    (h : ∀ a x hx y, inner ℂ (famF μ P D w a x hx y) u = 0) (c : P.carrier) :
    inner ℂ (clsL μ P c) u = 0 := by
  refine PositivityTheory.TfC.OccursIff.Span.span_core D.finite.ξ D.toDecomposition.equiv.toLinearEquiv
    D.finite.equiv.toLinearEquiv (clsL μ P) u (fun a x hx => ?_) c
  have e : famL D w x hx (x w) =
      ⟨PiTensorProduct.tprod ℂ x, RestrictedTensor.tprod_mem_restrictedTensor hx⟩ :=
    Subtype.ext (famL_self D w x hx)
  have e2 := congrArg (fun t => clsL μ P (D.toDecomposition.equiv.toLinearEquiv.symm
    (a ⊗ₜ D.finite.equiv.toLinearEquiv.symm t))) e
  exact e2 ▸ h a x hx (x w)
end PositivityTheory.TfC.CuspProjectionOrthogonality
