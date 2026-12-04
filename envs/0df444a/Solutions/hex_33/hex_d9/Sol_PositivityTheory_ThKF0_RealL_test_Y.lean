-- Prove2me | solution 1 for PositivityTheory.ThKF0.RealL.test_Y
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T13:17:32.901873+00:00
-- url     : https://prove2.me/submissions/7c3b0d89-9277-4ca1-a309-e943223b1721

import Definitions.hex_79.hex_7c.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_LagrangianUniqueness_RealTest
import Definitions.hex_07.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_DenseHasCompactSupport
import Definitions.hex_36.hex_8e.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_LagrangianUniqueness_HasDerivAtEc
import Theorems.hex_b7.hex_43.Thm_PositivityTheory_ThKF0_RealL_test_pi
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex MeasureTheory
open scoped Real ContDiff RealInnerProductSpace FourierTransform
noncomputable section
open PositivityTheory PositivityTheory.ThKF0 PositivityTheory.ThKF0.RealL
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
namespace PositivityTheory.ThKF0.RealL
theorem _root_.solution : Test {w : E × E | w.1 = 0} := by
  let B := stdOrthonormalBasis ℝ E
  let e : E ≃L[ℝ] (Fin (Module.finrank ℝ E) → ℝ) := B.toBasis.equivFun.toContinuousLinearEquiv
  have he : ∀ x i, e x i = ⟪x, B i⟫ := fun x i => by
    rw [real_inner_comm, ← B.repr_apply_apply]; rfl
  obtain ⟨f₀, h⟩ := test_pi (Module.finrank ℝ E)
  let U := SchwartzMap.compCLMOfContinuousLinearEquiv (F := ℂ) ℂ e
  refine ⟨U f₀, fun T hT h0 => ?_⟩
  have := h (T.comp U) (fun i c f g hr => hT (0, c • B i) rfl _ _ fun z => by
    show g (e z) = _ * f (e (z + 0))
    rw [hr, he, add_zero, inner_zero_left, zero_div, add_zero, inner_smul_right]) h0
  ext f
  have hf : U (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e.symm f) = f := by
    ext x
    show f (e.symm (e x)) = f x
    rw [e.symm_apply_apply]
  rw [← hf]
  exact DFunLike.congr_fun this _
end PositivityTheory.ThKF0.RealL
