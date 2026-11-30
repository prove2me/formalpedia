-- Prove2me | solution 1 for UpperTheory.V.Z.IntegralApplyAeEq.nAll
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T16:32:18.553463+00:00
-- url     : https://prove2.me/submissions/3cb96581-947c-4643-af0f-b3d86b320b1a

import Definitions.hex_ff.hex_a3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ScatteringLimits_Carries
import Definitions.hex_99.hex_fd.Def_GroundTheory_AutomorphicForms_TraceNormComp
import Definitions.hex_35.hex_0d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ScatteringLimits_ConvolutionSpectra_CobTail
import Definitions.hex_80.hex_ac.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ScatteringLimits_ConvolutionSpectra_CobLaws
import Definitions.hex_db.hex_5c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ScatteringLimits_ConvolutionSpectra_NAll
import Theorems.hex_48.hex_e8.Thm_UpperTheory_V_Z_IntegralApplyAeEq_cobLaws
import Theorems.hex_1a.hex_c3.Thm_UpperTheory_V_Z_IntegralApplyAeEq_cobTail


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GroundTheory.Automorphic PositivityTheory.Rg.Tf.IntegralApplyAeEq Set Filter Topology UpperTheory.V.Z.IntegralApplyAeEq
open scoped InnerProductSpace FourierTransform ComplexConjugate
namespace UpperTheory.V.Z.IntegralApplyAeEq
theorem _root_.solution :
    ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] [CompleteSpace V] {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] [CompleteSpace W] (M : Sc H V W) (N : W →ₗ[ℂ] V), M.IsN N → ∀ p : L W, Bdd p → M.F.Cob (M.J' p - M.J (one V (N (∫ x, p x)))) := by
  intro H _ _ _ V _ _ _ _ W _ _ _ _ M N hN p hp
  obtain ⟨h1, h2⟩ := cobTail p
  have h3 := (h2 (h1 hp)).2
  have h4 := (cobLaws (shF W)).2.2.2.2.2.2.2 M.F.rev (M.J'.toContinuousLinearEquiv : L W →L[ℂ] H) (fun t h => by
    show M.J' (sh W t h) = M.F.U (-t) (M.J' h)
    rw [M.hJ', neg_neg]) _ h3
  have h5 := ((cobLaws M.F).2.2.2.1 _).1 h4
  have h6 := ((cobLaws M.F).2.1 _ _ h5 (hN (∫ x, p x))).1
  convert h6 using 1
  simp
end UpperTheory.V.Z.IntegralApplyAeEq
