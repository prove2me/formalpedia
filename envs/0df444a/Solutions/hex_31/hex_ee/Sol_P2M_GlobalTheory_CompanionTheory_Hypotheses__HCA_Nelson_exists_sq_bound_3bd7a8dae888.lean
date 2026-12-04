-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Nelson_exists_sq_bound_3bd7a8dae888
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T08:08:21.94872+00:00
-- url     : https://prove2.me/submissions/1644d8cb-a3b7-4fb4-bb70-ff8b64a9a3e7

import Mathlib
import Definitions.hex_ca.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsSmoothVec
import Definitions.hex_35.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_NelsonExistsWordGrowthConstant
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
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.LinRed GlobalTheory.FlagMeas GlobalTheory.RealInd GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.HCA
open scoped InnerProductSpace ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.HCA GlobalTheory.CompanionTheory.Hypotheses₂.HCA.Nelson
variable {M : Type} [NormedAddCommGroup M] [InnerProductSpace ℂ M] {d : ℕ}
namespace GlobalTheory.CompanionTheory.Hypotheses₂.HCA.Nelson
theorem _root_.solution (T : Module.End ℂ M) (V : Submodule ℂ M) [FiniteDimensional ℂ V] :
    ∃ s : ℝ, 0 ≤ s ∧ ∀ u ∈ V, ‖T u‖ ≤ s ^ 2 * ‖u‖ := by
  refine ⟨Real.sqrt ‖LinearMap.toContinuousLinearMap (T.comp V.subtype)‖, Real.sqrt_nonneg _,
    fun u hu => ?_⟩
  rw [Real.sq_sqrt (ContinuousLinearMap.opNorm_nonneg _)]
  exact (LinearMap.toContinuousLinearMap (T.comp V.subtype)).le_opNorm ⟨u, hu⟩
end GlobalTheory.CompanionTheory.Hypotheses₂.HCA.Nelson
