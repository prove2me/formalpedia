-- Prove2me | solution 1 for ModelDimension.ChowFactor.linForm_dvd_of_vanish
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T09:22:19.815853+00:00
-- url     : https://prove2.me/submissions/997bcd3d-354e-436f-b0a6-80e873d4916d

import Definitions.hex_3c.hex_68.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_IsScaleStable
import Definitions.hex_b2.hex_96.Def_Development_WeilBound_CoreStatements_CommonZeroEvaluation_EvalEqZeroOfCommonZero
import Theorems.hex_ba.hex_64.Thm_ModelDimension_ChowFactor_linForm_dvd_sub_shift
import Theorems.hex_b1.hex_9c.Thm_ModelDimension_ChowFactor_shiftHom_eq_zero
import Theorems.hex_1b.hex_9e.Thm_ModelDimension_ChowFactor_exists_dual
import Theorems.hex_50.hex_6e.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_RestrictTwist_exists_dual_bbc8f1838554


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory.Heights₂.Heights MeasureTheory MvPolynomial Matrix GlobalTheory.CompanionTheory.Ar.Short.Crofton
open scoped ENNReal
open ModelDimension ModelDimension.ChowFactor
noncomputable section
variable {n : ℕ}
namespace ModelDimension.ChowFactor
theorem _root_.solution {x : Fin n → ℂ} (hx : x ≠ 0) {p : MvPolynomial (Fin n) ℂ}
    (hp : ∀ u : Fin n → ℂ, ∑ j, u j * x j = 0 → eval u p = 0) : linForm x ∣ p := by
  obtain ⟨c, hc⟩ := exists_dual hx
  have := linForm_dvd_sub_shift x c p
  rwa [shiftHom_eq_zero hc hp, sub_zero] at this
end ModelDimension.ChowFactor
