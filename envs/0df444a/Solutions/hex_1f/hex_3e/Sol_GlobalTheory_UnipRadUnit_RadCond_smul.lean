-- Prove2me | solution 1 for GlobalTheory.UnipRadUnit.RadCond.smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T20:45:54.640278+00:00
-- url     : https://prove2.me/submissions/8ea66281-c328-4872-ab4b-2eee9b35d31f

import Mathlib
import Definitions.hex_33.hex_82.Def_Formalism_PeriodIntegrals_DSInfCharCap
import Definitions.hex_59.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_PseudoCoefficientSeparation
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_8a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementB
import Definitions.hex_ba.hex_14.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HyperbolicPairInFirstFlagSpace

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.FlagMeas GlobalTheory.GKModule GlobalTheory.RealInd GlobalTheory.OpTrace
open GlobalTheory.SmoothGlob (lieSet)
open GlobalTheory.Dec (IsHaarSub HasInfChar UEquiv gelfVal)
open GlobalTheory.Orb (IsPseudoCoeff ujMat ujRep)
open scoped InnerProductSpace
open PI.DSInfCharCap (actU Egl)
noncomputable section
open GlobalTheory GlobalTheory.UnipRadUnit
variable {n : ℕ}
namespace GlobalTheory.UnipRadUnit
namespace RadCond
theorem _root_.solution {ε : Fin n → Bool} {e : Fin n → ℂ} {Y : Matrix (Fin n) (Fin n) ℂ}
    (h : RadCond ε e Y) (s : ℂ) : RadCond ε e (s • Y) := by
  refine ⟨by rw [Matrix.smul_mulVec, h.1, smul_zero], fun y hy => ?_, fun y => ?_⟩
  · obtain ⟨c, hc⟩ := h.2.1 y hy
    exact ⟨s * c, by rw [Matrix.smul_mulVec, hc, smul_smul]⟩
  · rw [Matrix.smul_mulVec, mulVec_smul, dotProduct_smul, h.2.2, smul_zero]
end RadCond
end GlobalTheory.UnipRadUnit
