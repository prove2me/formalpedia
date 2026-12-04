-- Prove2me | solution 1 for GlobalTheory.ActUIso.dsig_intertwine
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T01:23:04.843025+00:00
-- url     : https://prove2.me/submissions/5e79982f-c932-413b-a566-6925ade94cb4

import Mathlib
import Definitions.hex_33.hex_82.Def_Formalism_PeriodIntegrals_DSInfCharCap
import Definitions.hex_59.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_PseudoCoefficientSeparation
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_8a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementB
import Definitions.hex_99.hex_4f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_LanglandsClassification
import Definitions.hex_d0.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RestrOfNotMem
import Definitions.hex_d6.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsometryIntertwinesEnveloping
import Theorems.hex_1f.hex_20.Thm_GlobalTheory_ActUIso_deriv_isometry_comp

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
open GlobalTheory.RealInd.Stages Finset GlobalTheory.FlagMeas Formalism.REAL
open GlobalTheory GlobalTheory.ActUIso
variable {H H' : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
namespace GlobalTheory.ActUIso
theorem _root_.solution {n : ℕ} (ε : Fin n → Bool)
    (ρ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)) (ρ' : Matrix (Fin n) (Fin n) ℂ → (H' →L[ℂ] H'))
    (T : H' →ₗᵢ[ℂ] H) (hT : ∀ (g : UJ ε) (w : H'), T (ρ' (uMat g) w) = ρ (uMat g) (T w))
    (X : Matrix (Fin n) (Fin n) ℂ) (hX : inG ε X) (w : H') :
    PI.PhMeasCore.dsig ρ X (T w) = T (PI.PhMeasCore.dsig ρ' X w) := by
  unfold PI.PhMeasCore.dsig
  have e : (fun t : ℝ => ρ (NormedSpace.exp ((t : ℂ) • X)) (T w)) =
      fun t : ℝ => T (ρ' (NormedSpace.exp ((t : ℂ) • X)) w) := by
    funext t
    have h := hT (expG ε X t) w
    have h2 : uMat (expG ε X t) = NormedSpace.exp ((t : ℂ) • X) := toM_expG ε X t hX
    rw [h2] at h
    exact h.symm
  rw [e, deriv_isometry_comp]
end GlobalTheory.ActUIso
