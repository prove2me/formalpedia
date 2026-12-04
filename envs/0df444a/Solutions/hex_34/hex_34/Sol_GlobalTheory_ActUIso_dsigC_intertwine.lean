-- Prove2me | solution 1 for GlobalTheory.ActUIso.dsigC_intertwine
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T01:34:55.634816+00:00
-- url     : https://prove2.me/submissions/2cb5e3d4-b834-4975-8460-fad5c6c7cdad

import Mathlib
import Definitions.hex_33.hex_82.Def_Formalism_PeriodIntegrals_DSInfCharCap
import Definitions.hex_59.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_PseudoCoefficientSeparation
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_8a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementB
import Definitions.hex_99.hex_4f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_LanglandsClassification
import Definitions.hex_d0.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RestrOfNotMem
import Definitions.hex_d6.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsometryIntertwinesEnveloping
import Theorems.hex_e0.hex_98.Thm_GlobalTheory_ActUIso_inG_smul_add_theta
import Theorems.hex_8b.hex_8f.Thm_GlobalTheory_ActUIso_inG_smul_sub_theta
import Theorems.hex_42.hex_ad.Thm_GlobalTheory_ActUIso_dsig_intertwine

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
    (Y : Matrix (Fin n) (Fin n) ℂ) (w : H') :
    PI.DSInfCharCap.dsigC ε ρ Y (T w) = T (PI.DSInfCharCap.dsigC ε ρ' Y w) := by
  unfold PI.DSInfCharCap.dsigC
  rw [dsig_intertwine ε ρ ρ' T hT _ (inG_smul_add_theta ε Y),
    dsig_intertwine ε ρ ρ' T hT _ (inG_smul_sub_theta ε Y), map_add, map_smul]
end GlobalTheory.ActUIso
