-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.TLA.M2.comm_phi_tau
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T10:13:21.429466+00:00
-- url     : https://prove2.me/submissions/285d4738-b363-4e8b-8214-60eca903fa37

import Definitions.hex_44.hex_bc.Def_Formalism_HermitianCurvature_StatementTL
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_5f.hex_07.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameOfAdmissibleWord
import Definitions.hex_4a.hex_b1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StarStartConjugationIdentity
import Theorems.hex_92.hex_9e.Thm_Formalism_FourierDecayAlt_P_TLA_M2_io_comm_io

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.TLA Formalism.FourierDecayAlt.P.TLA.M2
open Matrix Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.TL Formalism.FourierDecayAlt.P.RuleGD
variable {A : Type} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] {r : ℕ} {S : Type} [Fintype S]
  [DecidableEq S]
namespace Formalism.FourierDecayAlt.P.TLA.M2
theorem _root_.solution (L : LevelData A r) :
    Commute (io (L.ζ * L.ζbi * L.GGi) : SlopeTestRemainingChoices S A) (io (L.TT • L.ζi)) := by
  have c1 : Commute L.ζ L.ζi := L.fns_comm _ (by simp) _ (by simp)
  have c2 : Commute L.ζbi L.ζi := L.fns_comm _ (by simp) _ (by simp)
  have c3 : Commute L.GGi L.ζi := L.fns_comm _ (by simp) _ (by simp)
  exact io_comm_io (((c1.mul_left c2).mul_left c3).smul_right L.TT)
end Formalism.FourierDecayAlt.P.TLA.M2
