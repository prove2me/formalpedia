-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.TLA.M2.kMat_star
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T10:17:42.237167+00:00
-- url     : https://prove2.me/submissions/705bb2ce-2821-4a4a-87ab-37619f98bf31

import Definitions.hex_44.hex_bc.Def_Formalism_HermitianCurvature_StatementTL
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_5f.hex_07.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameOfAdmissibleWord
import Definitions.hex_4a.hex_b1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StarStartConjugationIdentity
import Theorems.hex_8e.hex_dd.Thm_Formalism_FourierDecayAlt_P_TLA_M2_kAlg_star
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at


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
noncomputable section
variable {A : Type} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] {r : ℕ}
variable {S : Type} [Fintype S] [DecidableEq S]
namespace Formalism.FourierDecayAlt.P.TLA.M2
theorem _root_.solution {L : LevelData A r} {st : Start A} (h : IsLevelStart L st) {M : SlopeTestRemainingChoices S A} (hM : kMat st M) :
    kMat st (star M) := by
  unfold kMat at *
  intro i j
  rw [Matrix.star_apply]
  exact kAlg_star h (hM j i)
end Formalism.FourierDecayAlt.P.TLA.M2
