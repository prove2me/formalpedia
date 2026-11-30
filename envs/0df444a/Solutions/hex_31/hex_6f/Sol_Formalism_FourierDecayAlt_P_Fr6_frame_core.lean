-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Fr6.frame_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T04:43:39.328077+00:00
-- url     : https://prove2.me/submissions/96ed8a6a-e79b-48c8-b5df-912c3514265e

import Definitions.hex_74.hex_c2.Def_Formalism_HermitianCurvature_StatementFr
import Definitions.hex_67.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositionInsertionDiagonalCompat
import Definitions.hex_54.hex_86.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TransferMatrixFactorization
import Definitions.hex_8b.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QuasiDeterminantFromEntries
import Definitions.hex_a2.hex_0e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EmbedLoweringConstant
import Theorems.hex_af.hex_a6.Thm_Formalism_FourierDecayAlt_P_Fr6_core1
import Theorems.hex_6f.hex_01.Thm_Formalism_FourierDecayAlt_P_Fr6_frame_x_commute
import Theorems.hex_76.hex_59.Thm_Formalism_FourierDecayAlt_P_Fr6_frame_x_inv_mul_x
import Theorems.hex_70.hex_12.Thm_Formalism_FourierDecayAlt_P_rtt_relation_entries


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.YangianSpanCharacter.T Formalism.YangianSpanCharacter.Y Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Fr6
set_option linter.unusedSimpArgs false
variable {A S : Type} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] [Fintype S] [DecidableEq S] {r : ℕ}
namespace Formalism.FourierDecayAlt.P.Fr6
theorem _root_.solution {L : LevelData A r} {f : FrameData S A} (hf : IsFrame L f) {Y Ya : ℂ} (hY : Y ∈ f.reg)
    (hYa : Ya ∈ f.inv) (hYa1 : Ya + 1 ∈ f.inv) :
    (Y - Ya) • (io L.GG * f.x Y * f.l L Ya * f.F - f.l L Ya * (io L.GG * f.x Y) * f.F) =
      io L.GG * f.x Y * f.l L Ya * f.F - f.F * f.TT Y 1 0 :=
  core1 (Y - Ya) f.F (f.TT Y 1 1) (f.TT Ya 1 1) (f.TT Y 1 0) (f.TT Ya 1 0) (io L.GG * f.x Y) (io L.GG * f.x Ya)
    (f.xi Ya * io L.GGi) (f.l L Ya) (hf.frame_τ Y hY) (hf.frame_τ Ya (hf.inv_reg hYa)) (hf.frame_l Ya hYa hYa1)
    (frame_x_commute hf Y Ya) (frame_x_inv_mul_x hf hYa)
    (rtt_relation_entries ℂ (SlopeTestRemainingChoices S A) f.TT Ya Y (hf.module.rtt Ya (hf.inv_reg hYa) Y hY) 1 1 1 0)
end Formalism.FourierDecayAlt.P.Fr6
