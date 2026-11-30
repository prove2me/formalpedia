-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Fr6.T_fn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T04:43:34.640055+00:00
-- url     : https://prove2.me/submissions/a6a61e81-a0e8-465b-9b85-9c5933cac26a

import Definitions.hex_74.hex_c2.Def_Formalism_HermitianCurvature_StatementFr
import Definitions.hex_67.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositionInsertionDiagonalCompat
import Definitions.hex_54.hex_86.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TransferMatrixFactorization
import Definitions.hex_8b.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QuasiDeterminantFromEntries
import Definitions.hex_a2.hex_0e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EmbedLoweringConstant
import Theorems.hex_3a.hex_13.Thm_Formalism_FourierDecayAlt_P_Fr6_fn_comm
import Theorems.hex_49.hex_82.Thm_Formalism_FourierDecayAlt_P_Fr6_mG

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
theorem _root_.solution {L : LevelData A r} {f : FrameData S A} (hf : IsFrame L f) (Y : ℂ) {g : A} (hg : g ∈ zfns L) :
    io L.GG * f.x Y * io g = io g * (io L.GG * f.x Y) := by
  rw [mul_assoc, (hf.x_fn Y g hg).eq, ← mul_assoc, fn_comm L (mG L) hg, mul_assoc]
end Formalism.FourierDecayAlt.P.Fr6
