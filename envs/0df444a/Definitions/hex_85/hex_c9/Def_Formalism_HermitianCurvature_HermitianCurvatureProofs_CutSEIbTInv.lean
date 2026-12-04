-- Prove2me | Definitions.hex_85.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSEIbTInv
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSEIbTInv
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T04:49:16.347545+00:00
-- url     : https://prove2.me/theorems/85c95615-7cef-510a-902f-35fee6b3ce85
-- title:
--   Cut SEIb TInv
-- statement:
--   Definitions and structural lemmas for Cut SEIb TInv, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSEIbTInv.lean

import Definitions.hex_09.hex_48.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSE2
import Definitions.hex_67.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositionInsertionDiagonalCompat
import Definitions.hex_8d.hex_f0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ScalarCommuteTransposedRMatrixEntry
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.FourierDecayAlt.Wd
noncomputable section
namespace Formalism.FourierDecayAlt.P.CutSE
namespace IbTInvPf
variable {K A S : Type} [Field K] [StarRing K] [Ring A] [StarRing A] [Algebra K A] [StarModule K A]
  [Fintype S] [DecidableEq S]
end IbTInvPf
end Formalism.FourierDecayAlt.P.CutSE


