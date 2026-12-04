-- Prove2me | Definitions.hex_bb.hex_49.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASAPairLACInt
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASAPairLACInt
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T23:28:11.065496+00:00
-- url     : https://prove2.me/theorems/bb491e00-a72a-5686-a70a-28e06cdc791f
-- title:
--   Cut JASAPair LACInt
-- statement:
--   Definitions and structural lemmas for Cut JASAPair LACInt, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJASAPairLACInt.lean

import Definitions.hex_f6.hex_95.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASAPairLACCut
import Definitions.hex_cf.hex_e5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RankOneEmbeddings
import Definitions.hex_23.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RegularisedPairingViaPhase
import Definitions.hex_3d.hex_90.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASAPairLACProper
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Topology
open Formalism.FourierDecayAlt
open Formalism.REAL Formalism.QuantumDeterminants
namespace Formalism.FourierDecayAlt.P.CutMP.JA.SA
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
end Formalism.FourierDecayAlt.P.CutMP.JA.SA


