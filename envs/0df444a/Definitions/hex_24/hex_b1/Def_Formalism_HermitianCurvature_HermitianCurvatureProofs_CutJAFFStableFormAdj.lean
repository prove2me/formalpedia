-- Prove2me | Definitions.hex_24.hex_b1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAFFStableFormAdj
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAFFStableFormAdj
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T19:09:03.433021+00:00
-- url     : https://prove2.me/theorems/24b1f80a-2038-5f7c-8534-bc52842221c8
-- title:
--   Cut JAFFStable Form Adj
-- statement:
--   Definitions and structural lemmas for Cut JAFFStable Form Adj, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJAFFStableFormAdj.lean

import Definitions.hex_c9.hex_e5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAFFStableAdjIntCut
import Definitions.hex_8c.hex_19.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAFFStableAdjCont
import Definitions.hex_45.hex_b1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TriangleInequalityAtPlace
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt MeasureTheory Filter Topology
namespace Formalism.FourierDecayAlt.P.CutMP.JA.FFS.AC
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
end Formalism.FourierDecayAlt.P.CutMP.JA.FFS.AC
namespace Formalism.FourierDecayAlt.P.CutMP.JA.FFS
open Formalism.FourierDecayAlt.P.CutMP.JA.FFS.AC
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
end Formalism.FourierDecayAlt.P.CutMP.JA.FFS


