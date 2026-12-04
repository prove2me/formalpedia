-- Prove2me | Definitions.hex_17.hex_96.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDACapToda
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDACapToda
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T00:46:21.007075+00:00
-- url     : https://prove2.me/theorems/17963b7e-b6f0-5bda-b234-a8008fd5d6b6
-- title:
--   Cut JDHat JDACap Toda
-- statement:
--   Definitions and structural lemmas for Cut JDHat JDACap Toda, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJDHatJDACapToda.lean

import Definitions.hex_b3.hex_a3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHat
import Definitions.hex_2b.hex_9e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapAGrp
import Definitions.hex_3b.hex_5c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PbDegTopOfPolyTop
import Definitions.hex_53.hex_3b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellValues
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
namespace Formalism.FourierDecayAlt.P.CutMP.JDAToda
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.Qx5 Formalism.FourierDecayAlt.P.Qx2 Formalism.FourierDecayAlt.P.PBN Formalism.FourierDecayAlt.P.PBN.MC
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]
end Formalism.FourierDecayAlt.P.CutMP.JDAToda
namespace Formalism.FourierDecayAlt.P.CutMP
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
end Formalism.FourierDecayAlt.P.CutMP


