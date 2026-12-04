-- Prove2me | Definitions.hex_e9.hex_e0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadialRaisingTopOfParts
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_RadialRaisingTopOfParts
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T18:26:16.364152+00:00
-- url     : https://prove2.me/theorems/e9e0295b-1305-5402-b92f-3ad7886496cb
-- title:
--   Radial Raising Top Of Parts
-- statement:
--   Definitions and structural lemmas for Radial Raising Top Of Parts, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RadialRaisingTopOfParts.lean

import Definitions.hex_34.hex_be.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadAATopOfParts
import Definitions.hex_53.hex_3b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellValues
import Theorems.hex_9f.hex_89.Thm_Formalism_FourierDecayAlt_P_Ux11_loc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
noncomputable section
namespace Formalism.FourierDecayAlt.P.PBN
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
section loc
variable {r : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
end loc
section jd
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
end jd
end Formalism.FourierDecayAlt.P.PBN
namespace Formalism.FourierDecayAlt.P
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.P.PBN
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
end Formalism.FourierDecayAlt.P


