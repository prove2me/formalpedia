-- Prove2me | Definitions.hex_24.hex_70.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGWaveMain
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGWaveMain
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T18:09:10.226236+00:00
-- url     : https://prove2.me/theorems/2470d749-b2d3-5e27-8d59-9b3461cc8c6d
-- title:
--   PBGWave Main
-- statement:
--   Definitions and structural lemmas for PBGWave Main, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PBGWaveMain.lean

import Definitions.hex_80.hex_77.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGSlice
import Definitions.hex_cd.hex_23.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGLet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped ComplexConjugate
noncomputable section
namespace Formalism.FourierDecayAlt.P.PBG
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
end Formalism.FourierDecayAlt.P.PBG


