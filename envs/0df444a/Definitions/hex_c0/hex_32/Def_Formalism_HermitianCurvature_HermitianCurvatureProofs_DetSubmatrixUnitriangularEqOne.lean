-- Prove2me | Definitions.hex_c0.hex_32.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DetSubmatrixUnitriangularEqOne
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_DetSubmatrixUnitriangularEqOne
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-24T15:51:35.393797+00:00
-- url     : https://prove2.me/theorems/c0329124-bf84-405d-a986-891a579a5626
-- title:
--   Det Submatrix Unitriangular Eq One
-- statement:
--   Definitions and structural lemmas for Det Submatrix Unitriangular Eq One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/DetSubmatrixUnitriangularEqOne.lean

import Definitions.hex_f5.hex_f1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DeterminantReindex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.FourierDecayAlt Formalism.QuantumDeterminants
namespace Formalism.FourierDecayAlt.P
open C2x2 CardInsertEmbedding DeterminantReindex
end Formalism.FourierDecayAlt.P


