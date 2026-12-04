-- Prove2me | Definitions.hex_04.hex_48.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AsmCastMCastM
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_AsmCastMCastM
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T15:56:44.119252+00:00
-- url     : https://prove2.me/theorems/04480473-9522-55c5-9494-4d38c19b8d3f
-- title:
--   Asm Cast MCast M
-- statement:
--   Definitions and structural lemmas for Asm Cast MCast M, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/AsmCastMCastM.lean

import Definitions.hex_6a.hex_6d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegrableUnipotentRankOne
import Definitions.hex_95.hex_f6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegrableSliceAppendSingle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace Formalism.FourierDecayAlt.P.PBH
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
variable {k : ℕ}
end Formalism.FourierDecayAlt.P.PBH


