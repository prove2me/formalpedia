-- Prove2me | Definitions.hex_84.hex_6b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HasFDerivAtFsvSelf
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_HasFDerivAtFsvSelf
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T11:05:29.133126+00:00
-- url     : https://prove2.me/theorems/846b79d8-30e5-5826-8ea8-7a6101fb0c88
-- title:
--   Has FDeriv At Fsv Self
-- statement:
--   Definitions and structural lemmas for Has FDeriv At Fsv Self, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/HasFDerivAtFsvSelf.lean

import Definitions.hex_5b.hex_e8.Def_Formalism_HermitianCurvature_TopEntryWaveEquation
import Definitions.hex_e4.hex_49.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FsvMulFsvNeg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexConjugate ContDiff
noncomputable section
namespace Formalism.FourierDecayAlt.P5
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd
section PairNeg
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
end PairNeg
end Formalism.FourierDecayAlt.P5


