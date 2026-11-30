-- Prove2me | Definitions.hex_b9.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockAdjoints
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockAdjoints
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T08:39:29.618194+00:00
-- url     : https://prove2.me/theorems/b9289af3-ded6-4eef-bf49-1eca7ff1eed3
-- title:
--   Fock Adjoints
-- statement:
--   Definitions and structural lemmas for Fock Adjoints, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockAdjoints.lean

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_3f.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LineMatrixKroneckerLeftFactorEqZeroOfIsPC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.FockAdj
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg GlobalTheory.FockDeg MvPolynomial Matrix
variable {p q r s : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
end GlobalTheory.FockAdj


