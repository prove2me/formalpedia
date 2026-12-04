-- Prove2me | Definitions.hex_07.hex_55.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormLineDecompositionsOfBaseSpaceProof
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormLineDecompositionsOfBaseSpaceProof
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T21:39:13.709525+00:00
-- url     : https://prove2.me/theorems/07559447-aa6e-57e8-b347-b65bdc89606e
-- title:
--   Norm Line Decompositions Of Base Space Proof
-- statement:
--   Definitions and structural lemmas for Norm Line Decompositions Of Base Space Proof, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/NormLineDecompositionsOfBaseSpaceProof.lean

import Mathlib
import Definitions.hex_a2.hex_37.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_FlatSpaceComponents
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH NumberField IsDedekindDomain
open scoped nonZeroDivisors
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.Proof.normLineDecompositionsOfBaseSpace_proof
open GlobalTheory.IndefiniteRowSideFullHecke.FlatSpaceComponents
end GlobalTheory.Proof.normLineDecompositionsOfBaseSpace_proof


