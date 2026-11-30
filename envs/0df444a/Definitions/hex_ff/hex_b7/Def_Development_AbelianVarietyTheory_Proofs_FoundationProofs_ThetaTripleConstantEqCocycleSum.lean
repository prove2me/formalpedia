-- Prove2me | Definitions.hex_ff.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaTripleConstantEqCocycleSum
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaTripleConstantEqCocycleSum
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T14:37:34.791429+00:00
-- url     : https://prove2.me/theorems/ffb74cd3-37ce-5cbf-aef3-da2a8f15ca5e
-- title:
--   Theta Triple Constant Eq Cocycle Sum
-- statement:
--   Definitions and structural lemmas for Theta Triple Constant Eq Cocycle Sum, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ThetaTripleConstantEqCocycleSum.lean

import Mathlib
import Definitions.hex_0f.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HESmulRight
import Definitions.hex_c1.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaTranslateCombinationCoefEqZeroStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.InertSign
open scoped BigOperators
namespace GlobalTheory.TripleConstant
end GlobalTheory.TripleConstant


