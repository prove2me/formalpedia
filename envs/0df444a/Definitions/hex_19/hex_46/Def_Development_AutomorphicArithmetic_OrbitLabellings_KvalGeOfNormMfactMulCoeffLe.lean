-- Prove2me | Definitions.hex_19.hex_46.Def_Development_AutomorphicArithmetic_OrbitLabellings_KvalGeOfNormMfactMulCoeffLe
-- name    : Development_AutomorphicArithmetic_OrbitLabellings_KvalGeOfNormMfactMulCoeffLe
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T14:15:59.429044+00:00
-- url     : https://prove2.me/theorems/19463b8d-2d0d-5cff-bf83-5ce7b445d706
-- title:
--   Kval Ge Of Norm Mfact Mul Coeff Le
-- statement:
--   Definitions and structural lemmas for Kval Ge Of Norm Mfact Mul Coeff Le, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/OrbitLabellings/KvalGeOfNormMfactMulCoeffLe.lean

import Mathlib
import Definitions.hex_ac.hex_e7.Def_Formalism_SharpRestriction_Divisibility_ProductZerothFirstParts
import Definitions.hex_75.hex_5a.Def_Formalism_GaussJetBounds_Statement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators
namespace UpperTheory.ColumnLengthWeights
open Formalism.MainNotions.product_zeroth_first_parts
variable {Lt : Type} [Fintype Lt] [DecidableEq Lt] (N0 N1 : ℕ) (a : Lt → ℕ)
def wt : XZ Lt N0 N1 → ℕ := Sum.elim (fun _ => 0) (fun z => a z.1)
end UpperTheory.ColumnLengthWeights


