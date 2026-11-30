-- Prove2me | Definitions.hex_18.hex_ed.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LinkedUnramifiedChains_DerivativeDivisibility_LeJoint
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LinkedUnramifiedChains_DerivativeDivisibility_LeJoint
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T18:04:37.030574+00:00
-- url     : https://prove2.me/theorems/18edcd4b-9ad0-53af-874b-73bc8406465d
-- title:
--   Le Joint
-- statement:
--   Definitions and structural lemmas for Le Joint, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/LinkedUnramifiedChains/DerivativeDivisibility/LeJoint.lean

import Definitions.hex_4c.hex_3e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LinkedUnramifiedChains_CmpPrime
import Mathlib.LinearAlgebra.Eigenspace.Pi
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.Charpoly.BaseChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial TensorProduct
namespace UpperTheory.V.J
section
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
end
end UpperTheory.V.J


