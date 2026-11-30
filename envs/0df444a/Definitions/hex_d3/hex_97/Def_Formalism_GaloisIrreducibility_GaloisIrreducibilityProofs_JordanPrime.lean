-- Prove2me | Definitions.hex_d3.hex_97.Def_Formalism_GaloisIrreducibility_GaloisIrreducibilityProofs_JordanPrime
-- name    : Formalism_GaloisIrreducibility_GaloisIrreducibilityProofs_JordanPrime
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-22T18:07:15.937793+00:00
-- url     : https://prove2.me/theorems/d39742fe-436f-4f42-a8d2-9695d60b9eaf
-- title:
--   Jordan Prime
-- statement:
--   Definitions and structural lemmas for Jordan Prime, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/GaloisIrreducibility/GaloisIrreducibilityProofs/JordanPrime.lean

import Definitions.hex_7d.hex_54.Def_Formalism_GaloisIrreducibility_Statement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace Formalism.GaloisIrreducibility
open Equiv Equiv.Perm MulAction
namespace CycleCommutantPowers
variable {α : Type} [Fintype α] [DecidableEq α]
end CycleCommutantPowers
end Formalism.GaloisIrreducibility


