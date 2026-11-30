-- Prove2me | Definitions.hex_ae.hex_a8.Def_Development_DiscreteGroups_GlobalIrreducibility_DzDigShift
-- name    : Development_DiscreteGroups_GlobalIrreducibility_DzDigShift
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T14:34:43.668171+00:00
-- url     : https://prove2.me/theorems/aea8c45b-ce8c-5401-af6c-994d0160511d
-- title:
--   Dz Dig Shift
-- statement:
--   Definitions and structural lemmas for Dz Dig Shift, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzDigShift.lean

import Definitions.hex_fc.hex_f4.Def_Development_DiscreteGroups_GlobalIrreducibility_DzStickDigits
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace DiscreteGroups.sglob.DzDig
open Finset
def ee (p n : ℕ) : ℕ := ∑ j ∈ range n, p ^ j
def cnt (p n x c : ℕ) : ℕ := #((range n).filter (fun i => c ≤ p ^ i * x % (p ^ n - 1) / ee p n))
end DiscreteGroups.sglob.DzDig


