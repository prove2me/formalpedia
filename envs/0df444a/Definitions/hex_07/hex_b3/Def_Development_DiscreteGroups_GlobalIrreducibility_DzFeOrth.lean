-- Prove2me | Definitions.hex_07.hex_b3.Def_Development_DiscreteGroups_GlobalIrreducibility_DzFeOrth
-- name    : Development_DiscreteGroups_GlobalIrreducibility_DzFeOrth
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T10:40:45.865558+00:00
-- url     : https://prove2.me/theorems/07b3d938-961c-4f72-abf6-6920e0b71352
-- title:
--   Dz Fe Orth
-- statement:
--   Definitions and structural lemmas for Dz Fe Orth, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzFeOrth.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace DiscreteGroups.sglob.DzFe
variable {g : ℕ} [Fact g.Prime]
def psiC (ψ₀ : AddChar (ZMod g) Circle) : AddChar (ZMod g) ℂ where
  toFun x := (ψ₀ x : ℂ)
  map_zero_eq_one' := by simp
  map_add_eq_mul' a b := by simp [AddChar.map_add_eq_mul]
end DiscreteGroups.sglob.DzFe


