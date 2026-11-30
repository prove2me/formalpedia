-- Prove2me | Definitions.hex_b6.hex_90.Def_Formalism_CyclotomicNorms_NonsquarefreeBounds_Cycles
-- name    : Formalism_CyclotomicNorms_NonsquarefreeBounds_Cycles
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-22T18:21:28.158016+00:00
-- url     : https://prove2.me/theorems/b6906834-8abf-486c-adb0-856cf333a59d
-- title:
--   Cycles
-- statement:
--   Definitions and structural lemmas for Cycles, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/CyclotomicNorms/NonsquarefreeBounds/Cycles.lean

import Definitions.hex_92.hex_fa.Def_Formalism_CyclotomicNorms_StatementA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module
noncomputable section
namespace Formalism.CyclotomicNorms
namespace CycleChains
universe u
variable {k : Type*} [Field k]
def resR {G V : Type*} [Group G] [AddCommGroup V] [Module k V] (ρ : Representation k G V)
    (W : Submodule k V) (hW : ∀ g, ∀ x ∈ W, ρ g x ∈ W) (g : G) : W →ₗ[k] W :=
  (ρ g).restrict (hW g)
end CycleChains
end Formalism.CyclotomicNorms


