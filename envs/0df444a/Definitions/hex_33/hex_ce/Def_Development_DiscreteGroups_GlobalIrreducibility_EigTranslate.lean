-- Prove2me | Definitions.hex_33.hex_ce.Def_Development_DiscreteGroups_GlobalIrreducibility_EigTranslate
-- name    : Development_DiscreteGroups_GlobalIrreducibility_EigTranslate
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T11:08:48.367345+00:00
-- url     : https://prove2.me/theorems/33ce67b8-6c91-417c-b11a-2810e700ac93
-- title:
--   Eig Translate
-- statement:
--   Definitions and structural lemmas for Eig Translate, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/EigTranslate.lean

import Mathlib
import Definitions.hex_44.hex_7d.Def_Development_DiscreteGroups_GlobalIrreducibility_DzCliff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module Polynomial
set_option linter.all false
namespace DiscreteGroups.sglob.DzCliff
variable {W V : Type*} [Group W] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
end DiscreteGroups.sglob.DzCliff


