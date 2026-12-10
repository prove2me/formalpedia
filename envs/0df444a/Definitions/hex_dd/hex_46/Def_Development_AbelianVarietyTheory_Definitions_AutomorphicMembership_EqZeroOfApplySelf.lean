-- Prove2me | Definitions.hex_dd.hex_46.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EqZeroOfApplySelf
-- name    : Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EqZeroOfApplySelf
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-10T05:01:09.452908+00:00
-- url     : https://prove2.me/theorems/dd464bd9-da41-5c0b-91ad-de637aa553b2
-- title:
--   Eq Zero Of Apply Self
-- statement:
--   Definitions and structural lemmas for Eq Zero Of Apply Self, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/EqZeroOfApplySelf.lean

import Mathlib
import Definitions.hex_97.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsIvDOfDefinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal
namespace GlobalTheory.LocM.TorCheck
variable {O : Type} [CommRing O] {X : Type} [AddCommGroup X] [Module O X] [Module.Finite O X]
variable {E : Type} [Field E] [NumberField E] [IsCMField E] (H : Host E)
end GlobalTheory.LocM.TorCheck


