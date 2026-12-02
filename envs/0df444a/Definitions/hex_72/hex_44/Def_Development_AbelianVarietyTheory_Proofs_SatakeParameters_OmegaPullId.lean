-- Prove2me | Definitions.hex_72.hex_44.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_OmegaPullId
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_OmegaPullId
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-02T09:45:06.075154+00:00
-- url     : https://prove2.me/theorems/7244749c-7a02-5976-a727-1d788d817621
-- title:
--   Omega Pull Id
-- statement:
--   Definitions and structural lemmas for Omega Pull Id, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/OmegaPullId.lean

import Mathlib
import Definitions.hex_68.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_CoeEqAlgebraMapZeroEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Opposite ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.HodgeCoh
set_option autoImplicit false
namespace GlobalTheory.HodgeCoh
open GlobalTheory.CechDR
variable {k : Type} [CommRing k] {X : Scheme.{0}}
end GlobalTheory.HodgeCoh


