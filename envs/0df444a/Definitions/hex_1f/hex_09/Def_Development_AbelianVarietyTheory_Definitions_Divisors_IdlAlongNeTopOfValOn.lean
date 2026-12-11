-- Prove2me | Definitions.hex_1f.hex_09.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IdlAlongNeTopOfValOn
-- name    : Development_AbelianVarietyTheory_Definitions_Divisors_IdlAlongNeTopOfValOn
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-10T21:15:55.870298+00:00
-- url     : https://prove2.me/theorems/1f09df85-fd2d-5b45-a474-c5d3efff74e9
-- title:
--   Idl Along Ne Top Of Val On
-- statement:
--   Definitions and structural lemmas for Idl Along Ne Top Of Val On, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IdlAlongNeTopOfValOn.lean

import Mathlib
import Definitions.hex_5e.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsThetaCompact
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH
open scoped CategoryTheory.Obj
namespace GlobalTheory.Poinc.Basic₂
variable {o : Type} [CommRing o] {ζ : o} {g n : ℕ} {F : SFam g n ζ}
end GlobalTheory.Poinc.Basic₂


