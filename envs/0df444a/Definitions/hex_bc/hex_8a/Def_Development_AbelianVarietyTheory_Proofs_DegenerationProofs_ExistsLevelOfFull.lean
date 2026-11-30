-- Prove2me | Definitions.hex_bc.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsLevelOfFull
-- name    : Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsLevelOfFull
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T12:05:56.400743+00:00
-- url     : https://prove2.me/theorems/bc8a0dee-08c2-521f-8109-6b5003566d0a
-- title:
--   Exists Level Of Full
-- statement:
--   Definitions and structural lemmas for Exists Level Of Full, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsLevelOfFull.lean

import Mathlib
import Definitions.hex_fb.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CharZeroOfIsPrimitiveRoot
import Definitions.hex_54.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_ExistsLevelStructureOfWeilPairing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
noncomputable section
namespace GlobalTheory.FullLevel
section Abstract
variable {G L : Type} [CommGroup G] [AddCommGroup L] {r n : ℕ} {ev : L → G}
end Abstract
end GlobalTheory.FullLevel
namespace GlobalTheory
end GlobalTheory


