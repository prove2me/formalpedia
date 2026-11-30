-- Prove2me | Definitions.hex_de.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsCompatibleSections
-- name    : Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsCompatibleSections
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-23T11:49:27.777795+00:00
-- url     : https://prove2.me/theorems/ded583a3-03b7-4945-922d-4f9cad2e011a
-- title:
--   Exists Compatible Sections
-- statement:
--   Definitions and structural lemmas for Exists Compatible Sections, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/ExistsCompatibleSections.lean

import Mathlib
import Definitions.hex_85.hex_84.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsSecLiftStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.SecLifts
end GlobalTheory.SecLifts


