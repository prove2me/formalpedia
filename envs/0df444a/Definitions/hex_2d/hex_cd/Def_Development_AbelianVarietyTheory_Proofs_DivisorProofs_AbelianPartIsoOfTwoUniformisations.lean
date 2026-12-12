-- Prove2me | Definitions.hex_2d.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianPartIsoOfTwoUniformisations
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianPartIsoOfTwoUniformisations
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T11:19:22.604578+00:00
-- url     : https://prove2.me/theorems/2dcdefff-c0fb-550d-8a9d-932ac457e6bc
-- title:
--   Abelian Part Iso Of Two Uniformisations
-- statement:
--   Definitions and structural lemmas for Abelian Part Iso Of Two Uniformisations, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbelianPartIsoOfTwoUniformisations.lean

import Mathlib
import Definitions.hex_e7.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapsAtExpLeB
import Definitions.hex_93.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAbelianPartHomUniformisedGroups
import Definitions.hex_44.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AbelianPartIsoIsMonHomAndRigidified
import Definitions.hex_6f.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UnifPreCharacterGroupIso
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
noncomputable section
namespace GlobalTheory.MumCmp
end GlobalTheory.MumCmp


