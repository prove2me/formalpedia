-- Prove2me | Definitions.hex_ab.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSectionRatiosGenerateModMaximal
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSectionRatiosGenerateModMaximal
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-18T01:01:06.971971+00:00
-- url     : https://prove2.me/theorems/ab383a6d-032f-5668-a171-f512e2ac0b99
-- title:
--   Exists Section Ratios Generate Mod Maximal
-- statement:
--   Definitions and structural lemmas for Exists Section Ratios Generate Mod Maximal, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSectionRatiosGenerateModMaximal.lean

import Mathlib
import Definitions.hex_0e.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteThetaSectionsThickeningCoverStatement
import Definitions.hex_85.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalGenerationRatiosClosedFibreAnyUnitSectionStatement
import Definitions.hex_c0.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RatioGenerationModMaxIdealOfClosedFibreStatement
import Definitions.hex_48.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalEnd
import Definitions.hex_de.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecRatioEqRefl
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_0a.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GermRatioAgreeSelf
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


