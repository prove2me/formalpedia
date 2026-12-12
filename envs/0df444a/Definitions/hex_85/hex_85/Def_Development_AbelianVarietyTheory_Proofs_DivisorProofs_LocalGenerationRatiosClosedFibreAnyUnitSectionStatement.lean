-- Prove2me | Definitions.hex_85.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalGenerationRatiosClosedFibreAnyUnitSectionStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalGenerationRatiosClosedFibreAnyUnitSectionStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T12:22:06.256305+00:00
-- url     : https://prove2.me/theorems/8585bfd2-45c3-5378-bf2c-f0cb766c625f
-- title:
--   Local Generation Ratios Closed Fibre Any Unit Section Statement
-- statement:
--   Definitions and structural lemmas for Local Generation Ratios Closed Fibre Any Unit Section Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalGenerationRatiosClosedFibreAnyUnitSectionStatement.lean

import Mathlib
import Definitions.hex_69.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalGenerationRatiosClosedFibreAnyUnitSection
import Mathlib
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


