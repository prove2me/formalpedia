-- Prove2me | Definitions.hex_be.hex_62.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_ExistsAbelianSectionOfUniversalFibreSectionStatement
-- name    : Development_AbelianVarietyTheory_Proofs_TorusSplitting_ExistsAbelianSectionOfUniversalFibreSectionStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T15:23:45.438156+00:00
-- url     : https://prove2.me/theorems/be62e8d8-edfd-50d0-bc11-1a550f3124cf
-- title:
--   Exists Abelian Section Of Universal Fibre Section Statement
-- statement:
--   Definitions and structural lemmas for Exists Abelian Section Of Universal Fibre Section Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TorusSplitting/ExistsAbelianSectionOfUniversalFibreSectionStatement.lean

import Mathlib
import Definitions.hex_22.hex_00.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_ExistsAbelianSectionOfUniversalFibreSection
import Definitions.hex_7b.hex_5e.Def_Development_AbelianVarietyTheory_Definitions_TorusSections_ExistsSecTie
import Definitions.hex_1b.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_TorusSections_IsTorusOf
import Definitions.hex_9a.hex_b5.Def_Formalism_LocalToGlobal_ProjectiveLattices_DataAtPointN3
import Definitions.hex_0d.hex_b6.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiesOverBaseChange
import Definitions.hex_5d.hex_73.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ETPoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR Formalism.L2.Pj GlobalTheory.EtaForm GlobalTheory.EtaVal
open Formalism.MainNotions.DIV.Cons (SCF intO)
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory


