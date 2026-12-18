-- Prove2me | Definitions.hex_58.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSectionRatiosGenerateModMaximalStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSectionRatiosGenerateModMaximalStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-18T01:26:53.824196+00:00
-- url     : https://prove2.me/theorems/58238434-c60a-5f02-b1d0-ca487c460d26
-- title:
--   Exists Section Ratios Generate Mod Maximal Statement
-- statement:
--   Definitions and structural lemmas for Exists Section Ratios Generate Mod Maximal Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSectionRatiosGenerateModMaximalStatement.lean

import Mathlib
import Definitions.hex_ab.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSectionRatiosGenerateModMaximal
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


