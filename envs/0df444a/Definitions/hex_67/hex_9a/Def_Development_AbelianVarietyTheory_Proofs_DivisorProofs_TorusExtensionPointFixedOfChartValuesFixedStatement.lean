-- Prove2me | Definitions.hex_67.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusExtensionPointFixedOfChartValuesFixedStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusExtensionPointFixedOfChartValuesFixedStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T10:31:31.703958+00:00
-- url     : https://prove2.me/theorems/679a53a1-0ab4-578d-8414-b75d872ea955
-- title:
--   Torus Extension Point Fixed Of Chart Values Fixed Statement
-- statement:
--   Definitions and structural lemmas for Torus Extension Point Fixed Of Chart Values Fixed Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorusExtensionPointFixedOfChartValuesFixedStatement.lean

import Mathlib
import Definitions.hex_ab.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusExtensionPointFixedOfChartValuesFixed
import Mathlib
import Definitions.hex_d9.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TateProductRigidificationTrivial
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_d3.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramSub
import Definitions.hex_57.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PsiUnitOnOfFixedOverUnramifiedExtension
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


