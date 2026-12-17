-- Prove2me | Definitions.hex_df.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEvenTranslateOrderTwoTorusStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEvenTranslateOrderTwoTorusStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T14:35:53.951604+00:00
-- url     : https://prove2.me/theorems/df057e05-6e6b-5093-974e-0ace3fd0cd62
-- title:
--   Exists Even Translate Order Two Torus Statement
-- statement:
--   Definitions and structural lemmas for Exists Even Translate Order Two Torus Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEvenTranslateOrderTwoTorusStatement.lean

import Mathlib
import Definitions.hex_c7.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEvenTranslateOrderTwoTorus
import Definitions.hex_48.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalEnd
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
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


