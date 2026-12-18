-- Prove2me | Definitions.hex_30.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniversalFirstOrderDeformationHarrisTaylor
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniversalFirstOrderDeformationHarrisTaylor
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-18T05:34:04.014096+00:00
-- url     : https://prove2.me/theorems/30e66646-bd67-5c03-be62-f312894998d3
-- title:
--   Exists Universal First Order Deformation Harris Taylor
-- statement:
--   Definitions and structural lemmas for Exists Universal First Order Deformation Harris Taylor, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUniversalFirstOrderDeformationHarrisTaylor.lean

import Mathlib
import Definitions.hex_02.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotCompactOfMEqOne
import Definitions.hex_b6.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_InfUniv
import Definitions.hex_71.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumProjSingle
import Definitions.hex_3a.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorObjectMapsComposeCancelStatement
import Definitions.hex_6a.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHarrisTaylorObjectPullbackAlongStatement
import Definitions.hex_51.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorFirstOrderIsoOfSameHodgeFiltrationStatement
import Definitions.hex_38.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorHodgeFiltrationNaturalityStatement
import Definitions.hex_43.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorExistsGluedFirstOrderDeformationStatement
import Definitions.hex_88.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorFirstOrderDeformationsBasisCountStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.UPel.Sm GlobalTheory.Cris GlobalTheory.DeRham


