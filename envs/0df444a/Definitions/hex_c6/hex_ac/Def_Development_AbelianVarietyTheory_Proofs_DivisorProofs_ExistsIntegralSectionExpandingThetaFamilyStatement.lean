-- Prove2me | Definitions.hex_c6.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralSectionExpandingThetaFamilyStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralSectionExpandingThetaFamilyStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T13:35:08.029038+00:00
-- url     : https://prove2.me/theorems/c6ac1cdc-29fb-535e-8b26-5336f6f0962e
-- title:
--   Exists Integral Section Expanding Theta Family Statement
-- statement:
--   Definitions and structural lemmas for Exists Integral Section Expanding Theta Family Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIntegralSectionExpandingThetaFamilyStatement.lean

import Mathlib
import Definitions.hex_a9.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralSectionExpandingThetaFamily
import Definitions.hex_8f.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LabExt
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_08.hex_aa.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_SeriesFrame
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


