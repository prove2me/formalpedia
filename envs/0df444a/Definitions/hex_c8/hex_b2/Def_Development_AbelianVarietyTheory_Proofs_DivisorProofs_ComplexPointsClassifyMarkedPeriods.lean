-- Prove2me | Definitions.hex_c8.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexPointsClassifyMarkedPeriods
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexPointsClassifyMarkedPeriods
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T21:23:31.534398+00:00
-- url     : https://prove2.me/theorems/c8b24579-520d-5ba7-9e5a-38ac6a811944
-- title:
--   Complex Points Classify Marked Periods
-- statement:
--   Definitions and structural lemmas for Complex Points Classify Marked Periods, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ComplexPointsClassifyMarkedPeriods.lean

import Mathlib
import Definitions.hex_73.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_Uniformised
import Definitions.hex_73.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorRelDimAndDiagonalIsLineBundleStatement
import Definitions.hex_da.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHarrisTaylorModuliObjectPullbackStatement
import Definitions.hex_a6.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsComplexUniformisationHarrisTaylorStatement
import Definitions.hex_ee.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHarrisTaylorObjectOfPeriodStatement
import Definitions.hex_e4.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptyModuliMapOfMarkedPeriodIsometryStatement
import Definitions.hex_d3.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorObjectPullbackCompDiagonalBundleStatement
import Definitions.hex_2b.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisationAtCorrespondOfCartesianStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.PELU
open scoped Matrix
open GlobalTheory.UPel.HT
namespace GlobalTheory.UPel.HT
end GlobalTheory.UPel.HT


