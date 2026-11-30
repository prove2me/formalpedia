-- Prove2me | Definitions.hex_fb.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodComparisonOfGaussManinPeriods
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodComparisonOfGaussManinPeriods
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T01:28:09.097435+00:00
-- url     : https://prove2.me/theorems/fb45b45b-4d82-574f-8c4e-ee6ca5e3e8ee
-- title:
--   Period Comparison Of Gauss Manin Periods
-- statement:
--   Definitions and structural lemmas for Period Comparison Of Gauss Manin Periods, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodComparisonOfGaussManinPeriods.lean

import Mathlib
import Definitions.hex_32.hex_dc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PeriodComparison_70ce16d2ffafd38f
import Definitions.hex_4a.hex_61.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GaussManinPeriods_87e8c78d9b49c53c
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.PeriodFamily
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.PeriodFamily
end GlobalTheory.PeriodFamily


