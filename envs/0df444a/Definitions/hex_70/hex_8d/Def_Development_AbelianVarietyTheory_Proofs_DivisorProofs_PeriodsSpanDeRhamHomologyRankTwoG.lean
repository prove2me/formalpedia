-- Prove2me | Definitions.hex_70.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodsSpanDeRhamHomologyRankTwoG
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodsSpanDeRhamHomologyRankTwoG
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T09:00:47.377611+00:00
-- url     : https://prove2.me/theorems/708d7ce9-8c4f-519c-9e40-4a1ed2bde096
-- title:
--   Periods Span De Rham Homology Rank Two G
-- statement:
--   Definitions and structural lemmas for Periods Span De Rham Homology Rank Two G, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodsSpanDeRhamHomologyRankTwoG.lean

import Mathlib
import Definitions.hex_55.hex_91.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsPeriodHom
import Definitions.hex_67.hex_45.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FstTszeSec
import Definitions.hex_de.hex_63.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatioCover
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_3e.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodMapSpanTopAndFinrankFromCechPeriodsStatement
import Definitions.hex_43.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrystallinePeriodEqCechDeRhamPeriodStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.CechDR GlobalTheory.CechPer GlobalTheory.AnPer
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.PeriodSpan
end GlobalTheory.PeriodSpan


