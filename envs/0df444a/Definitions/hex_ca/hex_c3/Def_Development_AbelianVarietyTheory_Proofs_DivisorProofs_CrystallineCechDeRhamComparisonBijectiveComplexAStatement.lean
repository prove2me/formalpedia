-- Prove2me | Definitions.hex_ca.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrystallineCechDeRhamComparisonBijectiveComplexAStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrystallineCechDeRhamComparisonBijectiveComplexAStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T04:59:38.794631+00:00
-- url     : https://prove2.me/theorems/cac3d1a5-47ed-5b3c-aa2f-d60f91bdc13a
-- title:
--   Crystalline Cech De Rham Comparison Bijective Complex AStatement
-- statement:
--   Definitions and structural lemmas for Crystalline Cech De Rham Comparison Bijective Complex AStatement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CrystallineCechDeRhamComparisonBijectiveComplexAStatement.lean

import Mathlib
import Definitions.hex_88.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrystallineCechDeRhamComparisonBijectiveComplexA
import Definitions.hex_de.hex_63.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatioCover
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.CechDR GlobalTheory.CechPer
attribute [local instance] Over.cartesianMonoidalCategory


