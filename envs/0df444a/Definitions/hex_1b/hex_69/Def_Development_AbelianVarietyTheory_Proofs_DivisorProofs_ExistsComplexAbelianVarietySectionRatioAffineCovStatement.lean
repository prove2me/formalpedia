-- Prove2me | Definitions.hex_1b.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsComplexAbelianVarietySectionRatioAffineCovStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsComplexAbelianVarietySectionRatioAffineCovStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T22:42:01.772061+00:00
-- url     : https://prove2.me/theorems/1b69636f-377c-566b-8a7e-c341c260ba5f
-- title:
--   Exists Complex Abelian Variety Section Ratio Affine Cov Statement
-- statement:
--   Definitions and structural lemmas for Exists Complex Abelian Variety Section Ratio Affine Cov Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsComplexAbelianVarietySectionRatioAffineCovStatement.lean

import Mathlib
import Definitions.hex_40.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsComplexAbelianVarietySectionRatioAffineCov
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


