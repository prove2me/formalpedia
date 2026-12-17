-- Prove2me | Definitions.hex_b2.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GradedFirstChernSumIndep
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_GradedFirstChernSumIndep
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T09:36:25.069487+00:00
-- url     : https://prove2.me/theorems/b249e41d-14dd-5b05-80df-e121a6f31432
-- title:
--   Graded First Chern Sum Indep
-- statement:
--   Definitions and structural lemmas for Graded First Chern Sum Indep, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GradedFirstChernSumIndep.lean

import Mathlib
import Definitions.hex_ea.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineSCShortExact
import Definitions.hex_68.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankTwoGradedDeterminantIsometric
import Definitions.hex_ab.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstChernTensorAddStatement
import Definitions.hex_96.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstChernIsometricEqStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MvPolynomial MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ArInt GlobalTheory.CxForm GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.Cartier GlobalTheory.CovTest GlobalTheory.CovTest.SwapLine GlobalTheory.LineForm
open scoped Classical
namespace GlobalTheory
end GlobalTheory


