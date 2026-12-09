-- Prove2me | Definitions.hex_0d.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompleteIsAlgClosedComplexRatVal
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompleteIsAlgClosedComplexRatVal
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-09T17:58:29.245081+00:00
-- url     : https://prove2.me/theorems/0d0bcf04-d03c-502e-afc0-c14b9037d25a
-- title:
--   Exists Complete Is Alg Closed Complex Rat Val
-- statement:
--   Definitions and structural lemmas for Exists Complete Is Alg Closed Complex Rat Val, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCompleteIsAlgClosedComplexRatVal.lean

import Mathlib
import Definitions.hex_95.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KeyPBIff
import Definitions.hex_46.hex_45.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsAbsoluteValueOfIsDiscreteValuationRing
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_06.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffTopMonEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory GlobalTheory.LieHt GlobalTheory.Cartier GlobalTheory.ThetaOnto GlobalTheory.MBModel GlobalTheory.KeyCl GlobalTheory.Ex GlobalTheory.MBLow GlobalTheory.SecJet
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
namespace GlobalTheory.RatNorm
open Cardinal IsLocalRing
def RatPow (r t : ℝ) : Prop := t = 0 ∨ ∃ q : ℚ, t = r ^ (q : ℝ)
end GlobalTheory.RatNorm
namespace GlobalTheory.MBLow
open Cardinal IsLocalRing GlobalTheory.RatNorm ReciprocityTheory.ChartRestriction.G.DVR
end GlobalTheory.MBLow


