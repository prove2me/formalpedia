-- Prove2me | Definitions.hex_07.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntersectionNumberPullbackDimSuccDivisorsEqZero
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntersectionNumberPullbackDimSuccDivisorsEqZero
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-10T12:42:45.922501+00:00
-- url     : https://prove2.me/theorems/070c64c4-2453-531d-8f50-3f54d6efde09
-- title:
--   Intersection Number Pullback Dim Succ Divisors Eq Zero
-- statement:
--   Definitions and structural lemmas for Intersection Number Pullback Dim Succ Divisors Eq Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntersectionNumberPullbackDimSuccDivisorsEqZero.lean

import Mathlib
import Definitions.hex_73.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsDominantOfSection
import Definitions.hex_2f.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntersectionNumberZeroSmallImage
import Definitions.hex_b3.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechPicardPullbackCartierDivisorBundleEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ZH GlobalTheory.CechPic GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.FlagBundle GlobalTheory.GoodMetric GlobalTheory.FlagPush
open Classical
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.FlagPush
end GlobalTheory.FlagPush


