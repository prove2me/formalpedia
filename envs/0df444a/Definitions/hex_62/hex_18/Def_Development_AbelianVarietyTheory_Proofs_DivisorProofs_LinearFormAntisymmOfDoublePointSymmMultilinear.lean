-- Prove2me | Definitions.hex_62.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearFormAntisymmOfDoublePointSymmMultilinear
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearFormAntisymmOfDoublePointSymmMultilinear
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T12:28:28.677304+00:00
-- url     : https://prove2.me/theorems/6218211c-9af5-57c6-a961-016dab055862
-- title:
--   Linear Form Antisymm Of Double Point Symm Multilinear
-- statement:
--   Definitions and structural lemmas for Linear Form Antisymm Of Double Point Symm Multilinear, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LinearFormAntisymmOfDoublePointSymmMultilinear.lean

import Mathlib
import Definitions.hex_73.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsDominantOfSection
import Theorems.hex_a4.hex_df.Thm_GlobalTheory_IsGradedMap_sum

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
namespace GlobalTheory.FlagPush.MultiLevel
noncomputable def lin {κ : Type} (l : κ →₀ ℤ) : MvPolynomial κ ℝ := l.sum fun x z => C (z : ℝ) * X x
end GlobalTheory.FlagPush.MultiLevel


