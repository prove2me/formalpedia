-- Prove2me | solution 1 for GlobalTheory.ArithHeightModel.not_isArithVar_zmod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T08:50:22.086268+00:00
-- url     : https://prove2.me/submissions/56446966-e6cf-4ff0-bbc7-f223947854f2

import Mathlib
import Definitions.hex_31.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsClosedImmersionGenericPoint
import Definitions.hex_aa.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_VolumeBallOne
import Definitions.hex_95.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemSmallSecTrivShift
import Theorems.hex_dd.hex_5a.Thm_GlobalTheory_IsArithVar_charZero_base
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9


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
open CategoryTheory AlgebraicGeometry TopologicalSpace Set Filter Topology MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open ReciprocityTheory.L2DbarEstimates (V cHess leviV wd wdb bas)
open GlobalTheory.Points GlobalTheory.ChartGlue GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.Cartier
open scoped ContDiff ENNReal
open GlobalTheory GlobalTheory.ArithHeightModel
variable {k : Type} [CommRing k] {σ : k →+* ℂ} {D : ℕ}
namespace GlobalTheory.ArithHeightModel
theorem _root_.solution (n : ℕ) [NeZero n] {X : Scheme.{0}} (p : X ⟶ Sp (ZMod n)) (D : ℕ) :
    ¬ IsArithVar p D := fun h =>
  have := h.charZero_base
  NeZero.ne n (Nat.cast_eq_zero.1 (ZMod.natCast_self n))
end GlobalTheory.ArithHeightModel
