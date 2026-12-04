-- Prove2me | solution 1 for GlobalTheory.TwistTop.Refines.logNorm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T09:04:42.525361+00:00
-- url     : https://prove2.me/submissions/096fe900-ba23-427d-8861-be231048e47e

import Mathlib
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_85.hex_67.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnderEqGenericPoint
import Theorems.hex_aa.hex_00.Thm_GlobalTheory_Cartier_logNorm_eq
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
open GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.ChartGlue GlobalTheory.ArInt
open GlobalTheory GlobalTheory.TwistTop
variable {k : Type} [CommRing k] {X Y : Scheme.{0}} {p : X ⟶ Sp k}
variable {N L T T' : HermLB p} {π : N.B.ι → L.B.ι} {s s' : (k →+* ℂ) → ℝ}
variable [IsIntegral X] {r : L.B.ι → X.functionFieldˣ}
namespace GlobalTheory.TwistTop
namespace Refines
theorem _root_.solution (h : Refines N L π 0) (hr : IsRatSec L.B r) {σ : k →+* ℂ} {y : CxPts p σ}
    (hy : y ∈ offSupp p σ (L.div hr)) : logNorm (N.φ σ) (fun c => r (π c)) y = logNorm (L.φ σ) r y := by
  have hi := mem_pick N.isLB y
  rw [logNorm_eq (L.φ σ) hr hy (ptsIn_mono (h.le _) hi), Cartier.logNorm, h.φ σ _ y hi, Pi.zero_apply, add_zero]
end Refines
end GlobalTheory.TwistTop
