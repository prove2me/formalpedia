-- Prove2me | solution 1 for GlobalTheory.HermLB.Isometric.chernIntegrableOn_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T09:43:39.078834+00:00
-- url     : https://prove2.me/submissions/5b4840ad-bd8f-4caa-9700-a03a35eae138

import Mathlib
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_ab.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NontrivialIsomClassInt
import Theorems.hex_2a.hex_a2.Thm_GlobalTheory_HermLB_Isometric_chernPart_eq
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
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ArInt GlobalTheory.Cartier GlobalTheory.CxPts GlobalTheory.CechPic GlobalTheory.Points GlobalTheory.ChartGlue
open GlobalTheory
variable {k : Type} [CommRing k] {X Y : Scheme.{0}} {p : X ⟶ Sp k} {q : Y ⟶ Sp k} {σ : k →+* ℂ}
open GlobalTheory.HermLB
variable {L M : HermLB p} {D : ℕ}
namespace GlobalTheory.HermLB
namespace Isometric
theorem _root_.solution (h : L.Isometric M) (σ : k →+* ℂ) (D : ℕ) :
    (L.φ σ).ChernIntegrableOn D = (M.φ σ).ChernIntegrableOn D := by
  funext S f
  rw [Weight.ChernIntegrableOn, Weight.ChernIntegrableOn, h.chernPart_eq, h.chernPart_eq]
end Isometric
end GlobalTheory.HermLB
