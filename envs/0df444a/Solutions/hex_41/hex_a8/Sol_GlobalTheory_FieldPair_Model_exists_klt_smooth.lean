-- Prove2me | solution 1 for GlobalTheory.FieldPair.Model.exists_klt_smooth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T20:24:02.943068+00:00
-- url     : https://prove2.me/submissions/12b7dea9-d1cc-4c24-b5a7-697e22adcaba

import Mathlib
import Definitions.hex_10.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLocModelIsPrimeOf
import Definitions.hex_89.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocModelLocRingAndExistsTrBasis
import Definitions.hex_a3.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsPlacePlane
import Theorems.hex_95.hex_2b.Thm_GlobalTheory_FieldPair_isLocModel_locRing
import Theorems.hex_7a.hex_da.Thm_GlobalTheory_FieldPair_kltAt_iff_exists_klt
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_0b.hex_ba.Thm_ReciprocityTheory_L2DbarEstimates_Holo_smooth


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
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory.Cartier GlobalTheory.TopForm GlobalTheory.Discrepancy
open GlobalTheory GlobalTheory.FieldPair GlobalTheory.FieldPair.Model
variable {k K : Type} [Field k] [Field K] {c : k →+* K} {n : ℕ}
variable {X : Scheme.{0}} [IsIntegral X] {p : X ⟶ Sp k}
namespace GlobalTheory.FieldPair.Model
theorem _root_.solution [PerfectField k] [SmoothOfRelativeDimension n p]
    (hn : topologicalKrullDim X = n) (x : X) :
    IsLocModel (Cartier.constFn p) (locRing x) ∧
      ∃ η φ, Klt (Cartier.constFn p) n (locRing x) η φ := by
  haveI := SmoothOfRelativeDimension.smooth n p
  obtain ⟨η, m, g, -, -, h⟩ := (kltAt_iff_exists_klt (p := p) (n := n) 0 x).1
    (kltAt_zero_of_smooth hn x)
  exact ⟨isLocModel_locRing x, η, _, h⟩
end GlobalTheory.FieldPair.Model
