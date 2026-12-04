-- Prove2me | solution 1 for GlobalTheory.HSNef.genAt_shiftA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T20:19:57.546499+00:00
-- url     : https://prove2.me/submissions/3a747278-50c0-44e0-995e-092476112d06

import Mathlib
import Definitions.hex_2f.hex_a2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SmallFam
import Definitions.hex_10.hex_a2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SmallSecTensTriv_0eb743cfefdcebfb
import Definitions.hex_dd.hex_e0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsAlgClosedBaseChange_f3cff642965d7767
import Definitions.hex_da.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShiftSecondBundleNormPairNormBallGeneration
import Theorems.hex_34.hex_c5.Thm_GlobalTheory_HSNef_shiftA_nu
import Theorems.hex_da.hex_90.Thm_GlobalTheory_HSNef_shiftA_H
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e7.hex_d0.Thm_P2M_UpperTheory_Reformulated_B_Qe3b_measurePreserving_swapPi__572dad87e320


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ArInt GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.VolBr GlobalTheory.HSNef
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HSNef
variable {k : Type} [CommRing k] {X : Scheme.{0}} [IsIntegral X] {p : X ⟶ Sp k}
namespace GlobalTheory.HSNef
theorem _root_.solution (P : Pair p) (u : ℝ) (c : ℕ) (h : GenAt P c) : GenAt (shiftA P u) c := by
  obtain ⟨n, v, hv, hg⟩ := h
  refine ⟨n, v, fun i => by rw [shiftA_H]; exact hv i, fun σ y => ?_⟩
  obtain ⟨i, hi⟩ := hg σ y
  exact ⟨i, by rw [shiftA_nu]; exact mul_ne_zero hi (Real.exp_pos _).ne'⟩
end GlobalTheory.HSNef
