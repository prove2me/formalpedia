-- Prove2me | solution 1 for GlobalTheory.ProjVar.Var.pn_ofWeight
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-07T18:32:06.56451+00:00
-- url     : https://prove2.me/submissions/63cb709b-4b68-402f-aa19-ff0092cfc147

import Mathlib
import Definitions.hex_52.hex_65.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceComplexPointsOfProjVariety
import Definitions.hex_31.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsClosedImmersionGenericPoint
import Definitions.hex_a9.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_SurjectiveOfComplexPointsLiftOfUniversallyClosed
import Definitions.hex_75.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemEqnSetOmegaCoeff
import Theorems.hex_05.hex_16.Thm_GlobalTheory_ProjVar_Var_ofWeight_h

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
open CategoryTheory AlgebraicGeometry TopologicalSpace Set Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open ReciprocityTheory.L2DbarEstimates (V leviV)
open MeasureTheory
open GlobalTheory.Points GlobalTheory.TopForm GlobalTheory.ChartGlue GlobalTheory.CechPic GlobalTheory.Cartier GlobalTheory.Cartier.CartierDiv GlobalTheory.CxPts
open scoped ContDiff
open GlobalTheory GlobalTheory.ProjVar GlobalTheory.ProjVar.Var
variable {F : Type} [Field F] {Y : Var F} {σ : F →+* ℂ} {Δ Δ' : Y.Dv} {g g' : Y.Fnˣ}
  {y : Y.pts σ} {f f' : Y.FnC σ}
open Met
variable {m : Met Y σ Δ} {m' : Met Y σ Δ'}
namespace GlobalTheory.ProjVar.Var
theorem _root_.solution {L : LB Y.X} {r : L.ι → Y.Fnˣ} (hp : Presents Δ L r) (φ : Weight Y.str σ L)
    {i : L.ι} (hi : y ∈ ptsIn Y.str σ (L.U i)) : pn Y σ Δ (ofWeight Y σ Δ L r hp φ) f y =
      ‖fval (r i) f y‖ ^ 2 * Real.exp (-φ.φ i y) := by
  rw [pn_eq (ptsIn_subset_eqnSet hp i hi), ofWeight_h hp φ hi]
end GlobalTheory.ProjVar.Var
