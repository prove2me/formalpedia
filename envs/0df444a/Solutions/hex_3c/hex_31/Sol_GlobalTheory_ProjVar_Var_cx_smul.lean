-- Prove2me | solution 1 for GlobalTheory.ProjVar.Var.cx_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T09:20:13.774559+00:00
-- url     : https://prove2.me/submissions/79c258b8-0845-4168-8c3f-1d52cb3dfb35

import Mathlib
import Definitions.hex_73.hex_05.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemRiemannRochSpaceIffRegularAtEverywhere
import Definitions.hex_82.hex_28.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecondCountableTopologyOfIsProjOver
import Definitions.hex_52.hex_65.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceComplexPointsOfProjVariety
import Theorems.hex_6f.hex_1b.Thm_GlobalTheory_ProjVar_CxExt_of_smul
import Theorems.hex_e4.hex_c2.Thm_GlobalTheory_SecC_of_smul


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
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.Points GlobalTheory.TopForm GlobalTheory.ChartGlue GlobalTheory.CechPic GlobalTheory.Cartier GlobalTheory.Cartier.CartierDiv GlobalTheory.CxPts
open scoped TensorProduct
open GlobalTheory GlobalTheory.ProjVar
variable {F : Type} [Field F]
open GlobalTheory.ProjVar.Var
variable (Y : Var F) (σ : F →+* ℂ)
namespace GlobalTheory.ProjVar.Var
theorem _root_.solution (a : F) (f : Y.Fn) : Y.cx σ (a • f) = σ a • Y.cx σ f :=
  CxExt.of_smul σ a f
end GlobalTheory.ProjVar.Var
