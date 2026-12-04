-- Prove2me | solution 1 for GlobalTheory.ProjVar.Var.exists_open_regC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T12:42:03.488192+00:00
-- url     : https://prove2.me/submissions/66605563-af74-4ad4-be6d-e918afb2a6e4

import Mathlib
import Definitions.hex_73.hex_05.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemRiemannRochSpaceIffRegularAtEverywhere
import Definitions.hex_82.hex_28.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecondCountableTopologyOfIsProjOver
import Definitions.hex_52.hex_65.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceComplexPointsOfProjVariety
import Theorems.hex_76.hex_12.Thm_GlobalTheory_ProjVar_CxExt_induction
import Theorems.hex_c6.hex_05.Thm_GlobalTheory_ProjVar_Var_mem_ptsIn_iff
import Theorems.hex_e3.hex_d7.Thm_GlobalTheory_ProjVar_Var_HasVal_add
import Theorems.hex_39.hex_b7.Thm_GlobalTheory_ProjVar_Var_HasVal_smul
import Theorems.hex_be.hex_2d.Thm_GlobalTheory_ProjVar_Var_hasVal_cx_fnOf
import Theorems.hex_16.hex_a5.Thm_GlobalTheory_Adelic_projSys_gen_mem
import Theorems.hex_03.hex_70.Thm_GlobalTheory_Cartier_IsDivOfForm_smul
import Theorems.hex_ae.hex_70.Thm_GlobalTheory_Cartier_regAt_genericPoint
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_da.hex_97.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_smul
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_86.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_smul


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
variable {Y σ}
variable {y : Y.pts σ} {f f' : Y.FnC σ} {c c' : ℂ}
namespace GlobalTheory.ProjVar.Var
theorem _root_.solution (f : Y.FnC σ) :
    ∃ U : Y.X.Opens, genericPoint Y.X ∈ U ∧ ptsIn Y.str σ U ⊆ regSet f := by
  refine CxExt.induction f (fun c g => ?_) (fun f₁ f₂ h₁ h₂ => ?_)
  · obtain ⟨U, hU, a, rfl⟩ := (regAt_genericPoint g).exists_fnOf
    refine ⟨U, hU, fun z hz => ?_⟩
    exact ⟨_, (hasVal_cx_fnOf (Var.mem_ptsIn_iff.mp hz) (gen_mem hU) a).smul c⟩
  · obtain ⟨U₁, hU₁, s₁⟩ := h₁
    obtain ⟨U₂, hU₂, s₂⟩ := h₂
    refine ⟨U₁ ⊓ U₂, ⟨hU₁, hU₂⟩, fun z hz => ?_⟩
    have hz' := Var.mem_ptsIn_iff.mp hz
    obtain ⟨c₁, e₁⟩ := s₁ (Var.mem_ptsIn_iff.mpr hz'.1)
    obtain ⟨c₂, e₂⟩ := s₂ (Var.mem_ptsIn_iff.mpr hz'.2)
    exact ⟨_, e₁.add e₂⟩
end GlobalTheory.ProjVar.Var
