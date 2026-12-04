-- Prove2me | solution 1 for GlobalTheory.ProjVar.Var.RegC.exists_nhds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T15:52:42.425987+00:00
-- url     : https://prove2.me/submissions/c079aae3-8669-44f4-a218-cca86a6b9d76

import Mathlib
import Definitions.hex_73.hex_05.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemRiemannRochSpaceIffRegularAtEverywhere
import Definitions.hex_82.hex_28.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecondCountableTopologyOfIsProjOver
import Definitions.hex_52.hex_65.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceComplexPointsOfProjVariety
import Theorems.hex_c6.hex_05.Thm_GlobalTheory_ProjVar_Var_mem_ptsIn_iff
import Theorems.hex_60.hex_71.Thm_GlobalTheory_ProjVar_Var_germIncl_injective
import Theorems.hex_bd.hex_0a.Thm_GlobalTheory_ProjVar_Var_HasVal_val_eq
import Theorems.hex_d7.hex_3f.Thm_GlobalTheory_ProjVar_Var_HasVal_mul
import Theorems.hex_a9.hex_f6.Thm_GlobalTheory_ProjVar_Var_exists_spread
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_70.hex_f0.Thm_GlobalTheory_Chow_IsBlockHomogeneous_mul
import Theorems.hex_a5.hex_d8.Thm_GlobalTheory_CxPts_isOpen_ptsIn
import Theorems.hex_7e.hex_f2.Thm_GlobalTheory_DiffVanish_mono
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono
import Theorems.hex_be.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_mono
import Theorems.hex_f5.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_mono
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr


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
namespace RegC
theorem _root_.solution (h : RegC y f) : ∃ N : Set (Y.pts σ), IsOpen N ∧ y ∈ N ∧
    N ⊆ regSet f ∧ (Y.an σ).HoloOn N fun z => val z f := by
  obtain ⟨c, a, b, hb, hab, -⟩ := h
  obtain ⟨U, A, hU, hA, eA⟩ := exists_spread a
  obtain ⟨V, B, hV, hB, eB⟩ := exists_spread b
  have key : ∀ z, z ∈ ptsIn Y.str σ U → z ∈ ptsIn Y.str σ V → B z ≠ 0 →
      HasVal z f (A z / B z) := by
    intro z zU zV hz
    obtain ⟨a', ha', ha''⟩ := eA z zU
    obtain ⟨b', hb', hb''⟩ := eB z zV
    refine ⟨a', b', by rw [hb'']; exact hz, ?_, ?_⟩
    · rw [ha', hb']; exact hab
    · rw [ha'', hb'']; field_simp
  have yV : y ∈ ptsIn Y.str σ V := Var.mem_ptsIn_iff.mpr hV
  have hBy : B y ≠ 0 := by
    obtain ⟨b', hb', hb''⟩ := eB y yV
    have e : b' = b := germIncl_injective y hb'
    rw [← hb'', e]; exact hb
  refine ⟨ptsIn Y.str σ U ∩ (ptsIn Y.str σ V ∩ B ⁻¹' {0}ᶜ),
    (isOpen_ptsIn U).inter ((hB.continuousOn (isOpen_ptsIn V)).isOpen_inter_preimage
      (isOpen_ptsIn V) isOpen_compl_singleton),
    ⟨Var.mem_ptsIn_iff.mpr hU, yV, hBy⟩, fun z hz => ⟨_, key z hz.1 hz.2.1 hz.2.2⟩, ?_⟩
  refine ((hA.mono fun z hz => hz.1).mul ((hB.mono fun z hz => hz.2.1).inv
    fun z hz => hz.2.2)).congr ?_
  intro z hz
  rw [(key z hz.1 hz.2.1 hz.2.2).val_eq, div_eq_mul_inv]
end RegC
end GlobalTheory.ProjVar.Var
