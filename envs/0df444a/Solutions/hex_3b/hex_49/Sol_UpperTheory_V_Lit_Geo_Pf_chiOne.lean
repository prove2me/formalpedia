-- Prove2me | solution 1 for UpperTheory.V.Lit.Geo.Pf.chiOne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-19T00:56:11.434099+00:00
-- url     : https://prove2.me/submissions/514a97de-ad77-42f8-91f4-20f93f6e91ca

import Definitions.hex_64.hex_47.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_LieGeometryGrowth_PairDefs
import Definitions.hex_75.hex_83.Def_GroundTheory_GlobalFields_IdeleGroups_NormOneCompact
import Definitions.hex_02.hex_bb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_LieGeometryGrowth_PfChiOne
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_79.hex_d3.Thm_GlobalTheory_FrobInj_pow_mem
import Theorems.hex_a1.hex_66.Thm_GlobalTheory_JHMult_Step_not_le
import Theorems.hex_b9.hex_f6.Thm_GlobalTheory_LFun_Converges_ne_zero
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_55.hex_b0.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_comp
import Theorems.hex_9a.hex_48.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_comp
import Theorems.hex_a5.hex_9a.Thm_GroundTheory_Automorphic_Sobolev_OpBound_comp
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open UpperTheory.V.Lit.Geo
open NumberField Formalism.L2.Host GroundTheory.Global in

private theorem norm_of_normOne {E : Type} [Field E] [NumberField E] (χ : HChar E) {y : IdeleGroup E}
    (hy : y ∈ IdeleGroup.normOneSubgroup E) : ‖((χ.1 y : ℂˣ) : ℂ)‖ = 1 := by
  obtain ⟨D, hD, -, hxD⟩ := IdeleGroup.exists_isCompact_normOneSubgroup E
  have hc : Continuous fun z : IdeleGroup E => ((χ.1 z : ℂˣ) : ℂ) := Units.continuous_val.comp χ.2.1
  obtain ⟨M, hM⟩ := hD.exists_bound_of_continuousOn hc.continuousOn
  have hb : ∀ z ∈ IdeleGroup.normOneSubgroup E, ‖((χ.1 z : ℂˣ) : ℂ)‖ ≤ M := fun z hz => by
    obtain ⟨k, hk⟩ := hxD z hz
    have h := hM _ hk
    have h1 : χ.1 (IdeleGroup.diagonal E k) = 1 := χ.2.2 k
    have h2 : χ.1 (IdeleGroup.diagonal E k * z) = χ.1 z :=
      (map_mul χ.1 _ _).trans (by rw [h1, one_mul])
    rwa [h2] at h
  have hle : ∀ z ∈ IdeleGroup.normOneSubgroup E, ‖((χ.1 z : ℂˣ) : ℂ)‖ ≤ 1 := fun z hz => by
    by_contra h
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt M (not_le.1 h)
    have h3 := hb _ (pow_mem hz n)
    have h4 : χ.1 (z ^ n) = χ.1 z ^ n := map_pow χ.1 z n
    rw [h4, Units.val_pow_eq_pow_val, norm_pow] at h3
    exact (not_le.2 hn) h3
  have h5 := hle _ (inv_mem hy)
  have h6 : χ.1 y⁻¹ = (χ.1 y)⁻¹ := map_inv χ.1 y
  rw [h6, Units.val_inv_eq_inv_val, norm_inv, inv_le_one₀ (norm_pos_iff.2 (Units.ne_zero _))] at h5
  exact le_antisymm (hle _ hy) h5
end

set_option autoImplicit false
open UpperTheory.V.Lit.Geo
namespace UpperTheory.V.Lit.Geo.Pf
theorem _root_.solution :
    UpperTheory.V.Lit.Geo.Pf.ChiOne := by
  intro E _ _ _ a χ s _ g
  exact norm_of_normOne χ g.2
end UpperTheory.V.Lit.Geo.Pf
