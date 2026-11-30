-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ModelChangeGen_proof_75c983ebcaee
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:43:11.835376+00:00
-- url     : https://prove2.me/submissions/405d2a45-122f-4b3c-b72d-e7304b052757

import Mathlib
import Definitions.hex_38.hex_37.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_OneMemSecOverZero
import Definitions.hex_dd.hex_6e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsExtraMore
import Definitions.hex_5f.hex_9a.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ChartRingOverOneBlockComp
import Definitions.hex_8d.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_MemChartOfMemSecOver
import Theorems.hex_bb.hex_9b.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ModelChangeGen_gen_of_gen_08c87dfce971
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_71.hex_47.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inl_cf800eeefdc0
import Theorems.hex_df.hex_31.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inr_5752766cb86f
import Theorems.hex_9a.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inl_e5151bbcbb99
import Theorems.hex_be.hex_39.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inr_05307116a180
import Theorems.hex_d2.hex_dc.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inl_a98b1bd84bb6
import Theorems.hex_6e.hex_2e.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inr_d374066e8f0f
import Theorems.hex_3e.hex_9f.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_modelPts_eq_of_base_b272ab9e4841
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inl_cf800eeefdc0
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inr_5752766cb86f
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inl_e5151bbcbb99
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inr_05307116a180
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inl_a98b1bd84bb6
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inr_d374066e8f0f



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver secOver GeneratesOver)
open ModelChangeGen
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
namespace ModelChangeGen
theorem _root_.solution (hT : ModelTwistGenerated.Statement) : ModelChangeGen.Statement := by
  intro F _ Ω _ _ N K _ _ ι _ y k₀ e K' _ _ ι' _ y' k₀' e' hy hy' hx β β' hs n h hh
  have hpts := modelPts_eq_of_base F y k₀ e y' k₀' e' hy hy' hx
  have h0 : secOver F y β = secOver F y' β' := by simpa using hs 0
  have hh' : ∀ j, h j ∈ secOver F y' β' := fun j => h0 ▸ hh j
  obtain ⟨c₀, hc₀⟩ := hT F K ι Ω y k₀ inferInstance hy β
  obtain ⟨c₀', hc₀'⟩ := hT F K' ι' Ω y' k₀' inferInstance hy' β'
  have hm := hc₀ (c₀.toNat : ℕ) (Int.self_le_toNat c₀)
  have hm' := hc₀' (c₀'.toNat : ℕ) (Int.self_le_toNat c₀')
  constructor
  · exact gen_of_gen (e := e) (e' := e') hpts.ge hx c₀'.toNat (hs _).ge hm' hh hh'
  · exact gen_of_gen (e := e') (e' := e) hpts.le hx.symm c₀.toNat (hs _).le hm hh' hh
end ModelChangeGen
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
