-- Prove2me | solution 1 for GlobalTheory.SnMass.ProdQuot.exists_cutoff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T04:27:10.818134+00:00
-- url     : https://prove2.me/submissions/5976dab7-eb40-42c9-8228-4b303f3214fe

import Mathlib
import Definitions.hex_e7.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsMeasurableLintegralCosetEqOneClosedSubgrou
import Definitions.hex_a9.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LintegralFintypeProd
import Definitions.hex_55.hex_50.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsHaarMeasureOfSigmaFinite
import Theorems.hex_7d.hex_45.Thm_GlobalTheory_SnMass_ProdQuot_isHaarMeasure_of_sigmaFinite
import Theorems.hex_5e.hex_81.Thm_GlobalTheory_exists_measurable_lintegral_coset_eq_one
import Theorems.hex_fb.hex_fe.Thm_Reformulated_AutPerF_AcrisZero_map_map
import Theorems.hex_80.hex_66.Thm_Reformulated_AutPerF_Acris_map_map
import Theorems.hex_05.hex_9b.Thm_Reformulated_AutPerF_AinfInv_map_map
import Theorems.hex_8e.hex_96.Thm_Reformulated_AutPerF_Ainf_map_map
import Theorems.hex_0e.hex_c4.Thm_Reformulated_AutPerF_BcrisPlus_map_map
import Theorems.hex_79.hex_f6.Thm_Reformulated_AutPerF_Bcris_map_map
import Theorems.hex_fb.hex_8f.Thm_Reformulated_AutPerF_BdR_map_map
import Theorems.hex_93.hex_55.Thm_Reformulated_AutPerF_Bst_map_map
import Theorems.hex_3c.hex_9b.Thm_Reformulated_AutPerF_PFlat_map_map
import Theorems.hex_82.hex_bd.Thm_Reformulated_AutPerF_Tilt_map_map
import Theorems.hex_d8.hex_d6.Thm_Reformulated_AutPerF_tateModule_map_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped ENNReal NNReal
noncomputable section
open GlobalTheory GlobalTheory.SnMass GlobalTheory.SnMass.ProdQuot
namespace GlobalTheory.SnMass.ProdQuot
theorem _root_.solution {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] (R : Subgroup G) (μ : Measure G)
    [SigmaFinite μ] (hR : IsClosed (R : Set G)) (h0 : μ ≠ 0) (hc : μ (R : Set G)ᶜ = 0)
    (hi : ∀ s ∈ R, μ.map (fun x => s * x) = μ ∧ μ.map (fun x => x * s) = μ) :
    ∃ b : G → ℝ≥0, Measurable b ∧ ∀ g, ∫⁻ s, (b (s * g) : ℝ≥0∞) ∂μ = 1 := by
  have hce : Topology.IsClosedEmbedding R.subtype := hR.isClosedEmbedding_subtypeVal
  have hφ : MeasurableEmbedding R.subtype := hce.measurableEmbedding
  haveI : LocallyCompactSpace R := hce.locallyCompactSpace
  haveI : SecondCountableTopology R := hce.isEmbedding.secondCountableTopology
  have h2 : (μ.comap R.subtype).map R.subtype = μ := by
    rw [hφ.map_comap]
    refine Measure.restrict_eq_self_of_ae_mem ?_
    have : Set.range R.subtype = (R : Set G) := Subtype.range_coe
    rw [this]
    exact hc
  set ν : Measure R := μ.comap R.subtype with hν
  haveI : SigmaFinite ν := SigmaFinite.of_map _ hφ.measurable.aemeasurable (by rwa [h2])
  haveI : ν.IsMulLeftInvariant := ⟨fun g => by
    apply hφ.map_injective
    have hm : Measurable fun x : G => (g : G) * x := measurable_const_mul _
    rw [Measure.map_map hφ.measurable (measurable_const_mul g), h2]
    conv_rhs => rw [← (hi g g.2).1, ← h2, Measure.map_map hm hφ.measurable]
    rfl⟩
  haveI : ν.IsMulRightInvariant := ⟨fun g => by
    apply hφ.map_injective
    have hm : Measurable fun x : G => x * (g : G) := measurable_mul_const _
    rw [Measure.map_map hφ.measurable (measurable_mul_const g), h2]
    conv_rhs => rw [← (hi g g.2).2, ← h2, Measure.map_map hm hφ.measurable]
    rfl⟩
  haveI : ν.IsHaarMeasure := isHaarMeasure_of_sigmaFinite ν fun h => h0 (by rw [← h2, h, Measure.map_zero])
  obtain ⟨b, hb, h1⟩ := GlobalTheory.exists_measurable_lintegral_coset_eq_one G R ν R.subtype hce
  refine ⟨fun x => (b x).toNNReal, hb.ennreal_toNNReal, fun g => ?_⟩
  have hm : Measurable fun s => b (s * g) := hb.comp (measurable_mul_const g)
  have h3 : ∫⁻ s, b (s * g) ∂μ = 1 := by
    rw [← h2, hφ.lintegral_map]
    exact h1 g
  rw [← h3]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_lt_top hm (by rw [h3]; exact ENNReal.one_ne_top)] with s hs
  exact ENNReal.coe_toNNReal hs.ne
end GlobalTheory.SnMass.ProdQuot
