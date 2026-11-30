-- Prove2me | solution 1 for Formalism.L2.SG.Pf.haarOnSet_isHaar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T12:03:04.945225+00:00
-- url     : https://prove2.me/submissions/5bc41e77-e62e-4dc3-b752-1c1dfc2bca4f

import Mathlib
import Definitions.hex_51.hex_fa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_HidaSetting
import Definitions.hex_4c.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_PoincareInHH
import Definitions.hex_fb.hex_c0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_HaarOn
import Theorems.hex_5e.hex_ed.Thm_Formalism_L2_SG_Pf_map_comap_subgroup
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
noncomputable section
open MeasureTheory Measure Topology
open scoped ENNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
namespace Formalism.L2.SG.Pf
theorem _root_.solution (H : Subgroup G) (hH : IsClosed (H : Set G)) (μ : Measure G) (hσ : SigmaFinite μ)
    (h0 : μ ≠ 0) (hc : μ (H : Set G)ᶜ = 0) (hinv : ∀ s ∈ H, μ.map (fun x => s * x) = μ) :
    (μ.comap ((↑) : H → G)).IsHaarMeasure ∧ (∀ K : Set G, IsCompact K → μ K < ⊤) ∧
      ∀ U : Set G, IsOpen U → (U ∩ (H : Set G)).Nonempty → 0 < μ U := by
  have he : MeasurableEmbedding ((↑) : H → G) := MeasurableEmbedding.subtype_coe hH.measurableSet
  have hmap : (μ.comap ((↑) : H → G)).map ((↑) : H → G) = μ := map_comap_subgroup H hH μ hc
  have hce : Topology.IsClosedEmbedding ((↑) : H → G) := by
    first
      | exact hH.isClosedEmbedding_subtypeVal
      | exact hH.closedEmbedding_subtype_val
  haveI : LocallyCompactSpace H := hce.locallyCompactSpace
  haveI : SigmaFinite (μ.comap ((↑) : H → G)) := by
    refine SigmaFinite.of_map _ he.measurable.aemeasurable ?_
    rw [hmap]
    exact hσ
  haveI : IsMulLeftInvariant (μ.comap ((↑) : H → G)) := by
    constructor
    intro g
    have hm1 : Measurable (fun x : H => g * x) := measurable_const_mul g
    have hm2 : Measurable (fun x : G => (g : G) * x) := measurable_const_mul (g : G)
    have key : ((μ.comap ((↑) : H → G)).map (fun x : H => g * x)).map ((↑) : H → G) = μ := by
      rw [Measure.map_map he.measurable hm1]
      have hcomp : ((↑) : H → G) ∘ (fun x : H => g * x) = (fun x : G => (g : G) * x) ∘ ((↑) : H → G) := rfl
      rw [hcomp, ← Measure.map_map hm2 he.measurable, hmap]
      exact hinv g g.2
    rw [← he.comap_map ((μ.comap ((↑) : H → G)).map (fun x : H => g * x)), key]
  obtain ⟨K, hK, hK1⟩ := exists_compact_mem_nhds (1 : H)
  have hKpos : (Measure.haar : Measure H) K ≠ 0 := by
    first
      | exact (measure_pos_of_mem_nhds _ hK1).ne'
      | exact (measure_pos_of_nonempty_interior _ ⟨1, mem_interior_iff_mem_nhds.2 hK1⟩).ne'
  have hKfin : (Measure.haar : Measure H) K < ⊤ := hK.measure_lt_top
  obtain ⟨n, hn⟩ : ∃ n, (Measure.haar : Measure H) (K ∩ spanningSets (μ.comap ((↑) : H → G)) n) ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    apply hKpos
    have hU : K = ⋃ n, K ∩ spanningSets (μ.comap ((↑) : H → G)) n := by
      rw [← Set.inter_iUnion, iUnion_spanningSets, Set.inter_univ]
    rw [hU]
    exact measure_iUnion_null hcon
  have hsm : MeasurableSet (K ∩ spanningSets (μ.comap ((↑) : H → G)) n) :=
    hK.measurableSet.inter (measurableSet_spanningSets _ n)
  have hsfin : (Measure.haar : Measure H) (K ∩ spanningSets (μ.comap ((↑) : H → G)) n) ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono Set.inter_subset_left) hKfin).ne
  have hνfin : (μ.comap ((↑) : H → G)) (K ∩ spanningSets (μ.comap ((↑) : H → G)) n) ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono Set.inter_subset_right) (measure_spanningSets_lt_top _ n)).ne
  haveI : BorelSpace H := by
    first
      | infer_instance
      | exact Subtype.borelSpace _
  haveI : SecondCountableTopology H := by
    first
      | infer_instance
      | exact TopologicalSpace.Subtype.secondCountableTopology _
  haveI : MeasurableMul₂ H := by
    first
      | infer_instance
      | exact ContinuousMul.measurableMul₂
  haveI : MeasurableInv H := by
    first
      | infer_instance
      | exact ContinuousInv.measurableInv
  have heq := measure_eq_div_smul (μ.comap ((↑) : H → G)) (Measure.haar : Measure H) hn hsfin
  have hc0 : (μ.comap ((↑) : H → G)) (K ∩ spanningSets (μ.comap ((↑) : H → G)) n) /
      (Measure.haar : Measure H) (K ∩ spanningSets (μ.comap ((↑) : H → G)) n) ≠ 0 := by
    intro h
    rw [h, zero_smul] at heq
    apply h0
    rw [← hmap, heq, Measure.map_zero]
  have hctop : (μ.comap ((↑) : H → G)) (K ∩ spanningSets (μ.comap ((↑) : H → G)) n) /
      (Measure.haar : Measure H) (K ∩ spanningSets (μ.comap ((↑) : H → G)) n) ≠ ⊤ :=
    (ENNReal.div_lt_top hνfin hn).ne
  have hHaar : (μ.comap ((↑) : H → G)).IsHaarMeasure := by
    rw [heq]
    first
      | exact Measure.isHaarMeasure_smul _ hc0 hctop
      | exact IsHaarMeasure.smul _ hc0 hctop
      | exact isHaarMeasure_smul _ hc0 hctop
  haveI := hHaar
  refine ⟨hHaar, fun K' hK' => ?_, fun U hU hne => ?_⟩
  · rw [← hmap, he.map_apply]
    exact (hce.isCompact_preimage hK').measure_lt_top
  · obtain ⟨x, hxU, hxH⟩ := hne
    rw [← hmap, he.map_apply]
    exact (hU.preimage continuous_subtype_val).measure_pos _ ⟨⟨x, hxH⟩, hxU⟩
end Formalism.L2.SG.Pf
