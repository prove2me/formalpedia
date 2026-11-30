-- Prove2me | solution 1 for GlobalTheory.ParabolicCoord.coordMeasure_isFiniteMeasureOnCompacts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:57:13.319242+00:00
-- url     : https://prove2.me/submissions/0a850314-3366-4653-b244-cd06cd266866

import Mathlib
import Definitions.hex_cb.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoordMeasure
import Definitions.hex_de.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactTorusQuotientFubini
import Theorems.hex_a1.hex_d7.Thm_GlobalTheory_ParabolicCoord_isCompact_coord_preimage

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped NNReal ENNReal Pointwise
open GlobalTheory GlobalTheory.ParabolicCoord
namespace GlobalTheory.ParabolicCoord
theorem _root_.solution :
    ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    (K : Type) [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] [SecondCountableTopology K]
    [T2Space K] [MeasurableSpace K] [BorelSpace K]
    (T : Type) [CommGroup T] [TopologicalSpace T] [IsTopologicalGroup T] [LocallyCompactSpace T] [SecondCountableTopology T]
    [T2Space T] [MeasurableSpace T] [BorelSpace T]
    (Q : Subgroup G) (κ : K →* G) (m : T →* G) (δ : T →* ℝ≥0) (μK : Measure K) (μT : Measure T) (μQ : Measure Q),
    IsClosed (Q : Set G) → Continuous κ → Topology.IsClosedEmbedding m → Continuous δ → μK.IsHaarMeasure → μT.IsHaarMeasure → μQ.IsHaarMeasure →
    ∀ hn : (∀ t, ∀ q ∈ Q, (m t)⁻¹ * q * m t ∈ Q),
    (∀ t, m t ∈ Q → t = 1) →
    IsClosed {x : G | ∃ q ∈ Q, ∃ t, x = q * m t} →
    (∀ x : G, ∃ q ∈ Q, ∃ t k, x = q * (m t)⁻¹ * κ k) →
    IsFiniteMeasureOnCompacts (GlobalTheory.ParabolicCoord.coordMeasure Q κ m δ μQ μT μK) := by
  intro G _ _ _ _ _ _ _ _ K _ _ _ _ _ _ _ _ T _ _ _ _ _ _ _ _ Q κ m δ μK μT μQ hQ hκ hm hδ _ _ _ _ hinj hP _
  haveI : IsLocallyFiniteMeasure (μT.withDensity fun t => ((δ t : ℝ≥0) : ℝ≥0∞)) :=
    IsLocallyFiniteMeasure.withDensity_coe (μ := μT) hδ
  constructor
  intro C hC
  unfold coordMeasure
  set f : K × (T × Q) → G := fun p => (p.2.2 : G) * (m p.2.1)⁻¹ * κ p.1
  set μ := μK.prod ((μT.withDensity fun t => ((δ t : ℝ≥0) : ℝ≥0∞)).prod μQ)
  by_cases hf : AEMeasurable f μ
  · rw [Measure.map_apply_of_aemeasurable hf hC.measurableSet]
    set D : Set G := C * (Set.range κ)⁻¹
    have hD : IsCompact D := hC.mul (isCompact_range hκ).inv
    have hA := isCompact_coord_preimage Q m hQ hm.continuous hinj hP D hD
    have hsub : f ⁻¹' C ⊆ Set.univ ×ˢ {p : T × Q | (p.2 : G) * (m p.1)⁻¹ ∈ D} := by
      intro p hp
      refine ⟨Set.mem_univ _, ?_⟩
      show (p.2.2 : G) * (m p.2.1)⁻¹ ∈ D
      have : (p.2.2 : G) * (m p.2.1)⁻¹ = f p * (κ p.1)⁻¹ := by simp [f]
      rw [this]
      exact Set.mul_mem_mul hp (Set.inv_mem_inv.2 ⟨p.1, rfl⟩)
    exact lt_of_le_of_lt (measure_mono hsub) ((isCompact_univ.prod hA).measure_lt_top)
  · rw [Measure.map_of_not_aemeasurable hf]; simp
end GlobalTheory.ParabolicCoord
