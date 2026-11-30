-- Prove2me | solution 1 for GlobalTheory.TwoSidedInv.isMulLeftInvariant_of_parabolic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:57:21.131166+00:00
-- url     : https://prove2.me/submissions/7f757e97-6f54-4974-96fc-1a200412c292

import Mathlib
import Definitions.hex_cb.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoordMeasure
import Definitions.hex_c4.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_WeilIntegrationFormulaOrbit
import Definitions.hex_67.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactTorusQuotientMeasure
import Theorems.hex_a0.hex_97.Thm_GlobalTheory_TwoSidedInv_map_haar_eq_smul
import Theorems.hex_7a.hex_a5.Thm_GlobalTheory_TwoSidedInv_map_mul_right_compact
import Theorems.hex_d7.hex_9e.Thm_GlobalTheory_IndefiniteRowSideFullHecke_InvariantRadonFibre_fibreIntegral_mk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.InvariantRadonFibre.fibreIntegral_mk



set_option autoImplicit false
open MeasureTheory
open scoped NNReal ENNReal
open GlobalTheory GlobalTheory.TwoSidedInv
namespace GlobalTheory.TwoSidedInv
theorem _root_.solution : ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    (K : Type) [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] [SecondCountableTopology K]
    [T2Space K] [MeasurableSpace K] [BorelSpace K]
    (T : Type) [CommGroup T] [TopologicalSpace T] [IsTopologicalGroup T] [LocallyCompactSpace T] [SecondCountableTopology T]
    [T2Space T] [MeasurableSpace T] [BorelSpace T]
    (Q : Subgroup G) (κ : K →* G) (m : T →* G),
    IsClosed (Q : Set G) → Continuous κ → Topology.IsClosedEmbedding m →
    ∀ hn : (∀ t, ∀ q ∈ Q, (m t)⁻¹ * q * m t ∈ Q),
    (∀ t, m t ∈ Q → t = 1) →
    IsClosed {x : G | ∃ q ∈ Q, ∃ t, x = q * m t} →
    (∀ x : G, ∃ q ∈ Q, ∃ t k, x = q * (m t)⁻¹ * κ k) →
    ∀ ν : Measure G, IsFiniteMeasureOnCompacts ν → (∀ q ∈ Q, ν.map (fun x => q * x) = ν) →
    (∀ s, ν.map (fun x => m s * x) = ν) → (∀ k, ν.map (fun x => x * κ k) = ν) → ν.IsMulLeftInvariant := by
  intro G _ _ _ _ _ _ _ _ K _ _ _ _ _ _ _ _ T _ _ _ _ _ _ _ _ Q κ m hQ hκ hm hn hT hP hdec ν hνc hνQ hνm hνK
  set P := parabolic Q m hn with hPdef
  have hPc : IsClosed (P : Set G) := hP
  haveI : LocallyCompactSpace P := hPc.isClosedEmbedding_subtypeVal.locallyCompactSpace
  haveI : SecondCountableTopology P := TopologicalSpace.Subtype.secondCountableTopology _
  haveI : SecondCountableTopology (P × K) := inferInstance
  letI : MulAction (P × K) G := twoSidedAction P κ
  have hsmul : ∀ (h : P × K) (x : G), h • x = (h.1 : G) * x * (κ h.2)⁻¹ := fun _ _ => rfl
  have hcont : Continuous (fun p : (P × K) × G => p.1 • p.2) := by
    simp only [hsmul]
    fun_prop
  have htr : ∀ y : G, ∃ h : P × K, h • (1 : G) = y := by
    intro y
    obtain ⟨q, hq, t, k, rfl⟩ := hdec y
    exact ⟨(⟨q * m t⁻¹, q, hq, t⁻¹, rfl⟩, k⁻¹), by simp [hsmul, map_inv]⟩
  have hS : IsCompact (MulAction.stabilizer (P × K) (1 : G) : Set (P × K)) := by
    have hcl : IsClosed (MulAction.stabilizer (P × K) (1 : G) : Set (P × K)) :=
      isClosed_eq (hcont.comp (continuous_id.prodMk continuous_const)) continuous_const
    refine IsCompact.of_isClosed_subset
      ((hPc.isClosedEmbedding_subtypeVal.isCompact_preimage (isCompact_range hκ)).prod isCompact_univ) hcl ?_
    rintro ⟨p, k⟩ hpk
    rw [SetLike.mem_coe, MulAction.mem_stabilizer_iff, hsmul, mul_one] at hpk
    exact ⟨⟨k, (mul_inv_eq_one.mp hpk).symm⟩, Set.mem_univ _⟩
  have key : ∀ ρ : Measure G, (∀ p ∈ P, ρ.map (fun y => p * y) = ρ) →
      (∀ k, ρ.map (fun y => y * κ k) = ρ) →
      ∀ (h : P × K) (s : Set G), MeasurableSet s → ρ ((fun y => h • y) ⁻¹' s) = ρ s := by
    intro ρ hl hr h s hs
    have e : (fun y => h • y) ⁻¹' s = (fun y => y * κ h.2⁻¹) ⁻¹' ((fun y => (h.1 : G) * y) ⁻¹' s) := by
      ext y
      simp [hsmul, mul_assoc, map_inv]
    have hs1 : MeasurableSet ((fun y => (h.1 : G) * y) ⁻¹' s) := hs.preimage (measurable_const_mul _)
    rw [e, ← Measure.map_apply (measurable_mul_const _) hs1, hr, ← Measure.map_apply (measurable_const_mul _) hs,
      hl _ h.1.2]
  have hνP : ∀ p ∈ P, ν.map (fun y => p * y) = ν := by
    rintro p ⟨q, hq, t, rfl⟩
    rw [show (fun y => q * m t * y) = (fun y => q * y) ∘ (fun y => m t * y) by ext; simp [mul_assoc],
      ← Measure.map_map (measurable_const_mul _) (measurable_const_mul _), hνm t, hνQ q hq]
  by_cases hν0 : ν = 0
  · subst hν0
    exact ⟨fun g => by simp⟩
  haveI := hνc
  obtain ⟨c1, h10, h1t, e1⟩ := map_haar_eq_smul (1 : G) hcont htr hS (Measure.haar : Measure (P × K)) ν
    (key ν hνP hνK) hν0
  obtain ⟨c2, h20, h2t, e2⟩ := map_haar_eq_smul (1 : G) hcont htr hS (Measure.haar : Measure (P × K))
    (Measure.haar : Measure G)
    (key _ (fun p _ => map_mul_left_eq_self _ p) (fun k => map_mul_right_compact κ hκ _ k)) (NeZero.ne _)
  have he : ν = (c1⁻¹ * c2) • (Measure.haar : Measure G) := by
    calc ν = c1⁻¹ • (c1 • ν) := by rw [smul_smul, ENNReal.inv_mul_cancel h10 h1t, one_smul]
      _ = c1⁻¹ • (c2 • (Measure.haar : Measure G)) := by rw [← e1, e2]
      _ = _ := by rw [smul_smul]
  rw [he]
  infer_instance
end GlobalTheory.TwoSidedInv
