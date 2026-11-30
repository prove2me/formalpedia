-- Prove2me | solution 1 for GlobalTheory.measure_eq_of_lintegral_eq_on_compactSupport
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:51:23.715282+00:00
-- url     : https://prove2.me/submissions/4dc5fd81-1237-44b3-b259-86626398614e

import Mathlib
import Definitions.hex_82.hex_b3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GenusMassVolumes
import Definitions.hex_c6.hex_61.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsFibreFamilyEqAtContinuityPoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Set Topology
open scoped ENNReal
namespace GlobalTheory
open MeasureTheory Set Topology in
open scoped ENNReal in
private lemma exists_compact_exhaustion_with_bumps {V : Type} [MetricSpace V] [ProperSpace V]
    {G : Set V} (hG : IsOpen G) :
    ∃ (K : ℕ → Set V) (f : ℕ → C(V, ℝ)), Monotone K ∧ ⋃ n, K n = G ∧
      ∀ n, IsCompact (K n) ∧ EqOn (f n) 1 (K n) ∧ IsCompact (tsupport (f n)) ∧
        tsupport (f n) ⊆ G ∧ ∀ v, f n v ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨F, hFc, hFG, hFU, hFm⟩ := hG.exists_iUnion_isClosed
  let E := CompactExhaustion.choice V
  let K : ℕ → Set V := fun n => F n ∩ E n
  have hKm : Monotone K := fun a b hab => inter_subset_inter (hFm hab) (E.subset hab)
  have hKU : ⋃ n, K n = G := by
    apply Subset.antisymm
    · exact iUnion_subset fun n => inter_subset_left.trans (hFG n)
    · intro x hx
      rw [← hFU] at hx
      obtain ⟨a, ha⟩ := mem_iUnion.1 hx
      obtain ⟨b, hb⟩ := E.exists_mem x
      exact mem_iUnion.2 ⟨max a b, hFm (le_max_left a b) ha, E.subset (le_max_right a b) hb⟩
  have hKc : ∀ n, IsCompact (K n) := fun n => (E.isCompact n).inter_left (hFc n)
  choose f hf1 hfc hfG hf01 using fun n =>
    exists_continuousMap_one_of_isCompact_subset_isOpen (hKc n) hG
      (inter_subset_left.trans (hFG n))
  exact ⟨K, f, hKm, hKU, fun n => ⟨hKc n, hf1 n, hfc n, hfG n, hf01 n⟩⟩
open MeasureTheory Set Topology in
open scoped ENNReal in
private lemma measure_le_lintegral_of_eqOn_one {V : Type} [MeasurableSpace V] (μ : Measure V)
    {K : Set V} (hK : MeasurableSet K) {g : V → ℝ} (hg : EqOn g 1 K) :
    μ K ≤ ∫⁻ v, ENNReal.ofReal (g v) ∂μ := by
  rw [← lintegral_indicator_one hK]
  refine lintegral_mono fun v => ?_
  by_cases hv : v ∈ K
  · simp [indicator_of_mem hv, hg hv]
  · simp [indicator_of_notMem hv]
open MeasureTheory Set Topology in
open scoped ENNReal in
private lemma measure_isOpen_le_of_lintegral_le {V : Type} [MetricSpace V] [ProperSpace V]
    [MeasurableSpace V] [BorelSpace V] (m m' : Measure V) {G : Set V} (hG : IsOpen G)
    (h : ∀ φ : V → ℝ, Continuous φ → HasCompactSupport φ → tsupport φ ⊆ G → (∀ v, 0 ≤ φ v) →
      ∫⁻ v, ENNReal.ofReal (φ v) ∂m ≤ ∫⁻ v, ENNReal.ofReal (φ v) ∂m') :
    m G ≤ m' G := by
  obtain ⟨K, f, hKm, hKU, hKf⟩ := exists_compact_exhaustion_with_bumps hG
  have hGK : m G = ⨆ n, m (K n) := by rw [← hKm.measure_iUnion, hKU]
  rw [hGK]
  refine iSup_le fun n => ?_
  obtain ⟨hKc, hf1, hfc, hfG, hf01⟩ := hKf n
  calc m (K n) ≤ ∫⁻ v, ENNReal.ofReal (f n v) ∂m :=
        measure_le_lintegral_of_eqOn_one m hKc.isClosed.measurableSet hf1
    _ ≤ ∫⁻ v, ENNReal.ofReal (f n v) ∂m' :=
        h (f n) (f n).continuous hfc hfG fun v => (hf01 v).1
    _ ≤ ∫⁻ v, G.indicator 1 v ∂m' := by
        refine lintegral_mono fun v => ?_
        by_cases hv : v ∈ G
        · simp [indicator_of_mem hv, (hf01 v).2]
        · have : f n v = 0 := image_eq_zero_of_notMem_tsupport fun h' => hv (hfG h')
          simp [this]
    _ = m' G := lintegral_indicator_one hG.measurableSet
end GlobalTheory
end

set_option autoImplicit false
open MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Set Topology
open scoped ENNReal
open GlobalTheory
open MeasureTheory Set Topology
open scoped ENNReal
namespace GlobalTheory
namespace _root_.GlobalTheory
theorem _root_.solution {V : Type} [MetricSpace V] [ProperSpace V]
    [MeasurableSpace V] [BorelSpace V] (m m' : Measure V) (O : Set V) (hO : IsOpen O)
    (hm : m Oᶜ = 0) (hm' : m' Oᶜ = 0)
    (h : ∀ φ : V → ℝ, Continuous φ → HasCompactSupport φ → tsupport φ ⊆ O → (∀ v, 0 ≤ φ v) →
      Integrable φ m ∧ ∫⁻ v, ENNReal.ofReal (φ v) ∂m = ∫⁻ v, ENNReal.ofReal (φ v) ∂m') :
    m = m' := by
  have hopen : ∀ G : Set V, IsOpen G → G ⊆ O → m G = m' G := fun G hG hGO =>
    le_antisymm
      (measure_isOpen_le_of_lintegral_le m m' hG fun φ hc hs ht hn =>
        (h φ hc hs (ht.trans hGO) hn).2.le)
      (measure_isOpen_le_of_lintegral_le m' m hG fun φ hc hs ht hn =>
        (h φ hc hs (ht.trans hGO) hn).2.ge)
  obtain ⟨K, f, -, hKU, hKf⟩ := exists_compact_exhaustion_with_bumps hO
  let W : Option ℕ → Set V := fun i => i.elim Oᶜ fun n => {v | 0 < f n v}
  have hWU : ⋃ i, W i = univ := by
    refine eq_univ_of_forall fun v => ?_
    by_cases hv : v ∈ O
    · rw [← hKU] at hv
      obtain ⟨n, hn⟩ := mem_iUnion.1 hv
      exact mem_iUnion.2 ⟨some n, show 0 < f n v by simp [(hKf n).2.1 hn]⟩
    · exact mem_iUnion.2 ⟨none, hv⟩
  rw [Measure.ext_iff_of_iUnion_eq_univ hWU]
  rintro (_ | n)
  · simp [W, Measure.restrict_eq_zero.2 hm, Measure.restrict_eq_zero.2 hm']
  · obtain ⟨-, -, hfc, hfO, -⟩ := hKf n
    have hWo : IsOpen {v | 0 < f n v} := isOpen_lt continuous_const (f n).continuous
    have hsub : {v | 0 < f n v} ⊆ tsupport (f n) := fun v hv =>
      subset_tsupport _ (ne_of_gt (show 0 < f n v from hv))
    have hWO : {v | 0 < f n v} ⊆ O := hsub.trans hfO
    obtain ⟨g, hg1, hgc, hgO, hg01⟩ :=
      exists_continuousMap_one_of_isCompact_subset_isOpen hfc hO hfO
    have hfin : m {v | 0 < f n v} < ∞ :=
      (measure_mono hsub).trans_lt <|
        (measure_le_lintegral_of_eqOn_one m hfc.isClosed.measurableSet hg1).trans_lt
          (h g g.continuous hgc hgO fun v => (hg01 v).1).1.lintegral_lt_top
    haveI : IsFiniteMeasure (m.restrict {v | 0 < f n v}) := isFiniteMeasure_restrict.2 hfin.ne
    show m.restrict {v | 0 < f n v} = m'.restrict {v | 0 < f n v}
    refine ext_of_generate_finite {s | IsOpen s} BorelSpace.measurable_eq isPiSystem_isOpen
      (fun s hs => ?_) ?_
    · rw [Measure.restrict_apply hs.measurableSet, Measure.restrict_apply hs.measurableSet]
      exact hopen _ (hs.inter hWo) (inter_subset_right.trans hWO)
    · simpa using hopen _ hWo hWO
end _root_.GlobalTheory
end GlobalTheory
