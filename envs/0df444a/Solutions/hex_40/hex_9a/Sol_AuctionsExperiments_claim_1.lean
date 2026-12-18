-- Prove2me | solution 1 for AuctionsExperiments.claim_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T06:13:05.563229+00:00
-- url     : https://prove2.me/submissions/f7b67a53-732d-40db-973a-d70f107d7c71

import Mathlib
import Definitions.hex_17.hex_70.Def_AuctionsExperiments_Model
import Definitions.hex_e6.hex_68.Def_AuctionsExperiments_Payoff
import Definitions.hex_69.hex_dc.Def_AuctionsExperiments_Lehmann
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace AEL
open AuctionsExperiments
def GoodBid (E : ValueFamily) (β : ℝ → ℝ → ℝ) : Prop :=
  ∀ θ ∈ E.Θ, ContinuousOn (β θ) (E.I θ) ∧ StrictMonoOn (β θ) (E.I θ) ∧ ∀ v ∈ E.I θ, 0 ≤ β θ v
def payoff {X : Type*} [MeasurableSpace X] {Θ : Set ℝ} (D : MonotoneDP Θ) (q0 : Measure ℝ)
    (H : ℝ → Measure X) (σ : X → ℝ) : ℝ :=
  ∫ θ, ∫ x, D.u (σ x) θ ∂(H θ) ∂q0
def kap (e : EReal) : ℝ := if e = ⊤ then 2 else Real.arctan e.toReal
def GridRule (n : ℕ) (σ : (Fin n → ℝ) → ℝ) : Prop :=
  ∃ g : Finset ℝ, ∀ x y : Fin n → ℝ, (∀ i, ∀ t ∈ g, (x i ≤ t ↔ y i ≤ t)) → σ x = σ y
end AEL
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace AEL.PB
open AuctionsExperiments Filter Topology
theorem f_nonneg (E : ValueFamily) {θ : ℝ} (hθ : θ ∈ E.Θ) (v : ℝ) : 0 ≤ E.f θ v := by
  by_cases hv : v ∈ Ioo (E.vlo θ) (E.vhi θ)
  · exact (E.f_pos θ hθ v hv).le
  · exact (E.f_zero θ hθ v hv).ge
theorem f_measurable (E : ValueFamily) {θ : ℝ} (hθ : θ ∈ E.Θ) : Measurable (E.f θ) := by
  classical
  have h : E.f θ = (Ioo (E.vlo θ) (E.vhi θ)).piecewise (E.f θ) (fun _ => 0) := by
    funext v
    by_cases hv : v ∈ Ioo (E.vlo θ) (E.vhi θ)
    · simp [hv]
    · simp [hv, E.f_zero θ hθ v hv]
  rw [h]
  exact ContinuousOn.measurable_piecewise (E.f_continuousOn θ hθ) continuousOn_const measurableSet_Ioo
theorem valueLaw_apply (E : ValueFamily) (θ : ℝ) (s : Set ℝ) :
    E.valueLaw θ s = ∫⁻ v in s, ENNReal.ofReal (E.f θ v) := by
  rw [ValueFamily.valueLaw, withDensity_apply']
end AEL.PB
namespace AEL
open AuctionsExperiments Filter Topology
theorem valueLaw_isProb (E : ValueFamily) {θ : ℝ} (hθ : θ ∈ E.Θ) :
    IsProbabilityMeasure (E.valueLaw θ) :=
  ⟨by rw [PB.valueLaw_apply, Measure.restrict_univ, E.f_total θ hθ]⟩
theorem valueLaw_noAtoms (E : ValueFamily) (θ : ℝ) : NoAtoms (E.valueLaw θ) :=
  ⟨fun x => by rw [PB.valueLaw_apply]; exact setLIntegral_measure_zero _ _ (by simp)⟩
theorem valueLaw_compl_Ioo (E : ValueFamily) {θ : ℝ} (hθ : θ ∈ E.Θ) :
    E.valueLaw θ (Ioo (E.vlo θ) (E.vhi θ))ᶜ = 0 := by
  rw [PB.valueLaw_apply]
  rw [setLIntegral_congr_fun measurableSet_Ioo.compl (g := fun _ => 0)
    (fun v hv => by simp [E.f_zero θ hθ v hv])]
  simp
theorem valueLaw_Iic (E : ValueFamily) {θ : ℝ} (hθ : θ ∈ E.Θ) (v : ℝ) :
    E.valueLaw θ (Iic v) = ENNReal.ofReal (E.cdf θ v) := by
  have := valueLaw_isProb E hθ
  rw [ValueFamily.cdf, ENNReal.ofReal_toReal (measure_ne_top _ _)]
theorem valueLaw_Iio (E : ValueFamily) {θ : ℝ} (hθ : θ ∈ E.Θ) (v : ℝ) :
    E.valueLaw θ (Iio v) = ENNReal.ofReal (E.cdf θ v) := by
  have : NullSingletonClass (E.valueLaw θ) := valueLaw_noAtoms E θ
  rw [← valueLaw_Iic E hθ, measure_congr Iio_ae_eq_Iic]
theorem cdf_monotone (E : ValueFamily) {θ : ℝ} (hθ : θ ∈ E.Θ) : Monotone (E.cdf θ) := by
  have := valueLaw_isProb E hθ
  intro u v huv
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Iic_subset_Iic.2 huv))
theorem cdf_continuous (E : ValueFamily) {θ : ℝ} (hθ : θ ∈ E.Θ) : Continuous (E.cdf θ) := by
  have := valueLaw_isProb E hθ
  have : NullSingletonClass (E.valueLaw θ) := valueLaw_noAtoms E θ
  have hc : E.cdf θ = ProbabilityTheory.cdf (E.valueLaw θ) := by
    funext v; rw [ProbabilityTheory.cdf_eq_real]; rfl
  rw [hc]
  refine continuous_iff_continuousAt.2 fun x => ?_
  have hm := ProbabilityTheory.monotone_cdf (E.valueLaw θ)
  rw [hm.continuousAt_iff_leftLim_eq_rightLim, StieltjesFunction.rightLim_eq]
  have h1 := StieltjesFunction.measure_singleton (ProbabilityTheory.cdf (E.valueLaw θ)) x
  rw [ProbabilityTheory.measure_cdf, measure_singleton, eq_comm, ENNReal.ofReal_eq_zero] at h1
  exact le_antisymm (hm.leftLim_le le_rfl) (by linarith)
theorem cdf_of_le_vlo (E : ValueFamily) {θ : ℝ} (hθ : θ ∈ E.Θ) {v : ℝ} (hv : v ≤ E.vlo θ) :
    E.cdf θ v = 0 := by
  rw [ValueFamily.cdf, measure_mono_null _ (valueLaw_compl_Ioo E hθ)]
  · simp
  · intro x hx hx'; exact absurd (lt_of_le_of_lt (le_trans hx hv) hx'.1) (lt_irrefl _)
theorem cdf_of_vhi_le (E : ValueFamily) {θ : ℝ} (hθ : θ ∈ E.Θ) {v : ℝ} (hv : E.vhi θ ≤ v) :
    E.cdf θ v = 1 := by
  have := valueLaw_isProb E hθ
  have : E.valueLaw θ (Iic v) = 1 := by
    rw [← prob_compl_eq_zero_iff measurableSet_Iic]
    refine measure_mono_null ?_ (valueLaw_compl_Ioo E hθ)
    intro x hx hx'; simp only [mem_compl_iff, mem_Iic, not_le] at hx
    exact absurd (lt_trans (lt_of_le_of_lt hv hx) hx'.2) (lt_irrefl _)
  rw [ValueFamily.cdf, this]; simp
theorem cdf_nonneg (E : ValueFamily) (θ v : ℝ) : 0 ≤ E.cdf θ v := ENNReal.toReal_nonneg
theorem cdf_le_one (E : ValueFamily) {θ : ℝ} (hθ : θ ∈ E.Θ) (v : ℝ) : E.cdf θ v ≤ 1 := by
  have := valueLaw_isProb E hθ
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
theorem cdf_strictMonoOn (E : ValueFamily) {θ : ℝ} (hθ : θ ∈ E.Θ) :
    StrictMonoOn (E.cdf θ) (Icc (E.vlo θ) (E.vhi θ)) := by
  have := valueLaw_isProb E hθ
  intro u hu v hv huv
  have hpos : 0 < E.valueLaw θ (Ioc u v) := by
    refine lt_of_lt_of_le ?_ (measure_mono Ioo_subset_Ioc_self)
    rw [PB.valueLaw_apply, setLIntegral_pos_iff (PB.f_measurable E hθ).ennreal_ofReal]
    have : Ioo u v ⊆ Function.support (fun v => ENNReal.ofReal (E.f θ v)) ∩ Ioo u v := by
      intro x hx
      refine ⟨?_, hx⟩
      simp only [Function.mem_support, ne_eq, ENNReal.ofReal_eq_zero, not_le]
      exact E.f_pos θ hθ x ⟨lt_of_le_of_lt hu.1 hx.1, lt_of_lt_of_le hx.2 hv.2⟩
    exact lt_of_lt_of_le (by simpa using huv) (measure_mono this)
  have hsplit : E.valueLaw θ (Iic v) = E.valueLaw θ (Iic u) + E.valueLaw θ (Ioc u v) := by
    rw [← measure_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc, Iic_union_Ioc_eq_Iic huv.le]
  unfold ValueFamily.cdf
  rw [hsplit]
  exact ENNReal.toReal_strict_mono (by simp [measure_ne_top])
    (ENNReal.lt_add_right (measure_ne_top _ _) hpos.ne')
theorem cdf_pos (E : ValueFamily) {θ : ℝ} (hθ : θ ∈ E.Θ) {v : ℝ} (hv : E.vlo θ < v) :
    0 < E.cdf θ v := by
  have h0 := E.vlo_lt_vhi θ hθ
  have := cdf_strictMonoOn E hθ ⟨le_rfl, h0.le⟩ ⟨le_min hv.le h0.le, min_le_right _ _⟩
    (lt_min hv h0)
  rw [cdf_of_le_vlo E hθ le_rfl] at this
  exact lt_of_lt_of_le this (cdf_monotone E hθ (min_le_left _ _))
theorem cdf_lt_one (E : ValueFamily) {θ : ℝ} (hθ : θ ∈ E.Θ) {v : ℝ} (hv : v < E.vhi θ) :
    E.cdf θ v < 1 := by
  have h0 := E.vlo_lt_vhi θ hθ
  have := cdf_strictMonoOn E hθ ⟨le_max_right _ _, max_le hv.le h0.le⟩ ⟨h0.le, le_rfl⟩
    (max_lt hv h0)
  rw [cdf_of_vhi_le E hθ le_rfl] at this
  exact lt_of_le_of_lt (cdf_monotone E hθ (le_max_left _ _)) this
theorem bid_aemeasurable (E : ValueFamily) (β : ℝ → ℝ → ℝ) (hβ : GoodBid E β) {θ : ℝ}
    (hθ : θ ∈ E.Θ) : AEMeasurable (β θ) (E.valueLaw θ) := by
  classical
  have hm : Measurable ((E.I θ).piecewise (β θ) (fun _ => 0)) :=
    ContinuousOn.measurable_piecewise (hβ θ hθ).1 continuousOn_const measurableSet_Ico
  refine hm.aemeasurable.congr ?_
  have h0 : E.valueLaw θ (E.I θ)ᶜ = 0 := measure_mono_null
    (compl_subset_compl.2 Ioo_subset_Ico_self) (valueLaw_compl_Ioo E hθ)
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with v hv
  simp only [mem_compl_iff, not_not] at hv
  simp [hv]
end AEL
namespace AEL.PB
open AuctionsExperiments Filter Topology
theorem valueLaw_compl_I (E : ValueFamily) {θ : ℝ} (hθ : θ ∈ E.Θ) :
    E.valueLaw θ (E.I θ)ᶜ = 0 :=
  measure_mono_null (compl_subset_compl.2 Ioo_subset_Ico_self) (valueLaw_compl_Ioo E hθ)
theorem bidLaw_apply (E : ValueFamily) (β : ℝ → ℝ → ℝ) (hβ : GoodBid E β) {θ : ℝ}
    (hθ : θ ∈ E.Θ) {s : Set ℝ} (hs : MeasurableSet s) :
    bidLaw E β θ s = E.valueLaw θ (β θ ⁻¹' s ∩ E.I θ) := by
  rw [bidLaw, Measure.map_apply_of_aemeasurable (bid_aemeasurable E β hβ hθ) hs,
    measure_inter_conull (valueLaw_compl_I E hθ)]
theorem bidLaw_null (E : ValueFamily) (β : ℝ → ℝ → ℝ) (hβ : GoodBid E β) {θ : ℝ}
    (hθ : θ ∈ E.Θ) {s : Set ℝ} (hs : MeasurableSet s) (h : ∀ v ∈ E.I θ, β θ v ∉ s) :
    bidLaw E β θ s = 0 := by
  rw [bidLaw_apply E β hβ hθ hs]
  convert measure_empty (μ := E.valueLaw θ)
  ext v; simp only [mem_inter_iff, mem_preimage, mem_empty_iff_false, iff_false, not_and]
  exact fun h1 h2 => h v h2 h1
theorem vlo_mem_I (E : ValueFamily) {θ : ℝ} (hθ : θ ∈ E.Θ) : E.vlo θ ∈ E.I θ :=
  ⟨le_rfl, E.vlo_lt_vhi θ hθ⟩
end AEL.PB
namespace AEL
open AuctionsExperiments Filter Topology
theorem bidLaw_isProb (E : ValueFamily) (β : ℝ → ℝ → ℝ) (hβ : GoodBid E β) {θ : ℝ}
    (hθ : θ ∈ E.Θ) : IsProbabilityMeasure (bidLaw E β θ) := by
  have := valueLaw_isProb E hθ
  exact Measure.isProbabilityMeasure_map (bid_aemeasurable E β hβ hθ)
theorem bidLaw_noAtoms (E : ValueFamily) (β : ℝ → ℝ → ℝ) (hβ : GoodBid E β) {θ : ℝ}
    (hθ : θ ∈ E.Θ) : NoAtoms (bidLaw E β θ) := by
  have : NullSingletonClass (E.valueLaw θ) := valueLaw_noAtoms E θ
  refine ⟨fun x => ?_⟩
  rw [PB.bidLaw_apply E β hβ hθ (measurableSet_singleton x)]
  refine Set.Subsingleton.measure_zero ?_ _
  intro u hu w hw
  exact (hβ θ hθ).2.1.injOn hu.2 hw.2 (hu.1.trans hw.1.symm)
theorem bidLaw_Iio_bot (E : ValueFamily) (β : ℝ → ℝ → ℝ) (hβ : GoodBid E β) {θ : ℝ}
    (hθ : θ ∈ E.Θ) : bidLaw E β θ (Iio (β θ (E.vlo θ))) = 0 :=
  PB.bidLaw_null E β hβ hθ measurableSet_Iio fun v hv h =>
    absurd ((hβ θ hθ).2.1.monotoneOn (PB.vlo_mem_I E hθ) hv hv.1) (not_le.2 h)
theorem bidLaw_Ioi_of_bound (E : ValueFamily) (β : ℝ → ℝ → ℝ) (hβ : GoodBid E β) {θ : ℝ}
    (hθ : θ ∈ E.Θ) (d : ℝ) (hd : ∀ w ∈ E.I θ, β θ w ≤ d) : bidLaw E β θ (Ioi d) = 0 :=
  PB.bidLaw_null E β hβ hθ measurableSet_Ioi fun v hv h => absurd (hd v hv) (not_le.2 h)
theorem leftInv_mem (E : ValueFamily) (β : ℝ → ℝ → ℝ) {θ : ℝ} (hθ : θ ∈ E.Θ) (x : ℝ) :
    leftInv E β θ x ∈ Icc (E.vlo θ) (E.vhi θ) := by
  unfold leftInv
  split_ifs with h
  · obtain ⟨w, hw⟩ := h
    exact ⟨le_csInf ⟨w, hw⟩ fun v hv => hv.1.1,
      (csInf_le ⟨E.vlo θ, fun v hv => hv.1.1⟩ hw).trans hw.1.2.le⟩
  · exact ⟨(E.vlo_lt_vhi θ hθ).le, le_rfl⟩
theorem leftInv_monotone (E : ValueFamily) (β : ℝ → ℝ → ℝ) (hβ : GoodBid E β) {θ : ℝ}
    (hθ : θ ∈ E.Θ) : Monotone (leftInv E β θ) := by
  intro x y hxy
  have hsub : {v | v ∈ E.I θ ∧ y ≤ β θ v} ⊆ {v | v ∈ E.I θ ∧ x ≤ β θ v} :=
    fun v hv => ⟨hv.1, hxy.trans hv.2⟩
  by_cases hy : ({v | v ∈ E.I θ ∧ y ≤ β θ v} : Set ℝ).Nonempty
  · have hx : ({v | v ∈ E.I θ ∧ x ≤ β θ v} : Set ℝ).Nonempty := hy.mono hsub
    simp only [leftInv, hx, hy, if_true]
    exact csInf_le_csInf ⟨E.vlo θ, fun v hv => hv.1.1⟩ hy hsub
  · have : leftInv E β θ y = E.vhi θ := by simp only [leftInv, hy, if_false]
    rw [this]; exact (leftInv_mem E β hθ x).2
end AEL
namespace AEL.PB
open AuctionsExperiments Filter Topology
theorem leftInv_le (E : ValueFamily) (β : ℝ → ℝ → ℝ) {θ : ℝ} {x v : ℝ} (hv : v ∈ E.I θ)
    (hx : x ≤ β θ v) : leftInv E β θ x ≤ v := by
  have hne : ({v | v ∈ E.I θ ∧ x ≤ β θ v} : Set ℝ).Nonempty := ⟨v, hv, hx⟩
  simp only [leftInv, hne, if_true]
  exact csInf_le ⟨E.vlo θ, fun v hv => hv.1.1⟩ ⟨hv, hx⟩
theorem le_bid_leftInv (E : ValueFamily) (β : ℝ → ℝ → ℝ) (hβ : GoodBid E β) {θ : ℝ}
    (hθ : θ ∈ E.Θ) {x : ℝ} (hL : leftInv E β θ x < E.vhi θ) :
    x ≤ β θ (leftInv E β θ x) := by
  set S : Set ℝ := {v | v ∈ E.I θ ∧ x ≤ β θ v} with hS
  have hne : S.Nonempty := by
    by_contra h
    simp only [leftInv, ← hS, h, if_false] at hL
    exact lt_irrefl _ hL
  have hL' : leftInv E β θ x = sInf S := by simp only [leftInv, ← hS, hne, if_true]
  have hLI : leftInv E β θ x ∈ E.I θ := ⟨(leftInv_mem E β hθ x).1, hL⟩
  have hcl : sInf S ∈ closure S := csInf_mem_closure hne ⟨E.vlo θ, fun v hv => hv.1.1⟩
  rw [← hL'] at hcl
  have hcont : ContinuousWithinAt (β θ) S (leftInv E β θ x) :=
    ((hβ θ hθ).1 _ hLI).mono fun v hv => hv.1
  have : (𝓝[S] (leftInv E β θ x)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
  exact ge_of_tendsto hcont (eventually_nhdsWithin_of_forall fun v hv => hv.2)
theorem le_bid_iff (E : ValueFamily) (β : ℝ → ℝ → ℝ) (hβ : GoodBid E β) {θ : ℝ}
    (hθ : θ ∈ E.Θ) {x v : ℝ} (hv : v ∈ E.I θ) : x ≤ β θ v ↔ leftInv E β θ x ≤ v := by
  refine ⟨leftInv_le E β hv, fun h => ?_⟩
  have hL : leftInv E β θ x < E.vhi θ := lt_of_le_of_lt h hv.2
  exact (le_bid_leftInv E β hβ hθ hL).trans
    ((hβ θ hθ).2.1.monotoneOn ⟨(leftInv_mem E β hθ x).1, hL⟩ hv h)
theorem bid_lt_iff (E : ValueFamily) (β : ℝ → ℝ → ℝ) (hβ : GoodBid E β) {θ : ℝ}
    (hθ : θ ∈ E.Θ) {x v : ℝ} (hv : v ∈ E.I θ) : β θ v < x ↔ v < leftInv E β θ x := by
  rw [← not_le, ← not_le, le_bid_iff E β hβ hθ hv]
theorem continuous_of_monotone_Icc (f : ℝ → ℝ) (hf : Monotone f) {p q : ℝ} (hpq : p < q)
    (h1 : ∀ x, f x ∈ Icc p q) (h2 : ∀ y ∈ Ioo p q, ∃ x, f x = y) : Continuous f := by
  let g : ℝ → Icc p q := fun x => ⟨f x, h1 x⟩
  have hg : Monotone g := fun x y hxy => hf hxy
  have hd : DenseRange g := by
    refine Dense.mono (s₁ := {y : Icc p q | y.1 ∈ Ioo p q}) ?_ ?_
    · rintro y hy
      obtain ⟨x, hx⟩ := h2 y.1 hy
      exact ⟨x, Subtype.ext hx⟩
    · rw [Subtype.dense_iff]
      have : ((↑) '' {y : Icc p q | y.1 ∈ Ioo p q} : Set ℝ) = Ioo p q := by
        ext z; constructor
        · rintro ⟨y, hy, rfl⟩; exact hy
        · intro hz; exact ⟨⟨z, Ioo_subset_Icc_self hz⟩, hz, rfl⟩
      rw [this, closure_Ioo hpq.ne]
  exact continuous_subtype_val.comp (hg.continuous_of_denseRange hd)
end AEL.PB
namespace AEL
open AuctionsExperiments Filter Topology
theorem leftInv_bid (E : ValueFamily) (β : ℝ → ℝ → ℝ) (hβ : GoodBid E β) {θ : ℝ}
    (hθ : θ ∈ E.Θ) {v : ℝ} (hv : v ∈ E.I θ) : leftInv E β θ (β θ v) = v := by
  refine le_antisymm (PB.leftInv_le E β hv le_rfl) ?_
  by_contra h
  rw [not_le] at h
  have hLI : leftInv E β θ (β θ v) ∈ E.I θ := ⟨(leftInv_mem E β hθ _).1, h.trans hv.2⟩
  have := (PB.le_bid_iff E β hβ hθ hLI).2 le_rfl
  exact absurd ((hβ θ hθ).2.1 hLI hv h) (not_lt.2 this)
theorem leftInv_continuous (E : ValueFamily) (β : ℝ → ℝ → ℝ) (hβ : GoodBid E β) {θ : ℝ}
    (hθ : θ ∈ E.Θ) : Continuous (leftInv E β θ) :=
  PB.continuous_of_monotone_Icc _ (leftInv_monotone E β hβ hθ) (E.vlo_lt_vhi θ hθ)
    (leftInv_mem E β hθ) fun y hy => ⟨β θ y, leftInv_bid E β hβ hθ (Ioo_subset_Ico_self hy)⟩
theorem leftInv_of_le (E : ValueFamily) (β : ℝ → ℝ → ℝ) (hβ : GoodBid E β) {θ : ℝ}
    (hθ : θ ∈ E.Θ) {x : ℝ} (hx : x ≤ β θ (E.vlo θ)) : leftInv E β θ x = E.vlo θ :=
  le_antisymm (PB.leftInv_le E β (PB.vlo_mem_I E hθ) hx) (leftInv_mem E β hθ x).1
theorem bid_le_extBid_top (E : ValueFamily) (β : ℝ → ℝ → ℝ) (hβ : GoodBid E β) {θ : ℝ}
    (hθ : θ ∈ E.Θ) {v : ℝ} (hv : v ∈ E.I θ) : (β θ v : EReal) ≤ extBid E β θ (E.vhi θ) := by
  simp only [extBid, lt_irrefl, if_false]
  exact le_sSup ⟨v, hv, rfl⟩
theorem leftInv_of_ge (E : ValueFamily) (β : ℝ → ℝ → ℝ) (hβ : GoodBid E β) {θ : ℝ}
    (hθ : θ ∈ E.Θ) {x : ℝ} (hx : extBid E β θ (E.vhi θ) ≤ (x : EReal)) :
    leftInv E β θ x = E.vhi θ := by
  have : ¬ ({v | v ∈ E.I θ ∧ x ≤ β θ v} : Set ℝ).Nonempty := by
    rintro ⟨w, hw, hxw⟩
    obtain ⟨w', hw1, hw2⟩ := exists_between hw.2
    have hw' : w' ∈ E.I θ := ⟨hw.1.trans hw1.le, hw2⟩
    have h1 := (hβ θ hθ).2.1 hw hw' hw1
    have h2 := (bid_le_extBid_top E β hβ hθ hw').trans hx
    have h3 : β θ w' ≤ x := by exact_mod_cast h2
    linarith
  simp only [leftInv, this, if_false]
theorem leftInv_interior (E : ValueFamily) (β : ℝ → ℝ → ℝ) (hβ : GoodBid E β) {θ : ℝ}
    (hθ : θ ∈ E.Θ) {x : ℝ} (h1 : β θ (E.vlo θ) < x) (h2 : (x : EReal) < extBid E β θ (E.vhi θ)) :
    leftInv E β θ x ∈ Ioo (E.vlo θ) (E.vhi θ) ∧ β θ (leftInv E β θ x) = x := by
  simp only [extBid, lt_irrefl, if_false] at h2
  obtain ⟨_, ⟨w, hw, rfl⟩, hxw⟩ := lt_sSup_iff.1 h2
  have hxw' : x < β θ w := EReal.coe_lt_coe_iff.1 hxw
  have hsub : Icc (E.vlo θ) w ⊆ E.I θ := fun u hu => ⟨hu.1, lt_of_le_of_lt hu.2 hw.2⟩
  obtain ⟨v, hv, hvx⟩ := intermediate_value_Icc hw.1 ((hβ θ hθ).1.mono hsub) ⟨h1.le, hxw'.le⟩
  have hvI := hsub hv
  rw [← hvx, leftInv_bid E β hβ hθ hvI]
  refine ⟨⟨lt_of_le_of_ne hv.1 ?_, hvI.2⟩, rfl⟩
  rintro rfl; exact lt_irrefl _ (hvx ▸ h1)
end AEL
namespace AEL
open AuctionsExperiments Filter Topology
theorem extBid_of_lt (E : ValueFamily) (β : ℝ → ℝ → ℝ) {θ v : ℝ} (hv : v < E.vhi θ) :
    extBid E β θ v = (β θ v : EReal) := by
  simp [extBid, hv]
end AEL
namespace AEL.PB
open AuctionsExperiments Filter Topology
theorem valueLaw_Ioo_pos (E : ValueFamily) {θ : ℝ} (hθ : θ ∈ E.Θ) {u v : ℝ}
    (hu : E.vlo θ ≤ u) (hv : v ≤ E.vhi θ) (huv : u < v) : 0 < E.valueLaw θ (Ioo u v) := by
  rw [PB.valueLaw_apply, setLIntegral_pos_iff (PB.f_measurable E hθ).ennreal_ofReal]
  have : Ioo u v ⊆ Function.support (fun v => ENNReal.ofReal (E.f θ v)) ∩ Ioo u v := by
    intro x hx
    refine ⟨?_, hx⟩
    simp only [Function.mem_support, ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact E.f_pos θ hθ x ⟨lt_of_le_of_lt hu hx.1, lt_of_lt_of_le hx.2 hv⟩
  exact lt_of_lt_of_le (by simpa using huv) (measure_mono this)
theorem extBid_top (E : ValueFamily) (β : ℝ → ℝ → ℝ) (θ : ℝ) :
    extBid E β θ (E.vhi θ) = sSup ((fun w => (β θ w : EReal)) '' E.I θ) := by
  simp [extBid]
theorem extBid_monotoneOn_Ici (E : ValueFamily) (β : ℝ → ℝ → ℝ) (hβ : GoodBid E β) {θ : ℝ}
    (hθ : θ ∈ E.Θ) : MonotoneOn (extBid E β θ) (Ici (E.vlo θ)) := by
  intro u hu v hv huv
  by_cases hv' : v < E.vhi θ
  · rw [extBid_of_lt E β hv', extBid_of_lt E β (lt_of_le_of_lt huv hv')]
    exact EReal.coe_le_coe_iff.2
      ((hβ θ hθ).2.1.monotoneOn ⟨hu, lt_of_le_of_lt huv hv'⟩ ⟨hv, hv'⟩ huv)
  · have hv2 : extBid E β θ v = extBid E β θ (E.vhi θ) := by
      simp only [extBid, hv', lt_irrefl, if_false]
    rw [hv2]
    by_cases hu' : u < E.vhi θ
    · rw [extBid_of_lt E β hu']; exact bid_le_extBid_top E β hβ hθ ⟨hu, hu'⟩
    · simp only [extBid, hu', lt_irrefl, if_false, le_refl]
end AEL.PB
namespace AEL
open AuctionsExperiments Filter Topology
theorem extBid_monotoneOn (E : ValueFamily) (β : ℝ → ℝ → ℝ) (hβ : GoodBid E β) {θ : ℝ}
    (hθ : θ ∈ E.Θ) : MonotoneOn (extBid E β θ) (Icc (E.vlo θ) (E.vhi θ)) :=
  (PB.extBid_monotoneOn_Ici E β hβ hθ).mono Icc_subset_Ici_self
theorem extBid_continuousOn (E : ValueFamily) (β : ℝ → ℝ → ℝ) (hβ : GoodBid E β) {θ : ℝ}
    (hθ : θ ∈ E.Θ) : ContinuousOn (extBid E β θ) (Icc (E.vlo θ) (E.vhi θ)) := by
  intro v hv
  have h0 := E.vlo_lt_vhi θ hθ
  rcases lt_or_eq_of_le hv.2 with hlt | heq
  · have h1 : ContinuousWithinAt (fun w => (β θ w : EReal)) (E.I θ) v :=
      continuous_coe_real_ereal.continuousAt.comp_continuousWithinAt ((hβ θ hθ).1 v ⟨hv.1, hlt⟩)
    have h2 : ContinuousWithinAt (extBid E β θ) (E.I θ) v :=
      h1.congr (fun w hw => extBid_of_lt E β hw.2) (extBid_of_lt E β hlt)
    refine h2.mono_of_mem_nhdsWithin ?_
    exact mem_nhdsWithin.2 ⟨Iio (E.vhi θ), isOpen_Iio, hlt, fun x hx => ⟨hx.2.1, hx.1⟩⟩
  · subst heq
    rw [← Ico_insert_right h0.le, continuousWithinAt_insert_self, ContinuousWithinAt,
      nhdsWithin_Ico_eq_nhdsLT h0]
    let g : ℝ → EReal := fun x => extBid E β θ (max x (E.vlo θ))
    have hg : Monotone g := fun x y hxy =>
      PB.extBid_monotoneOn_Ici E β hβ hθ (le_max_right x (E.vlo θ)) (le_max_right y (E.vlo θ))
        (max_le_max hxy le_rfl)
    have hlim := hg.tendsto_nhdsLT (E.vhi θ)
    have himg : g '' Iio (E.vhi θ) = (fun w => (β θ w : EReal)) '' E.I θ := by
      ext z; constructor
      · rintro ⟨x, hx, rfl⟩
        refine ⟨max x (E.vlo θ), ⟨le_max_right _ _, max_lt hx h0⟩, ?_⟩
        simp only [g, extBid_of_lt E β (max_lt hx h0)]
      · rintro ⟨w, hw, rfl⟩
        refine ⟨w, hw.2, ?_⟩
        simp only [g, max_eq_left hw.1, extBid_of_lt E β hw.2]
    rw [himg, ← PB.extBid_top] at hlim
    refine hlim.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT h0] with x hx
    simp only [g, max_eq_left hx.1.le]
theorem cdfOf_bidLaw (E : ValueFamily) (β : ℝ → ℝ → ℝ) (hβ : GoodBid E β) {θ : ℝ}
    (hθ : θ ∈ E.Θ) (x : ℝ) : cdfOf (bidLaw E β θ) x = E.cdf θ (leftInv E β θ x) := by
  have : NullSingletonClass (E.valueLaw θ) := valueLaw_noAtoms E θ
  set L := leftInv E β θ x
  have hT : bidLaw E β θ (Iic x) = ENNReal.ofReal (E.cdf θ L) := by
    rw [PB.bidLaw_apply E β hβ hθ measurableSet_Iic]
    refine le_antisymm ?_ ?_
    · rw [← valueLaw_Iic E hθ L]
      refine measure_mono fun v hv => ?_
      simp only [mem_inter_iff, mem_preimage, mem_Iic] at hv ⊢
      rcases lt_or_eq_of_le hv.1 with h | h
      · exact ((PB.bid_lt_iff E β hβ hθ hv.2).1 h).le
      · have h' : leftInv E β θ (β θ v) = v := leftInv_bid E β hβ hθ hv.2
        rw [h] at h'; exact h'.ge
    · rw [← valueLaw_Iio E hθ L, ← measure_inter_conull (s := Iio L) (PB.valueLaw_compl_I E hθ)]
      refine measure_mono fun v hv => ?_
      exact ⟨((PB.bid_lt_iff E β hβ hθ hv.2).2 hv.1).le, hv.2⟩
  rw [cdfOf, hT, ENNReal.toReal_ofReal (cdf_nonneg E θ L)]
theorem bidLaw_Iic (E : ValueFamily) (β : ℝ → ℝ → ℝ) (hβ : GoodBid E β) {θ : ℝ}
    (hθ : θ ∈ E.Θ) (x : ℝ) :
    bidLaw E β θ (Iic x) = ENNReal.ofReal (cdfOf (bidLaw E β θ) x) := by
  have := bidLaw_isProb E β hβ hθ
  rw [cdfOf, ENNReal.ofReal_toReal (measure_ne_top _ _)]
theorem bidLaw_Iio (E : ValueFamily) (β : ℝ → ℝ → ℝ) (hβ : GoodBid E β) {θ : ℝ}
    (hθ : θ ∈ E.Θ) (x : ℝ) :
    bidLaw E β θ (Iio x) = ENNReal.ofReal (cdfOf (bidLaw E β θ) x) := by
  have : NullSingletonClass (bidLaw E β θ) := bidLaw_noAtoms E β hβ hθ
  rw [← bidLaw_Iic E β hβ hθ, measure_congr Iio_ae_eq_Iic]
end AEL
namespace AEL.PB
open AuctionsExperiments Filter Topology
theorem bid_mem_support (E : ValueFamily) (β : ℝ → ℝ → ℝ) (hβ : GoodBid E β) {θ : ℝ}
    (hθ : θ ∈ E.Θ) {v : ℝ} (hv : v ∈ E.I θ) : β θ v ∈ (bidLaw E β θ).support := by
  rw [Measure.mem_support_iff_forall]
  intro U hU
  refine lt_of_lt_of_le ?_ (measure_mono (interior_subset (s := U)))
  have hU' : interior U ∈ 𝓝 (β θ v) := interior_mem_nhds.2 hU
  rw [bidLaw_apply E β hβ hθ isOpen_interior.measurableSet]
  have h1 : β θ ⁻¹' interior U ∈ 𝓝[E.I θ] v := (hβ θ hθ).1 v hv hU'
  have h2 : β θ ⁻¹' interior U ∈ 𝓝[≥] v := by
    rw [← nhdsWithin_Ico_eq_nhdsGE hv.2]
    exact nhdsWithin_mono _ (fun w (hw : w ∈ Ico v (E.vhi θ)) =>
      (⟨hv.1.trans hw.1, hw.2⟩ : w ∈ E.I θ)) h1
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGE_iff_exists_Ico_subset.1 h2
  have hsub2 : Ioo v (min u (E.vhi θ)) ⊆ β θ ⁻¹' interior U ∩ E.I θ := fun w hw =>
    ⟨hsub (show w ∈ Ico v u from ⟨hw.1.le, lt_of_lt_of_le hw.2 (min_le_left _ _)⟩), hv.1.trans hw.1.le,
      lt_of_lt_of_le hw.2 (min_le_right _ _)⟩
  exact lt_of_lt_of_le (valueLaw_Ioo_pos E hθ hv.1 (min_le_right u (E.vhi θ))
    (lt_min hu hv.2)) (measure_mono hsub2)
theorem support_le_top (E : ValueFamily) (β : ℝ → ℝ → ℝ) (hβ : GoodBid E β) {θ : ℝ}
    (hθ : θ ∈ E.Θ) {b : ℝ} (hb : b ∈ (bidLaw E β θ).support) :
    (b : EReal) ≤ extBid E β θ (E.vhi θ) := by
  by_contra h
  rw [not_le] at h
  obtain ⟨d, hd1, hd2⟩ := EReal.lt_iff_exists_real_btwn.1 h
  have hbd : ∀ w ∈ E.I θ, β θ w ≤ d := fun w hw =>
    EReal.coe_le_coe_iff.1 ((bid_le_extBid_top E β hβ hθ hw).trans hd1.le)
  have h0 := bidLaw_Ioi_of_bound E β hβ hθ d hbd
  exact (Measure.notMem_support_iff_exists.2
    ⟨Ioi d, Ioi_mem_nhds (EReal.coe_lt_coe_iff.1 hd2), h0⟩) hb
end AEL.PB
namespace AEL
open AuctionsExperiments Filter Topology
theorem rightInv_bidLaw (E : ValueFamily) (β : ℝ → ℝ → ℝ) (hβ : GoodBid E β) {θ : ℝ}
    (hθ : θ ∈ E.Θ) {u : ℝ} (hu : u ∈ Icc (E.vlo θ) (E.vhi θ)) :
    rightInv (bidLaw E β θ) (E.cdf θ u) = extBid E β θ u := by
  set G := bidLaw E β θ
  have hiff : ∀ b : ℝ, cdfOf G b ≤ E.cdf θ u ↔ leftInv E β θ b ≤ u := fun b => by
    rw [cdfOf_bidLaw E β hβ hθ]
    exact (cdf_strictMonoOn E hθ).le_iff_le (leftInv_mem E β hθ b) hu
  have hvlo := PB.vlo_mem_I E hθ
  have hne : ({b | b ∈ G.support ∧ cdfOf G b ≤ E.cdf θ u} : Set ℝ).Nonempty :=
    ⟨β θ (E.vlo θ), PB.bid_mem_support E β hβ hθ hvlo,
      (hiff _).2 ((leftInv_bid E β hβ hθ hvlo).symm ▸ hu.1)⟩
  simp only [rightInv, hne, if_true]
  rcases lt_or_eq_of_le hu.2 with hlt | heq
  · have huI : u ∈ E.I θ := ⟨hu.1, hlt⟩
    rw [extBid_of_lt E β hlt]
    refine le_antisymm (sSup_le ?_) (le_sSup ⟨β θ u, ⟨PB.bid_mem_support E β hβ hθ huI,
      (hiff _).2 (leftInv_bid E β hβ hθ huI).le⟩, rfl⟩)
    rintro _ ⟨b, hb, rfl⟩
    exact EReal.coe_le_coe_iff.2 ((PB.le_bid_iff E β hβ hθ huI).2 ((hiff b).1 hb.2))
  · subst heq
    refine le_antisymm (sSup_le ?_) ?_
    · rintro _ ⟨b, hb, rfl⟩
      exact PB.support_le_top E β hβ hθ hb.1
    · rw [PB.extBid_top]
      refine sSup_le_sSup ?_
      rintro _ ⟨w, hw, rfl⟩
      exact ⟨β θ w, ⟨PB.bid_mem_support E β hβ hθ hw, (hiff _).2 (leftInv_mem E β hθ _).2⟩, rfl⟩
theorem lemma_1 (E : ValueFamily) (b b' : ℝ → ℝ → ℝ)
    (hb : ∀ θ ∈ E.Θ, ContinuousOn (b θ) (E.I θ) ∧ StrictMonoOn (b θ) (E.I θ) ∧
      ∀ v ∈ E.I θ, 0 ≤ b θ v)
    (hb' : ∀ θ ∈ E.Θ, ContinuousOn (b' θ) (E.I θ) ∧ StrictMonoOn (b' θ) (E.I θ) ∧
      ∀ v ∈ E.I θ, 0 ≤ b' θ v) :
    MoreAccurate E.Θ (bidLaw E b) (bidLaw E b') ↔
      ∀ θ ∈ E.Θ, ∀ θ' ∈ E.Θ, θ' < θ → ∀ x : ℝ, 0 ≤ x →
        extBid E b θ' (leftInv E b' θ' x) ≤ extBid E b θ (leftInv E b' θ x) := by
  have key : ∀ θ ∈ E.Θ, ∀ x : ℝ,
      rightInv (bidLaw E b θ) (cdfOf (bidLaw E b' θ) x) = extBid E b θ (leftInv E b' θ x) :=
    fun θ hθ x => by
      rw [cdfOf_bidLaw E b' hb' hθ, rightInv_bidLaw E b hb hθ (leftInv_mem E b' hθ x)]
  unfold MoreAccurate
  constructor
  · intro h θ hθ θ' hθ' hlt x hx
    rw [← key θ hθ, ← key θ' hθ']; exact h θ hθ θ' hθ' hlt x hx
  · intro h θ hθ θ' hθ' hlt x hx
    rw [key θ hθ, key θ' hθ']; exact h θ hθ θ' hθ' hlt x hx
theorem LRle_setwise {μ ν : Measure ℝ} (h : LRle μ ν) {A B : Set ℝ} (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hAB : ∀ x ∈ A, ∀ y ∈ B, x ≤ y) : μ B * ν A ≤ μ A * ν B := by
  obtain ⟨ρ, g, k, hg, hk, rfl, rfl, hgk⟩ := h
  rw [withDensity_apply _ hA, withDensity_apply _ hB, withDensity_apply _ hA,
    withDensity_apply _ hB]
  calc (∫⁻ y in B, g y ∂ρ) * ∫⁻ x in A, k x ∂ρ
      = ∫⁻ y in B, ∫⁻ x in A, g y * k x ∂ρ ∂ρ := by
        rw [← lintegral_mul_const _ hg]
        refine lintegral_congr fun y => ?_
        rw [lintegral_const_mul _ hk]
    _ ≤ ∫⁻ y in B, ∫⁻ x in A, g x * k y ∂ρ ∂ρ :=
        setLIntegral_mono' hB fun y hy => setLIntegral_mono' hA fun x hx => hgk x y (hAB x hx y hy)
    _ = (∫⁻ x in A, g x ∂ρ) * ∫⁻ y in B, k y ∂ρ := by
        rw [← lintegral_const_mul _ hk]
        refine lintegral_congr fun y => ?_
        rw [lintegral_mul_const _ hg]
theorem LRle_Iic {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : LRle μ ν) (x : ℝ) : ν (Iic x) ≤ μ (Iic x) := by
  have h1 := LRle_setwise (A := Iic x) (B := Ioi x) h measurableSet_Iic measurableSet_Ioi
    (fun a ha b hb => le_trans (mem_Iic.1 ha) (mem_Ioi.1 hb).le)
  rw [← compl_Iic, prob_compl_eq_one_sub measurableSet_Iic,
    prob_compl_eq_one_sub measurableSet_Iic] at h1
  have ha : μ (Iic x) ≤ 1 := prob_le_one
  have hc : ν (Iic x) ≤ 1 := prob_le_one
  calc ν (Iic x) = ((1 - μ (Iic x)) + μ (Iic x)) * ν (Iic x) := by
        rw [tsub_add_cancel_of_le ha, one_mul]
    _ = (1 - μ (Iic x)) * ν (Iic x) + μ (Iic x) * ν (Iic x) := add_mul _ _ _
    _ ≤ μ (Iic x) * (1 - ν (Iic x)) + μ (Iic x) * ν (Iic x) := add_le_add h1 le_rfl
    _ = μ (Iic x) := by rw [← mul_add, tsub_add_cancel_of_le hc, mul_one]
end AEL
open AuctionsExperiments
theorem AEC1_rankPhi_pos_aux (n : ℕ) (i : Fin n) (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) :
    0 < rankPhi n i x := by
  unfold rankPhi
  have h1 : (0:ℝ) < 1 - x := by linarith [hx.2]
  have hx0 : (0:ℝ) < x := hx.1
  positivity
theorem AEC1_rankPhi_tp2_aux (n : ℕ) (i j : Fin n) (hij : i < j) (x y : ℝ) (hx : 0 ≤ x)
    (hxy : x ≤ y) (hy : y ≤ 1) :
    rankPhi n i x * rankPhi n j y ≤ rankPhi n i y * rankPhi n j x := by
  unfold rankPhi
  obtain ⟨d, hd⟩ : ∃ d, j.val = i.val + d := ⟨j.val - i.val, by omega⟩
  have hai : n - 1 - i.val = (n - 1 - j.val) + d := by have := j.isLt; omega
  set ci : ℝ := (n.factorial : ℝ) / ((n - 1 - i.val).factorial * i.val.factorial)
  set cj : ℝ := (n.factorial : ℝ) / ((n - 1 - j.val).factorial * j.val.factorial)
  have hci : 0 ≤ ci := by positivity
  have hcj : 0 ≤ cj := by positivity
  set a := n - 1 - j.val
  rw [hai, hd]
  have hx1 : 0 ≤ 1 - x := by linarith
  have hy1 : 0 ≤ 1 - y := by linarith
  have hy0 : 0 ≤ y := le_trans hx hxy
  have key : (x * (1 - y)) ^ d ≤ (y * (1 - x)) ^ d := by
    apply pow_le_pow_left₀ (mul_nonneg hx hy1)
    nlinarith
  have K : 0 ≤ ci * cj * x ^ a * y ^ a * (1 - x) ^ i.val * (1 - y) ^ i.val := by positivity
  have := mul_le_mul_of_nonneg_left key K
  calc ci * x ^ (a + d) * (1 - x) ^ i.val * (cj * y ^ a * (1 - y) ^ (i.val + d))
      = ci * cj * x ^ a * y ^ a * (1 - x) ^ i.val * (1 - y) ^ i.val * (x * (1 - y)) ^ d := by
        rw [mul_pow]; ring
    _ ≤ ci * cj * x ^ a * y ^ a * (1 - x) ^ i.val * (1 - y) ^ i.val * (y * (1 - x)) ^ d := this
    _ = ci * y ^ (a + d) * (1 - y) ^ i.val * (cj * x ^ a * (1 - x) ^ (i.val + d)) := by
        rw [mul_pow]; ring
theorem AEC1_ratio_anti (n : ℕ) (hn : 2 ≤ n) (i : Fin n) (x y : ℝ) (hx : 0 < x) (hxy : x ≤ y)
    (hy : y < 1) :
    rankProb n i y / rankProb n ⟨0, by omega⟩ y ≤ rankProb n i x / rankProb n ⟨0, by omega⟩ x := by
  have hxI : x ∈ Ioo (0:ℝ) 1 := ⟨hx, by linarith⟩
  have hyI : y ∈ Ioo (0:ℝ) 1 := ⟨by linarith, hy⟩
  set i0 : Fin n := ⟨0, by omega⟩
  have hS : ∀ z ∈ Ioo (0:ℝ) 1, 0 < ∑ j, rankPhi n j z := fun z hz =>
    lt_of_lt_of_le (AEC1_rankPhi_pos_aux n i0 z hz) (Finset.single_le_sum
      (f := fun j => rankPhi n j z) (fun j _ => (AEC1_rankPhi_pos_aux n j z hz).le)
      (Finset.mem_univ i0))
  have hr : ∀ z ∈ Ioo (0:ℝ) 1, rankProb n i z / rankProb n i0 z = rankPhi n i z / rankPhi n i0 z := by
    intro z hz
    unfold rankProb
    rw [div_div_div_cancel_right₀ (hS z hz).ne']
  rw [hr x hxI, hr y hyI, div_le_div_iff₀ (AEC1_rankPhi_pos_aux n i0 y hyI)
    (AEC1_rankPhi_pos_aux n i0 x hxI)]
  rcases eq_or_lt_of_le (show i0 ≤ i from Fin.mk_le_mk.mpr (Nat.zero_le _) |>.trans_eq rfl) with h | h
  · rw [← h]; exact le_of_eq (mul_comm _ _)
  · have := AEC1_rankPhi_tp2_aux n i0 i h x y hx.le hxy (by linarith)
    linarith [mul_comm (rankPhi n i y) (rankPhi n i0 x), mul_comm (rankPhi n i0 x) (rankPhi n i y)]
theorem solution (E : ValueFamily) (hE : E.MLRP) (n : ℕ) (hn : 2 ≤ n)
    (ψ : Fin n → (Fin n → ℝ) → ℝ) (hψ : IsStandardAuction ψ) (tb : TieBreak n)
    (β : ℝ → ℝ → ℝ) (hβ : IsSymMonoEq E n ψ tb β) (hG : FamilyMLRP E.Θ (bidLaw E β))
    (θ θ' : ℝ) (hθ : θ ∈ E.Θ) (hθ' : θ' ∈ E.Θ) (hlt : θ' < θ) (b : ℝ)
    (hb₁ : β θ (E.vlo θ) < b) (hb₂ : (b : EReal) < extBid E β θ' (E.vhi θ')) (i : Fin n) :
    rankProb n i (E.cdf θ' (leftInv E β θ' b)) /
        rankProb n ⟨0, by omega⟩ (E.cdf θ' (leftInv E β θ' b)) ≤
      rankProb n i (E.cdf θ (leftInv E β θ b)) /
        rankProb n ⟨0, by omega⟩ (E.cdf θ (leftInv E β θ b)) := by
  have hgood : AEL.GoodBid E β := fun t ht => ⟨(hβ t ht).1, (hβ t ht).2.1, (hβ t ht).2.2.1⟩
  have hle : E.cdf θ (leftInv E β θ b) ≤ E.cdf θ' (leftInv E β θ' b) := by
    rw [← AEL.cdfOf_bidLaw E β hgood hθ, ← AEL.cdfOf_bidLaw E β hgood hθ']
    haveI := AEL.bidLaw_isProb E β hgood hθ
    haveI := AEL.bidLaw_isProb E β hgood hθ'
    have h := AEL.LRle_Iic (hG θ hθ θ' hθ' hlt) b
    rw [AEL.bidLaw_Iic E β hgood hθ, AEL.bidLaw_Iic E β hgood hθ'] at h
    rw [AEL.cdfOf_bidLaw E β hgood hθ'] at h ⊢
    rw [AEL.cdfOf_bidLaw E β hgood hθ] at h ⊢
    exact (ENNReal.ofReal_le_ofReal_iff (AEL.cdf_nonneg E _ _)).mp h
  have hlt1 : E.cdf θ' (leftInv E β θ' b) < 1 := by
    by_cases hb0 : b ≤ β θ' (E.vlo θ')
    · rw [AEL.leftInv_of_le E β hgood hθ' hb0, AEL.cdf_of_le_vlo E hθ' le_rfl]; exact one_pos
    · push Not at hb0
      exact AEL.cdf_lt_one E hθ' (AEL.leftInv_interior E β hgood hθ' hb0 hb₂).1.2
  have hpos : 0 < E.cdf θ (leftInv E β θ b) := by
    by_cases htop : extBid E β θ (E.vhi θ) ≤ (b : EReal)
    · exfalso
      rw [AEL.leftInv_of_ge E β hgood hθ htop, AEL.cdf_of_vhi_le E hθ le_rfl] at hle
      linarith
    · push Not at htop
      exact AEL.cdf_pos E hθ (AEL.leftInv_interior E β hgood hθ hb₁ htop).1.1
  exact AEC1_ratio_anti n hn i _ _ hpos hle hlt1
