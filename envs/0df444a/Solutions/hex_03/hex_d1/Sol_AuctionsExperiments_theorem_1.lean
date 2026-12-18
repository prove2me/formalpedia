-- Prove2me | solution 1 for AuctionsExperiments.theorem_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T06:10:55.93773+00:00
-- url     : https://prove2.me/submissions/3baf1cca-375d-4d53-9008-81453a026d34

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
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace AEL.PR
open AuctionsExperiments
theorem rank_val_zero {n : ℕ} (tb : TieBreak n) (b : Fin n → ℝ) (i : Fin n)
    (h : ∀ j, j ≠ i → b j < b i) : (tb.rank b i).val = 0 := by
  by_contra hne
  set j := (tb.rank b).symm ⟨0, by omega⟩ with hj
  have hji : j ≠ i := by
    intro h'
    apply hne
    have : tb.rank b j = ⟨0, by omega⟩ := by simp [hj]
    rw [h'] at this; rw [this]
  have := tb.consistent b i j (h j hji)
  have h0 : tb.rank b j = ⟨0, by omega⟩ := by simp [hj]
  rw [h0] at this
  exact absurd this (by simp [Fin.lt_def])
theorem rank_val_ne_zero {n : ℕ} (tb : TieBreak n) (b : Fin n → ℝ) (i j : Fin n)
    (h : b i < b j) : (tb.rank b i).val ≠ 0 := by
  have := tb.consistent b j i h
  rw [Fin.lt_def] at this
  omega
theorem rank_val_last {n : ℕ} (tb : TieBreak n) (b : Fin n → ℝ) (i : Fin n)
    (h : ∀ j, j ≠ i → b i < b j) : (tb.rank b i).val + 1 = n := by
  have hi := (tb.rank b i).isLt
  by_contra hne
  set j := (tb.rank b).symm ⟨n - 1, by omega⟩ with hj
  have h0 : tb.rank b j = ⟨n - 1, by omega⟩ := by simp [hj]
  have hji : j ≠ i := by
    intro h'
    apply hne
    rw [h'] at h0; rw [h0]; simp; omega
  have := tb.consistent b j i (h j hji)
  rw [h0, Fin.lt_def] at this
  simp at this
  omega
theorem orderStat_one_of_max {n : ℕ} (b : Fin n → ℝ) (i : Fin n)
    (h : ∀ j, j ≠ i → b j < b i) : orderStat b 1 = b i := by
  have hn : 1 ≤ n := by have := i.isLt; omega
  unfold orderStat
  rw [dif_pos ⟨le_refl 1, hn⟩]
  set k := Tuple.sort b ⟨n - 1, by omega⟩ with hk
  by_contra hne
  have hki : k ≠ i := fun h' => hne (by rw [h'])
  have hlt := h k hki
  have hmono := Tuple.monotone_sort b
  set m := (Tuple.sort b).symm i
  have hm : m ≤ ⟨n - 1, by omega⟩ := by rw [Fin.le_def]; simp; omega
  have := hmono hm
  simp only [Function.comp_apply, m, Equiv.apply_symm_apply] at this
  linarith
theorem orderStat_n_of_min {n : ℕ} (b : Fin n → ℝ) (i : Fin n)
    (h : ∀ j, j ≠ i → b i < b j) : orderStat b n = b i := by
  have hn : 1 ≤ n := by have := i.isLt; omega
  unfold orderStat
  rw [dif_pos ⟨hn, le_refl n⟩]
  set k := Tuple.sort b ⟨n - n, by omega⟩ with hk
  by_contra hne
  have hki : k ≠ i := fun h' => hne (by rw [h'])
  have hlt := h k hki
  have hmono := Tuple.monotone_sort b
  set m := (Tuple.sort b).symm i
  have hm : (⟨n - n, by omega⟩ : Fin n) ≤ m := by rw [Fin.le_def]; simp
  have := hmono hm
  simp only [Function.comp_apply, m, Equiv.apply_symm_apply] at this
  linarith
theorem envelope_integral {U P : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hP : Continuous P)
    (hPm : Monotone P) (hP0 : ∀ x, 0 ≤ P x) (hP1 : ∀ x, P x ≤ 1)
    (hU : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y →
      (y - x) * P x ≤ U y - U x ∧ U y - U x ≤ (y - x) * P y) (ha : U a = 0) :
    U b = ∫ t in a..b, P t := by
  set D : ℝ → ℝ := fun x => U x - ∫ t in a..x, P t with hD
  have hint : ∀ x y : ℝ, IntervalIntegrable P volume x y := fun x y => hP.intervalIntegrable x y
  have key : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y → |D y - D x| ≤ (y - x) * (P y - P x) := by
    intro x hx y hy hxy
    have h1 : (∫ t in a..y, P t) - ∫ t in a..x, P t = ∫ t in x..y, P t :=
      intervalIntegral.integral_interval_sub_left (hint a y) (hint a x)
    have h2 : ∫ t in x..y, P x ≤ ∫ t in x..y, P t :=
      intervalIntegral.integral_mono_on hxy intervalIntegrable_const (hint x y)
        (fun t ht => hPm ht.1)
    have h3 : ∫ t in x..y, P t ≤ ∫ t in x..y, P y :=
      intervalIntegral.integral_mono_on hxy (hint x y) intervalIntegrable_const
        (fun t ht => hPm ht.2)
    rw [intervalIntegral.integral_const, smul_eq_mul] at h2 h3
    obtain ⟨hu1, hu2⟩ := hU x hx y hy hxy
    simp only [hD]
    rw [abs_le]
    constructor <;> nlinarith
  have key' : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |D y - D x| ≤ |y - x| := by
    intro x hx y hy
    rcases le_total x y with hxy | hxy
    · have := key x hx y hy hxy
      rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ y - x)]
      have := hP1 y; have := hP0 x
      nlinarith
    · have := key y hy x hx hxy
      rw [abs_sub_comm, abs_sub_comm y x, abs_of_nonneg (by linarith : (0:ℝ) ≤ x - y)]
      have := hP1 x; have := hP0 y
      nlinarith
  have hcont : ContinuousOn D (Icc a b) := by
    intro x hx
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    refine ⟨ε, hε, fun {y} hy hyx => ?_⟩
    rw [Real.dist_eq] at hyx ⊢
    exact lt_of_le_of_lt (key' x hx y hy) hyx
  have hderiv : ∀ x ∈ Ico a b, HasDerivWithinAt D 0 (Ici x) x := by
    intro x hx
    rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro c hc
    have e1 : ∀ᶠ y in nhdsWithin x (Ici x), y ∈ Ici x := self_mem_nhdsWithin
    have e2 : ∀ᶠ y in nhdsWithin x (Ici x), y < b :=
      nhdsWithin_le_nhds (Iio_mem_nhds hx.2)
    have e3 : ∀ᶠ y in nhdsWithin x (Ici x), P y ∈ Metric.ball (P x) c :=
      nhdsWithin_le_nhds ((hP.tendsto x).eventually (Metric.ball_mem_nhds _ hc))
    filter_upwards [e1, e2, e3] with y hy1 hy2 hy3
    have hy1 : x ≤ y := hy1
    rw [Metric.mem_ball, Real.dist_eq] at hy3
    have hk := key x ⟨hx.1, hx.2.le⟩ y ⟨hx.1.trans hy1, hy2.le⟩ hy1
    simp only [smul_zero, sub_zero, Real.norm_eq_abs]
    rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ y - x)]
    have : P y - P x ≤ c := (abs_lt.mp hy3).2.le
    calc |D y - D x| ≤ (y - x) * (P y - P x) := hk
      _ ≤ (y - x) * c := mul_le_mul_of_nonneg_left this (by linarith)
      _ = c * (y - x) := by ring
  have := constant_of_has_deriv_right_zero hcont hderiv b ⟨hab, le_refl b⟩
  simp only [hD, intervalIntegral.integral_same, sub_zero, ha] at this
  linarith
theorem upd_isProb {n : ℕ} (F : Measure ℝ) [IsProbabilityMeasure F] (i : Fin n) (v : ℝ)
    (j : Fin n) : IsProbabilityMeasure (Function.update (fun _ : Fin n => F) i (Measure.dirac v) j) := by
  rcases eq_or_ne j i with rfl | h
  · rw [Function.update_self]; infer_instance
  · rw [Function.update_of_ne h]; infer_instance
theorem iidGiven_box {n : ℕ} (F : Measure ℝ) [IsProbabilityMeasure F] (i : Fin n) (v : ℝ)
    (s : Set ℝ) :
    iidGiven F i v (Set.univ.pi (Function.update (fun _ => s) i univ)) = F s ^ (n - 1) := by
  have := upd_isProb F i v
  unfold iidGiven
  rw [Measure.pi_pi]
  have : ∀ j, (Function.update (fun _ : Fin n => F) i (Measure.dirac v) j)
      (Function.update (fun _ => s) i univ j) = Function.update (fun _ => F s) i 1 j := by
    intro j
    rcases eq_or_ne j i with rfl | h
    · simp
    · simp [Function.update_of_ne h]
  simp_rw [this]
  rw [Finset.prod_update_of_mem (Finset.mem_univ i), one_mul, Finset.prod_const]
  congr 1
  rw [Finset.card_sdiff_of_subset (by simp)]
  simp
theorem iidGiven_ae {n : ℕ} (F : Measure ℝ) [IsProbabilityMeasure F] (i : Fin n) (v : ℝ)
    (S : Set ℝ) (hS : F Sᶜ = 0) :
    ∀ᵐ w ∂ iidGiven F i v, w i = v ∧ ∀ j, j ≠ i → w j ∈ S := by
  have := upd_isProb F i v
  have h1 : ∀ᵐ w ∂ iidGiven F i v, w i = v := by
    rw [ae_iff]
    have := Measure.pi_eval_preimage_null (Function.update (fun _ : Fin n => F) i (Measure.dirac v))
      (i := i) (s := {v}ᶜ) (by simp)
    exact this
  have h2 : ∀ᵐ w ∂ iidGiven F i v, ∀ j, j ≠ i → w j ∈ S := by
    rw [ae_all_iff]
    intro j
    rcases eq_or_ne j i with rfl | hj
    · exact Filter.Eventually.of_forall (fun w h => absurd rfl h)
    · have : ∀ᵐ w ∂ iidGiven F i v, w j ∈ S := by
        rw [ae_iff]
        exact Measure.pi_eval_preimage_null
          (Function.update (fun _ : Fin n => F) i (Measure.dirac v)) (i := j) (s := Sᶜ) (by
          rw [Function.update_of_ne hj]; exact hS)
      filter_upwards [this] with w hw _ using hw
  filter_upwards [h1, h2] with w hw1 hw2 using ⟨hw1, hw2⟩
theorem lintegral_iidGiven_eq_insertNth {m : ℕ} (F : Measure ℝ) [IsProbabilityMeasure F]
    (i : Fin (m + 1)) (v : ℝ) (f : (Fin (m + 1) → ℝ) → ℝ≥0∞) :
    ∫⁻ w, f w ∂ iidGiven F i v = ∫⁻ y, f (i.insertNth v y) ∂ Measure.pi (fun _ : Fin m => F) := by
  have := upd_isProb F i v
  have hmp := (measurePreserving_piFinSuccAbove
    (Function.update (fun _ : Fin (m + 1) => F) i (Measure.dirac v)) i).symm
  unfold iidGiven
  rw [← hmp.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
  have hpi : (fun j : Fin m => Function.update (fun _ : Fin (m + 1) => F) i (Measure.dirac v)
      (i.succAbove j)) = fun _ => F := by
    funext j; rw [Function.update_of_ne (Fin.succAbove_ne i j)]
  rw [hpi, Function.update_self, Measure.dirac_prod,
    (measurableEmbedding_prodMk_left v).lintegral_map]
  rfl
theorem lintegral_iidGiven_indep {n : ℕ} (F : Measure ℝ) [IsProbabilityMeasure F] (i : Fin n)
    (f : (Fin n → ℝ) → ℝ≥0∞) (hf : ∀ w t, f (Function.update w i t) = f w) (v v' : ℝ) :
    ∫⁻ w, f w ∂ iidGiven F i v = ∫⁻ w, f w ∂ iidGiven F i v' := by
  cases n with
  | zero => exact i.elim0
  | succ m =>
    rw [lintegral_iidGiven_eq_insertNth, lintegral_iidGiven_eq_insertNth]
    congr 1
    funext y
    have : (i.insertNth v' y : Fin (m + 1) → ℝ) = Function.update (i.insertNth v y) i v' :=
      (Fin.update_insertNth (α := fun _ => ℝ) i v v' y).symm
    rw [this, hf]
section Mech
variable (E : ValueFamily) {θ : ℝ} (hθ : θ ∈ E.Θ)
include hθ in
theorem good_ae {n : ℕ} (i : Fin n) (v c : ℝ) :
    ∀ᵐ w ∂ iidGiven (E.valueLaw θ) i v,
      w i = v ∧ ∀ j, j ≠ i → w j ∈ Ioo (E.vlo θ) (E.vhi θ) \ {c} := by
  have := valueLaw_isProb E hθ
  have : NullSingletonClass (E.valueLaw θ) := valueLaw_noAtoms E θ
  apply iidGiven_ae
  rw [compl_sdiff, measure_union_null_iff]
  exact ⟨measure_singleton c, valueLaw_compl_Ioo E hθ⟩
def box {n : ℕ} (i : Fin n) (c : ℝ) : Set (Fin n → ℝ) :=
  Set.univ.pi (Function.update (fun _ => Iio c) i univ)
theorem mem_box {n : ℕ} (i : Fin n) (c : ℝ) (w : Fin n → ℝ) :
    w ∈ box i c ↔ ∀ j, j ≠ i → w j < c := by
  simp only [box, Set.mem_univ_pi]
  constructor
  · intro h j hj
    have := h j
    rwa [Function.update_of_ne hj] at this
  · intro h j
    rcases eq_or_ne j i with rfl | hj
    · simp
    · rw [Function.update_of_ne hj]; exact h j hj
theorem measurableSet_box {n : ℕ} (i : Fin n) (c : ℝ) : MeasurableSet (box i c) := by
  refine MeasurableSet.univ_pi (fun j => ?_)
  rcases eq_or_ne j i with rfl | hj
  · simp
  · rw [Function.update_of_ne hj]; exact measurableSet_Iio
include hθ in
theorem measure_box {n : ℕ} (i : Fin n) (v c : ℝ) :
    iidGiven (E.valueLaw θ) i v (box i c) = ENNReal.ofReal (E.cdf θ c) ^ (n - 1) := by
  have := valueLaw_isProb E hθ
  rw [box, iidGiven_box, valueLaw_Iio E hθ]
theorem bid_lt_of_lt {β : ℝ → ℝ} (hm : StrictMonoOn β (E.I θ)) {x y : ℝ}
    (hx : x ∈ Ioo (E.vlo θ) (E.vhi θ)) (hy : y ∈ E.I θ) (h : x < y) : β x < β y :=
  hm (Ioo_subset_Ico_self hx) hy h
theorem bid_gt_of_gt {β : ℝ → ℝ} (hm : StrictMonoOn β (E.I θ)) {x y : ℝ}
    (hx : x ∈ Ioo (E.vlo θ) (E.vhi θ)) (hy : y ∈ E.I θ) (h : y < x) : β y < β x :=
  hm hy (Ioo_subset_Ico_self hx) h
include hθ in
theorem gain_eq {n : ℕ} (ψ : Fin n → (Fin n → ℝ) → ℝ) (tb : TieBreak n) {β : ℝ → ℝ}
    (hm : StrictMonoOn β (E.I θ)) (i : Fin n) (v : ℝ) {w₀ : ℝ} (hw₀ : w₀ ∈ E.I θ) :
    gain (standardMech ψ tb 1) privateVal (iidGiven (E.valueLaw θ) i v) β i (β w₀) =
      ENNReal.ofReal v * ENNReal.ofReal (E.cdf θ w₀) ^ (n - 1) := by
  unfold gain
  rw [← measure_box E hθ i v w₀, ← lintegral_indicator_const (measurableSet_box i w₀)]
  apply lintegral_congr_ae
  filter_upwards [good_ae E hθ i v w₀] with w ⟨hwi, hw⟩
  by_cases hB : ∀ j, j ≠ i → w j < w₀
  · have hwin : (tb.rank (bidProfile β w i (β w₀)) i).val = 0 := by
      apply rank_val_zero
      intro j hj
      simp only [bidProfile, Function.update_of_ne hj, Function.update_self]
      exact bid_lt_of_lt E hm (hw j hj).1 hw₀ (hB j hj)
    rw [Set.indicator_of_mem ((mem_box i w₀ w).2 hB), Set.indicator_of_mem]
    · simp [privateVal, hwi]
    · show (tb.rank (bidProfile β w i (β w₀)) i).val < 1
      omega
  · simp only [not_forall, not_lt] at hB
    obtain ⟨j, hj, hle⟩ := hB
    have hlt : w₀ < w j := lt_of_le_of_ne hle (fun h => (hw j hj).2 h.symm)
    have hlose : (tb.rank (bidProfile β w i (β w₀)) i).val ≠ 0 := by
      apply rank_val_ne_zero tb _ i j
      simp only [bidProfile, Function.update_of_ne hj, Function.update_self]
      exact bid_gt_of_gt E hm (hw j hj).1 hw₀ hlt
    rw [Set.indicator_of_notMem (fun h => by
        have : (tb.rank (bidProfile β w i (β w₀)) i).val < 1 := h
        omega), Set.indicator_of_notMem (fun h => by
        have := (mem_box i w₀ w).1 h j hj; linarith)]
include hθ in
theorem cost_zero {n : ℕ} (ψ : Fin n → (Fin n → ℝ) → ℝ) (hψ : IsStandardAuction ψ)
    (tb : TieBreak n) {β : ℝ → ℝ} (hm : StrictMonoOn β (E.I θ)) (h0 : ∀ v ∈ E.I θ, 0 ≤ β v)
    (i : Fin n) (v : ℝ) :
    cost (standardMech ψ tb 1) (iidGiven (E.valueLaw θ) i v) β i 0 = 0 := by
  have hlo : E.vlo θ ∈ E.I θ := ⟨le_refl _, E.vlo_lt_vhi θ hθ⟩
  have hb0 := h0 _ hlo
  unfold cost
  rw [← lintegral_zero]
  apply lintegral_congr_ae
  filter_upwards [good_ae E hθ i v 0] with w ⟨_, hw⟩
  set b := bidProfile β w i 0 with hb
  have hpos : ∀ j, j ≠ i → b i < b j := by
    intro j hj
    simp only [hb, bidProfile, Function.update_of_ne hj, Function.update_self]
    exact lt_of_le_of_lt hb0 (bid_gt_of_gt E hm (hw j hj).1 hlo (hw j hj).1.1)
  have hnn : ∀ j, 0 ≤ b j := by
    intro j
    rcases eq_or_ne j i with rfl | hj
    · simp [hb, bidProfile]
    · have := hpos j hj
      have h2 : b i = 0 := by simp [hb, bidProfile]
      linarith
  have hlast := rank_val_last tb b i hpos
  have hos : orderStat b ((tb.rank b i).val + 1) = 0 := by
    rw [hlast, orderStat_n_of_min b i hpos]; simp [hb, bidProfile]
  show ENNReal.ofReal (ψ (tb.rank b i) b) = 0
  rw [hψ.2.2.2.2 _ b hnn hos, ENNReal.ofReal_zero]
include hθ in
theorem cost_fp {n : ℕ} (tb : TieBreak n) {β : ℝ → ℝ} (hm : StrictMonoOn β (E.I θ))
    (h0 : ∀ v ∈ E.I θ, 0 ≤ β v) (i : Fin n) (v : ℝ) {w₀ : ℝ} (hw₀ : w₀ ∈ E.I θ) :
    cost (standardMech (kthPrice n 1) tb 1) (iidGiven (E.valueLaw θ) i v) β i (β w₀) =
      ENNReal.ofReal (β w₀ * E.cdf θ w₀ ^ (n - 1)) := by
  rw [ENNReal.ofReal_mul (h0 w₀ hw₀), ENNReal.ofReal_pow (cdf_nonneg E θ w₀),
    ← measure_box E hθ i v w₀, ← lintegral_indicator_const (measurableSet_box i w₀)]
  unfold cost
  apply lintegral_congr_ae
  filter_upwards [good_ae E hθ i v w₀] with w ⟨_, hw⟩
  set b := bidProfile β w i (β w₀) with hb
  show ENNReal.ofReal (kthPrice n 1 (tb.rank b i) b) = _
  by_cases hB : ∀ j, j ≠ i → w j < w₀
  · have hmax : ∀ j, j ≠ i → b j < b i := by
      intro j hj
      simp only [hb, bidProfile, Function.update_of_ne hj, Function.update_self]
      exact bid_lt_of_lt E hm (hw j hj).1 hw₀ (hB j hj)
    have hwin := rank_val_zero tb b i hmax
    rw [Set.indicator_of_mem ((mem_box i w₀ w).2 hB), kthPrice, if_pos hwin,
      orderStat_one_of_max b i hmax]
    simp [hb, bidProfile]
  · simp only [not_forall, not_lt] at hB
    obtain ⟨j, hj, hle⟩ := hB
    have hlt : w₀ < w j := lt_of_le_of_ne hle (fun h => (hw j hj).2 h.symm)
    have hlose : (tb.rank b i).val ≠ 0 := by
      apply rank_val_ne_zero tb _ i j
      simp only [hb, bidProfile, Function.update_of_ne hj, Function.update_self]
      exact bid_gt_of_gt E hm (hw j hj).1 hw₀ hlt
    rw [Set.indicator_of_notMem (fun h => by
        have := (mem_box i w₀ w).1 h j hj; linarith), kthPrice, if_neg hlose,
      ENNReal.ofReal_zero]
end Mech
theorem bidProfile_update {n : ℕ} (β : ℝ → ℝ) (w : Fin n → ℝ) (i : Fin n) (t x : ℝ) :
    bidProfile β (Function.update w i t) i x = bidProfile β w i x := by
  funext j
  rcases eq_or_ne j i with rfl | hj
  · simp [bidProfile]
  · simp [bidProfile, Function.update_of_ne hj]
end AEL.PR
namespace AEL
open AuctionsExperiments
theorem revenue_equiv (E : ValueFamily) (n : ℕ) (hn : 2 ≤ n) (ψ : Fin n → (Fin n → ℝ) → ℝ)
    (hψ : IsStandardAuction ψ) (tb : TieBreak n) (β : ℝ → ℝ) {θ : ℝ} (hθ : θ ∈ E.Θ)
    (heq : IsSymMonoEqAt (standardMech ψ tb 1) privateVal
      (fun i v => iidGiven (E.valueLaw θ) i v) (E.I θ) β)
    (i : Fin n) {v : ℝ} (hv : v ∈ E.I θ) :
    cost (standardMech ψ tb 1) (iidGiven (E.valueLaw θ) i v) β i (β v) =
      ENNReal.ofReal (v * E.cdf θ v ^ (n - 1) - ∫ t in (E.vlo θ)..v, E.cdf θ t ^ (n - 1)) := by
  obtain ⟨_, hm, h0, hbr⟩ := heq
  have hP := valueLaw_isProb E hθ
  set M := standardMech ψ tb 1 with hM
  set P : ℝ → ℝ := fun t => E.cdf θ t ^ (n - 1) with hPdef
  set K : ℝ → ℝ≥0∞ := fun x => cost M (iidGiven (E.valueLaw θ) i x) β i (β x) with hK
  have hinv : ∀ v' x y : ℝ, cost M (iidGiven (E.valueLaw θ) i v') β i y =
      cost M (iidGiven (E.valueLaw θ) i x) β i y := by
    intro v' x y
    unfold cost
    apply PR.lintegral_iidGiven_indep
    intro w t
    rw [PR.bidProfile_update]
  have hgain : ∀ v' w, w ∈ E.I θ → gain M privateVal (iidGiven (E.valueLaw θ) i v') β i (β w) =
      ENNReal.ofReal v' * ENNReal.ofReal (E.cdf θ w) ^ (n - 1) :=
    fun v' w hw => PR.gain_eq E hθ ψ tb hm i v' hw
  have hI0 : ∀ x ∈ E.I θ, 0 ≤ x := fun x hx => (E.vlo_nonneg θ hθ).trans hx.1
  have hKle : ∀ x ∈ E.I θ, K x ≤ ENNReal.ofReal (x * P x) := by
    intro x hx
    have h := hbr i x hx 0 (Set.mem_Ici.2 le_rfl)
    rw [PR.cost_zero E hθ ψ hψ tb hm h0 i x, add_zero, hgain x x hx] at h
    rw [ENNReal.ofReal_mul (hI0 x hx), ENNReal.ofReal_pow (cdf_nonneg E θ x)]
    exact le_trans le_add_self h
  set k : ℝ → ℝ := fun x => (K x).toReal with hk
  have hKk : ∀ x ∈ E.I θ, K x = ENNReal.ofReal (k x) := fun x hx =>
    (ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hKle x hx))).symm
  have hk0 : ∀ x, 0 ≤ k x := fun x => ENNReal.toReal_nonneg
  have hP0 : ∀ x, 0 ≤ P x := fun x => pow_nonneg (cdf_nonneg E θ x) _
  have hbrR : ∀ x ∈ E.I θ, ∀ y ∈ E.I θ, x * P y + k x ≤ x * P x + k y := by
    intro x hx y hy
    have h := hbr i x hx (β y) (h0 y hy)
    rw [hgain x y hy, hgain x x hx, hinv x y (β y)] at h
    have h' : ENNReal.ofReal (x * P y + k x) ≤ ENNReal.ofReal (x * P x + k y) := by
      rw [ENNReal.ofReal_add (mul_nonneg (hI0 x hx) (hP0 y)) (hk0 x),
        ENNReal.ofReal_add (mul_nonneg (hI0 x hx) (hP0 x)) (hk0 y),
        ENNReal.ofReal_mul (hI0 x hx), ENNReal.ofReal_mul (hI0 x hx), ← hKk x hx, ← hKk y hy,
        hPdef, ENNReal.ofReal_pow (cdf_nonneg E θ x), ENNReal.ofReal_pow (cdf_nonneg E θ y)]
      exact h
    exact (ENNReal.ofReal_le_ofReal_iff (by
      have := hk0 y; have := mul_nonneg (hI0 x hx) (hP0 x); linarith)).1 h'
  set U : ℝ → ℝ := fun x => x * P x - k x with hUdef
  have hlo : E.vlo θ ∈ E.I θ := ⟨le_refl _, E.vlo_lt_vhi θ hθ⟩
  have hPlo : P (E.vlo θ) = 0 := by
    simp only [hPdef, cdf_of_le_vlo E hθ (le_refl _)]
    exact zero_pow (by omega)
  have hklo : k (E.vlo θ) = 0 := by
    have := hKle _ hlo
    rw [hPlo, mul_zero, ENNReal.ofReal_zero, nonpos_iff_eq_zero] at this
    simp only [hk, this, ENNReal.toReal_zero]
  have hUv : U v = ∫ t in (E.vlo θ)..v, P t := by
    apply PR.envelope_integral hv.1 ((cdf_continuous E hθ).pow _)
      (fun x y hxy => pow_le_pow_left₀ (cdf_nonneg E θ x) (cdf_monotone E hθ hxy) _) hP0
      (fun x => pow_le_one₀ (cdf_nonneg E θ x) (cdf_le_one E hθ x))
    · intro x hx y hy hxy
      have hxI : x ∈ E.I θ := ⟨hx.1, lt_of_le_of_lt hx.2 hv.2⟩
      have hyI : y ∈ E.I θ := ⟨hy.1, lt_of_le_of_lt hy.2 hv.2⟩
      have h1 := hbrR y hyI x hxI
      have h2 := hbrR x hxI y hyI
      show (y - x) * P x ≤ (y * P y - k y) - (x * P x - k x) ∧
        (y * P y - k y) - (x * P x - k x) ≤ (y - x) * P y
      constructor <;> linarith
    · simp only [hUdef, hPlo, hklo]; ring
  show K v = _
  rw [hKk v hv]
  congr 1
  simp only [hUdef] at hUv
  simp only [hPdef] at hUv ⊢
  linarith
theorem cost_firstPrice (E : ValueFamily) (n : ℕ) (hn : 2 ≤ n) (tb : TieBreak n) (β : ℝ → ℝ)
    {θ : ℝ} (hθ : θ ∈ E.Θ) (hc : ContinuousOn β (E.I θ)) (hm : StrictMonoOn β (E.I θ))
    (h0 : ∀ v ∈ E.I θ, 0 ≤ β v) (i : Fin n) (v : ℝ) {w : ℝ} (hw : w ∈ E.I θ) :
    cost (standardMech (kthPrice n 1) tb 1) (iidGiven (E.valueLaw θ) i v) β i (β w) =
      ENNReal.ofReal (β w * E.cdf θ w ^ (n - 1)) :=
  PR.cost_fp E hθ tb hm h0 i v hw
end AEL
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace AEL.PM
open AuctionsExperiments
lemma Ici_le {μ' μ : Measure ℝ} [IsFiniteMeasure μ'] [IsFiniteMeasure μ]
    (h : ∀ t, μ' (Ioi t) ≤ μ (Ioi t)) (s : ℝ) : μ' (Ici s) ≤ μ (Ici s) := by
  have hI : (⋂ k : ℕ, Ioi (s - 1 / ((k : ℝ) + 1))) = Ici s := by
    ext a
    simp only [mem_iInter, mem_Ioi, mem_Ici]
    constructor
    · intro ha
      by_contra hlt
      push Not at hlt
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.2 hlt)
      have := ha k
      linarith
    · intro ha k
      have : 0 < 1 / ((k : ℝ) + 1) := by positivity
      linarith
  have hanti : Antitone (fun k : ℕ => Ioi (s - 1 / ((k : ℝ) + 1))) := by
    intro k l hkl
    apply Ioi_subset_Ioi
    have : 1 / ((l : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) := by
      apply one_div_le_one_div_of_le (by positivity)
      exact_mod_cast Nat.add_le_add_right hkl 1
    linarith
  have t1 := tendsto_measure_iInter_atTop (μ := μ') (fun k => measurableSet_Ioi.nullMeasurableSet)
    hanti ⟨0, measure_ne_top _ _⟩
  have t2 := tendsto_measure_iInter_atTop (μ := μ) (fun k => measurableSet_Ioi.nullMeasurableSet)
    hanti ⟨0, measure_ne_top _ _⟩
  rw [hI] at t1 t2
  exact le_of_tendsto_of_tendsto' t1 t2 fun k => h _
lemma univ_le {μ' μ : Measure ℝ}
    (h : ∀ t, μ' (Ioi t) ≤ μ (Ioi t)) : μ' univ ≤ μ univ := by
  have hU : (⋃ k : ℕ, Ioi (-(k : ℝ))) = univ := by
    ext a
    simp only [mem_iUnion, mem_Ioi, mem_univ, iff_true]
    obtain ⟨k, hk⟩ := exists_nat_gt (-a)
    exact ⟨k, by linarith⟩
  have hmono : Monotone (fun k : ℕ => Ioi (-(k : ℝ))) := by
    intro k l hkl
    apply Ioi_subset_Ioi
    have : (k : ℝ) ≤ l := by exact_mod_cast hkl
    linarith
  have t1 := tendsto_measure_iUnion_atTop (μ := μ') hmono
  have t2 := tendsto_measure_iUnion_atTop (μ := μ) hmono
  rw [hU] at t1 t2
  exact le_of_tendsto_of_tendsto' t1 t2 fun k => h _
lemma upper_le {μ' μ : Measure ℝ} [IsFiniteMeasure μ'] [IsFiniteMeasure μ]
    (h : ∀ t, μ' (Ioi t) ≤ μ (Ioi t)) {U : Set ℝ} (hU : IsUpperSet U) : μ' U ≤ μ U := by
  by_cases hb : BddBelow U
  · by_cases hne : U.Nonempty
    · by_cases hs : sInf U ∈ U
      · have : U = Ici (sInf U) := by
          ext a
          exact ⟨fun ha => csInf_le hb ha, fun ha => hU ha hs⟩
        rw [this]; exact Ici_le h _
      · have : U = Ioi (sInf U) := by
          ext a
          constructor
          · intro ha
            exact lt_of_le_of_ne (csInf_le hb ha) (fun he => hs (he ▸ ha))
          · intro ha
            obtain ⟨u, hu, hua⟩ := exists_lt_of_csInf_lt hne ha
            exact hU hua.le hu
        rw [this]; exact h _
    · rw [not_nonempty_iff_eq_empty.1 hne]; simp
  · have : U = univ := by
      rw [not_bddBelow_iff] at hb
      ext a
      simp only [mem_univ, iff_true]
      obtain ⟨u, hu, hua⟩ := hb a
      exact hU hua.le hu
    rw [this]; exact univ_le h
lemma lintegral_le_of_tail {μ' μ : Measure ℝ} [IsFiniteMeasure μ'] [IsFiniteMeasure μ]
    (h : ∀ t, μ' (Ioi t) ≤ μ (Ioi t)) {H : ℝ → ℝ≥0∞} (hH : Monotone H) :
    ∫⁻ a, H a ∂μ' ≤ ∫⁻ a, H a ∂μ := by
  have key : ∀ N : ℕ, ∫⁻ a, min (H a) N ∂μ' ≤ ∫⁻ a, min (H a) N ∂μ := by
    intro N
    set f : ℝ → ℝ := fun a => (min (H a) N).toReal with hfdef
    have hf : Monotone f := fun a b hab =>
      ENNReal.toReal_mono (by simp) (min_le_min_right _ (hH hab))
    have hfe : ∀ a, min (H a) N = ENNReal.ofReal (f a) := fun a =>
      (ENNReal.ofReal_toReal (by simp)).symm
    simp_rw [hfe]
    rw [lintegral_eq_lintegral_meas_lt μ' (ae_of_all _ fun a => ENNReal.toReal_nonneg)
        hf.measurable.aemeasurable,
      lintegral_eq_lintegral_meas_lt μ (ae_of_all _ fun a => ENNReal.toReal_nonneg)
        hf.measurable.aemeasurable]
    refine lintegral_mono fun t => upper_le h ?_
    intro a b hab ha
    exact lt_of_lt_of_le ha (hf hab)
  have hsup : ∀ ν : Measure ℝ, ∫⁻ a, H a ∂ν = ⨆ N : ℕ, ∫⁻ a, min (H a) N ∂ν := by
    intro ν
    rw [← lintegral_iSup]
    · congr 1
      funext a
      rw [← inf_iSup_eq, ENNReal.iSup_natCast]
      simp
    · exact fun N => hH.measurable.min measurable_const
    · intro N M hNM a
      exact min_le_min_left _ (by exact_mod_cast hNM)
  rw [hsup, hsup]
  exact iSup_mono key
theorem lintegral_pi_le : ∀ (m : ℕ) (μ' μ : Fin m → Measure ℝ) [∀ j, IsFiniteMeasure (μ' j)]
    [∀ j, IsFiniteMeasure (μ j)] (_h : ∀ j t, μ' j (Ioi t) ≤ μ j (Ioi t))
    (f : (Fin m → ℝ) → ℝ≥0∞) (_hf : Measurable f) (_hmono : Monotone f),
    ∫⁻ y, f y ∂(Measure.pi μ') ≤ ∫⁻ y, f y ∂(Measure.pi μ)
  | 0, μ', μ, _, _, _, f, _, _ => by
    rw [Measure.pi_of_empty μ' (isEmptyElim), Measure.pi_of_empty μ (isEmptyElim)]
  | m + 1, μ', μ, _, _, h, f, hf, hmono => by
    have e1 := (measurePreserving_piFinSuccAbove μ' 0).symm
    have e2 := (measurePreserving_piFinSuccAbove μ 0).symm
    set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
    rw [← e1.lintegral_comp_emb e.symm.measurableEmbedding,
      ← e2.lintegral_comp_emb e.symm.measurableEmbedding]
    have hF : Measurable (fun p => f (e.symm p)) := hf.comp e.symm.measurable
    rw [lintegral_prod _ hF.aemeasurable, lintegral_prod _ hF.aemeasurable]
    have hmono2 : ∀ a a' z z', a ≤ a' → z ≤ z' → f (e.symm (a, z)) ≤ f (e.symm (a', z')) := by
      intro a a' z z' ha hz
      apply hmono
      change Fin.insertNth (α := fun _ => ℝ) 0 a z ≤ Fin.insertNth (α := fun _ => ℝ) 0 a' z'
      rw [Fin.insertNth_le_iff]
      refine ⟨by simpa using ha, ?_⟩
      intro j
      simpa using hz j
    calc ∫⁻ a, ∫⁻ z, f (e.symm (a, z)) ∂(Measure.pi fun j => μ' (Fin.succAbove 0 j)) ∂(μ' 0)
        ≤ ∫⁻ a, ∫⁻ z, f (e.symm (a, z)) ∂(Measure.pi fun j => μ (Fin.succAbove 0 j)) ∂(μ' 0) := by
          refine lintegral_mono fun a => ?_
          exact lintegral_pi_le m _ _ (fun j t => h _ t) _
            (hF.comp measurable_prodMk_left) (fun z z' hz => hmono2 a a z z' le_rfl hz)
      _ ≤ _ := by
          refine lintegral_le_of_tail (h 0) ?_
          intro a a' ha
          exact lintegral_mono fun z => hmono2 a a' z z ha le_rfl
lemma isFinite_smul (c : ℝ≥0∞) (hc : c ≠ ∞) (μ : Measure ℝ) [IsFiniteMeasure μ] :
    IsFiniteMeasure (c • μ) :=
  ⟨by rw [Measure.smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top hc.lt_top (measure_lt_top _ _)⟩
lemma pi_smul (m : ℕ) (μ : Fin m → Measure ℝ) [∀ j, IsFiniteMeasure (μ j)] (c : ℝ≥0∞)
    (hc : c ≠ ∞) :
    Measure.pi (fun j => c • μ j) = c ^ m • Measure.pi μ := by
  have : ∀ j, IsFiniteMeasure (c • μ j) := fun j => isFinite_smul c hc (μ j)
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.smul_apply, Measure.pi_pi, smul_eq_mul]
  simp only [Measure.smul_apply, smul_eq_mul]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
lemma ae_pi_all {m : ℕ} (μ : Fin m → Measure ℝ) [∀ j, SigmaFinite (μ j)] (p : ℝ → Prop)
    (h : ∀ j, ∀ᵐ a ∂(μ j), p a) : ∀ᵐ y ∂(Measure.pi μ), ∀ j, p (y j) :=
  ae_all_iff.2 fun j => (Measure.tendsto_eval_ae_ae (i := j)).eventually (h j)
lemma ae_ge_of (ν : Measure ℝ) (c : ℝ) (h : ν (Iio c) = 0) : ∀ᵐ a ∂ν, c ≤ a := by
  rw [ae_iff]
  have : {a : ℝ | ¬ c ≤ a} = Iio c := by ext; simp
  rw [this]; exact h
theorem lintegral_pi_le' (m : ℕ) (μ' μ : Fin m → Measure ℝ) [∀ j, IsFiniteMeasure (μ' j)]
    [∀ j, IsFiniteMeasure (μ j)] (h : ∀ j t, μ' j (Ioi t) ≤ μ j (Ioi t))
    (h0' : ∀ j, μ' j (Iio 0) = 0) (h0 : ∀ j, μ j (Iio 0) = 0)
    (f : (Fin m → ℝ) → ℝ≥0∞) (hf : Measurable f)
    (hmono : ∀ y y', (∀ j, 0 ≤ y j) → y ≤ y' → f y ≤ f y') :
    ∫⁻ y, f y ∂(Measure.pi μ') ≤ ∫⁻ y, f y ∂(Measure.pi μ) := by
  set g : (Fin m → ℝ) → ℝ≥0∞ := fun y => f (fun j => max 0 (y j)) with hgdef
  have hg : Measurable g :=
    hf.comp (measurable_pi_lambda _ fun j => measurable_const.max (measurable_pi_apply j))
  have hgm : Monotone g := fun y y' hyy =>
    hmono _ _ (fun j => le_max_left _ _) (fun j => max_le_max le_rfl (hyy j))
  have hae : ∀ (ν : Fin m → Measure ℝ) [∀ j, IsFiniteMeasure (ν j)], (∀ j, ν j (Iio 0) = 0) →
      ∫⁻ y, f y ∂(Measure.pi ν) = ∫⁻ y, g y ∂(Measure.pi ν) := by
    intro ν _ hν
    apply lintegral_congr_ae
    filter_upwards [ae_pi_all ν (fun a => 0 ≤ a) (fun j => ae_ge_of (ν j) 0 (hν j))] with y hy
    simp only [hgdef]
    congr 1
    funext j
    exact (max_eq_right (hy j)).symm
  rw [hae μ' h0', hae μ h0]
  exact lintegral_pi_le m μ' μ h g hg hgm
lemma tail_above {μ' μ : Measure ℝ} (hLR : LRle μ' μ) (x t : ℝ) :
    μ (Iio x) * μ' (Ioi t ∩ Ioi x) ≤ μ' (Iio x) * μ (Ioi t ∩ Ioi x) := by
  rw [Ioi_inter_Ioi]
  have := LRle_setwise hLR (A := Iio x) (B := Ioi (t ⊔ x)) measurableSet_Iio measurableSet_Ioi
    (fun a ha b hb => by
      simp only [mem_Iio, mem_Ioi] at ha hb
      have : x ≤ t ⊔ x := le_sup_right
      linarith)
  rw [mul_comm]
  exact this
lemma tail_below {μ' μ : Measure ℝ} (hLR : LRle μ' μ) (x t : ℝ) :
    μ (Iio x) * μ' (Ioi t ∩ Iio x) ≤ μ' (Iio x) * μ (Ioi t ∩ Iio x) := by
  rcases le_or_gt x t with hxt | htx
  · have : Ioi t ∩ Iio x = ∅ := by
      ext a
      simp only [mem_inter_iff, mem_Ioi, mem_Iio, mem_empty_iff_false, iff_false, not_and,
        not_lt]
      intro h1
      linarith
    simp [this]
  · rw [Ioi_inter_Iio]
    have hsplit : ∀ ν : Measure ℝ, ν (Iio x) = ν (Iic t) + ν (Ioo t x) := by
      intro ν
      rw [← Iic_union_Ioo_eq_Iio htx, measure_union _ measurableSet_Ioo]
      exact Set.disjoint_left.2 fun a h1 h2 => (not_lt.2 h1) h2.1
    have := LRle_setwise hLR (A := Iic t) (B := Ioo t x) measurableSet_Iic measurableSet_Ioo
      (fun a ha b hb => by
        simp only [mem_Iic, mem_Ioo] at ha hb
        linarith)
    rw [hsplit μ, hsplit μ', add_mul, add_mul]
    refine add_le_add ?_ (le_of_eq (mul_comm _ _))
    rw [mul_comm]
    exact this
variable {m : ℕ}
lemma insertNth_measurable (i : Fin (m + 1)) (x : ℝ) :
    Measurable (fun y : Fin m → ℝ => Fin.insertNth (α := fun _ => ℝ) i x y) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i).symm.measurable.comp
    measurable_prodMk_left
lemma insertNth_nonneg (i : Fin (m + 1)) {x : ℝ} {y : Fin m → ℝ} (hx : 0 ≤ x)
    (hy : ∀ j, 0 ≤ y j) : ∀ k, 0 ≤ Fin.insertNth (α := fun _ => ℝ) i x y k := by
  intro k
  rcases Fin.eq_self_or_eq_succAbove i k with rfl | ⟨j, rfl⟩
  · simpa using hx
  · simpa using hy j
lemma insertNth_mono (i : Fin (m + 1)) (x : ℝ) {y y' : Fin m → ℝ} (h : y ≤ y') :
    Fin.insertNth (α := fun _ => ℝ) i x y ≤ Fin.insertNth (α := fun _ => ℝ) i x y' := by
  intro k
  rcases Fin.eq_self_or_eq_succAbove i k with rfl | ⟨j, rfl⟩
  · simp
  · simpa using h j
lemma rank_insertNth (tb : TieBreak (m + 1)) (i : Fin (m + 1)) (x : ℝ) (y : Fin m → ℝ)
    (S : Finset (Fin m)) (hS : ∀ j, (j ∈ S → x < y j) ∧ (j ∉ S → y j < x)) :
    ((tb.rank (Fin.insertNth (α := fun _ => ℝ) i x y)) i).val = S.card := by
  set p := Fin.insertNth (α := fun _ => ℝ) i x y with hp
  set r := tb.rank p with hr
  have h1 : (Finset.univ.filter (fun k => r k < r i)) = S.map (Fin.succAboveEmb i) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Fin.coe_succAboveEmb]
    rcases Fin.eq_self_or_eq_succAbove i k with rfl | ⟨j, rfl⟩
    · simp only [lt_self_iff_false, false_iff, not_exists, not_and]
      intro a _ ha
      exact Fin.succAbove_ne k a ha
    · constructor
      · intro hlt
        refine ⟨j, ?_, rfl⟩
        by_contra hj
        have := tb.consistent p i (i.succAbove j) (by simp [hp, (hS j).2 hj])
        exact absurd hlt (not_lt.2 this.le)
      · rintro ⟨j', hj', hjj⟩
        have := Fin.succAbove_right_injective hjj
        subst this
        exact tb.consistent p (i.succAbove j') i (by simp [hp, (hS j').1 hj'])
  have h2 : (Finset.univ.filter (fun k => r k < r i)).card = (r i).val := by
    have : (Finset.univ.filter (fun k => r k < r i)).map r.toEmbedding =
        Finset.univ.filter (fun l => l < r i) := by
      ext l
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨k, hk, rfl⟩; exact hk
      · intro hl; exact ⟨r.symm l, by simpa using hl, by simp⟩
    rw [← Finset.card_map r.toEmbedding, this, Finset.filter_gt_eq_Iio, Fin.card_Iio]
  rw [← h2, h1, Finset.card_map]
lemma rank_insertNth_zero (tb : TieBreak (m + 1)) (i : Fin (m + 1)) (x : ℝ) (y : Fin m → ℝ)
    (hy : ∀ j, y j < x) :
    tb.rank (Fin.insertNth (α := fun _ => ℝ) i x y) i = ⟨0, by omega⟩ := by
  apply Fin.ext
  rw [rank_insertNth tb i x y ∅ (fun j => ⟨by simp, fun _ => hy j⟩)]
  rfl
def Phi (ψ : Fin (m + 1) → (Fin (m + 1) → ℝ) → ℝ) (tb : TieBreak (m + 1)) (i : Fin (m + 1))
    (x : ℝ) (y : Fin m → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (ψ (tb.rank (Fin.insertNth (α := fun _ => ℝ) i x y) i)
    (Fin.insertNth (α := fun _ => ℝ) i x y))
lemma bidProfile_eq (b : ℝ → ℝ) (w : Fin (m + 1) → ℝ) (i : Fin (m + 1)) (x : ℝ) :
    bidProfile b w i x = Fin.insertNth (α := fun _ => ℝ) i x (fun j => b (w (i.succAbove j))) := by
  ext k
  rcases Fin.eq_self_or_eq_succAbove i k with rfl | ⟨j, rfl⟩
  · simp [bidProfile]
  · simp [bidProfile, Fin.succAbove_ne]
lemma map_proj (F : Measure ℝ) [IsProbabilityMeasure F] (i : Fin (m + 1)) (v : ℝ) :
    (iidGiven F i v).map (fun w j => w (i.succAbove j)) = Measure.pi (fun _ : Fin m => F) := by
  have : ∀ k, SigmaFinite (Function.update (fun _ : Fin (m + 1) => F) i (Measure.dirac v) k) := by
    intro k
    by_cases hk : k = i
    · subst hk; simp only [Function.update_self]; infer_instance
    · simp only [Function.update_of_ne hk]; infer_instance
  have hmp := measurePreserving_piFinSuccAbove
    (Function.update (fun _ : Fin (m + 1) => F) i (Measure.dirac v)) i
  have : (fun w : Fin (m + 1) → ℝ => fun j => w (i.succAbove j)) =
      Prod.snd ∘ (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i) := rfl
  unfold iidGiven
  rw [this, ← Measure.map_map measurable_snd (MeasurableEquiv.measurable _), hmp.map_eq,
    Measure.map_snd_prod]
  simp
lemma cost_transfer (E : ValueFamily) (β : ℝ → ℝ → ℝ) (hβ : GoodBid E β) {θ : ℝ}
    (hθ : θ ∈ E.Θ) (ψ : Fin (m + 1) → (Fin (m + 1) → ℝ) → ℝ) (tb : TieBreak (m + 1))
    (i : Fin (m + 1)) (v x : ℝ) :
    ∃ Y : (Fin (m + 1) → ℝ) → (Fin m → ℝ), AEMeasurable Y (iidGiven (E.valueLaw θ) i v) ∧
      (iidGiven (E.valueLaw θ) i v).map Y = Measure.pi (fun _ => bidLaw E β θ) ∧
      cost (standardMech ψ tb 1) (iidGiven (E.valueLaw θ) i v) (β θ) i x =
        ∫⁻ w, Phi ψ tb i x (Y w) ∂(iidGiven (E.valueLaw θ) i v) := by
  have := valueLaw_isProb E hθ
  have : IsProbabilityMeasure ((E.valueLaw θ).map (β θ)) := bidLaw_isProb E β hβ hθ
  have hb := bid_aemeasurable E β hβ hθ
  have hproj : Measurable (fun w : Fin (m + 1) → ℝ => fun j => w (i.succAbove j)) :=
    measurable_pi_lambda _ fun j => measurable_pi_apply _
  have hg : AEMeasurable (fun (z : Fin m → ℝ) j => β θ (z j))
      ((iidGiven (E.valueLaw θ) i v).map (fun w j => w (i.succAbove j))) := by
    rw [map_proj]
    exact aemeasurable_pi_lambda _ fun j =>
      hb.comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_eval _ j)
  refine ⟨(fun z j => β θ (z j)) ∘ (fun w j => w (i.succAbove j)), ?_, ?_, ?_⟩
  · exact hg.comp_measurable hproj
  · rw [← AEMeasurable.map_map_of_aemeasurable hg hproj.aemeasurable, map_proj,
      Measure.pi_map_pi (fun _ => hb)]
    rfl
  · simp only [cost, standardMech, bidProfile_eq]
    rfl
lemma cost_le (E : ValueFamily) (β : ℝ → ℝ → ℝ) (hβ : GoodBid E β) {θ : ℝ}
    (hθ : θ ∈ E.Θ) (ψ : Fin (m + 1) → (Fin (m + 1) → ℝ) → ℝ) (tb : TieBreak (m + 1))
    (i : Fin (m + 1)) (v x : ℝ) (Ψ : (Fin m → ℝ) → ℝ≥0∞) (hΨ : Measurable Ψ)
    (h : ∀ᵐ y ∂(Measure.pi fun _ => bidLaw E β θ), Phi ψ tb i x y ≤ Ψ y) :
    cost (standardMech ψ tb 1) (iidGiven (E.valueLaw θ) i v) (β θ) i x ≤
      ∫⁻ y, Ψ y ∂(Measure.pi fun _ => bidLaw E β θ) := by
  obtain ⟨Y, hY, hmap, hc⟩ := cost_transfer E β hβ hθ ψ tb i v x
  rw [hc, ← hmap, lintegral_map' hΨ.aemeasurable hY]
  rw [← hmap] at h
  exact lintegral_mono_ae (ae_of_ae_map hY h)
lemma le_cost (E : ValueFamily) (β : ℝ → ℝ → ℝ) (hβ : GoodBid E β) {θ : ℝ}
    (hθ : θ ∈ E.Θ) (ψ : Fin (m + 1) → (Fin (m + 1) → ℝ) → ℝ) (tb : TieBreak (m + 1))
    (i : Fin (m + 1)) (v x : ℝ) (Ψ : (Fin m → ℝ) → ℝ≥0∞) (hΨ : Measurable Ψ)
    (h : ∀ᵐ y ∂(Measure.pi fun _ => bidLaw E β θ), Ψ y ≤ Phi ψ tb i x y) :
    ∫⁻ y, Ψ y ∂(Measure.pi fun _ => bidLaw E β θ) ≤
      cost (standardMech ψ tb 1) (iidGiven (E.valueLaw θ) i v) (β θ) i x := by
  obtain ⟨Y, hY, hmap, hc⟩ := cost_transfer E β hβ hθ ψ tb i v x
  rw [hc, ← hmap, lintegral_map' hΨ.aemeasurable hY]
  rw [← hmap] at h
  exact lintegral_mono_ae (ae_of_ae_map hY h)
def box (x : ℝ) (S : Finset (Fin m)) : Fin m → Set ℝ := fun j => if j ∈ S then Ioi x else Iio x
lemma box_meas (x : ℝ) (S : Finset (Fin m)) (j : Fin m) : MeasurableSet (box x S j) := by
  unfold box; split_ifs
  exacts [measurableSet_Ioi, measurableSet_Iio]
lemma mem_box {x : ℝ} {S : Finset (Fin m)} {y : Fin m → ℝ} :
    y ∈ univ.pi (box x S) ↔ ∀ j, (j ∈ S → x < y j) ∧ (j ∉ S → y j < x) := by
  simp only [mem_univ_pi, box]
  refine forall_congr' fun j => ?_
  by_cases hj : j ∈ S <;> simp [hj]
def gS (ψ : Fin (m + 1) → (Fin (m + 1) → ℝ) → ℝ) (i : Fin (m + 1)) (x : ℝ)
    (S : Finset (Fin m)) (y : Fin m → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (ψ ⟨S.card, Nat.lt_succ_of_le (by simpa using S.card_le_univ)⟩
    (Fin.insertNth (α := fun _ => ℝ) i x y))
def PsiS (ψ : Fin (m + 1) → (Fin (m + 1) → ℝ) → ℝ) (i : Fin (m + 1)) (x : ℝ)
    (y : Fin m → ℝ) : ℝ≥0∞ :=
  ∑ S : Finset (Fin m), (univ.pi (box x S)).indicator (gS ψ i x S) y
lemma gS_meas (ψ : Fin (m + 1) → (Fin (m + 1) → ℝ) → ℝ) (hψ : ∀ k, Measurable (ψ k))
    (i : Fin (m + 1)) (x : ℝ) (S : Finset (Fin m)) : Measurable (gS ψ i x S) :=
  ENNReal.measurable_ofReal.comp ((hψ _).comp (insertNth_measurable i x))
lemma PsiS_meas (ψ : Fin (m + 1) → (Fin (m + 1) → ℝ) → ℝ) (hψ : ∀ k, Measurable (ψ k))
    (i : Fin (m + 1)) (x : ℝ) : Measurable (PsiS ψ i x) :=
  Finset.measurable_sum _ fun S _ =>
    (gS_meas ψ hψ i x S).indicator (MeasurableSet.univ_pi (box_meas x S))
lemma PsiS_eq (ψ : Fin (m + 1) → (Fin (m + 1) → ℝ) → ℝ) (i : Fin (m + 1)) (x : ℝ)
    (y : Fin m → ℝ) :
    PsiS ψ i x y = (univ.pi (box x (Finset.univ.filter fun j => x < y j))).indicator
      (gS ψ i x (Finset.univ.filter fun j => x < y j)) y := by
  unfold PsiS
  refine Finset.sum_eq_single _ (fun S _ hS => indicator_of_notMem (fun hy => hS ?_) _)
    (fun h => absurd (Finset.mem_univ _) h)
  ext j
  have := (mem_box.1 hy) j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hj : j ∈ S
  · simp [hj, this.1 hj]
  · simp only [hj, false_iff, not_lt]
    exact (this.2 hj).le
lemma gS_eq_Phi (ψ : Fin (m + 1) → (Fin (m + 1) → ℝ) → ℝ) (tb : TieBreak (m + 1))
    (i : Fin (m + 1)) (x : ℝ) (S : Finset (Fin m)) (y : Fin m → ℝ)
    (hy : y ∈ univ.pi (box x S)) : gS ψ i x S y = Phi ψ tb i x y := by
  unfold gS Phi
  congr 2
  exact (Fin.ext (rank_insertNth tb i x y S (mem_box.1 hy))).symm
lemma PsiS_le_Phi (ψ : Fin (m + 1) → (Fin (m + 1) → ℝ) → ℝ) (tb : TieBreak (m + 1))
    (i : Fin (m + 1)) (x : ℝ) (y : Fin m → ℝ) : PsiS ψ i x y ≤ Phi ψ tb i x y := by
  rw [PsiS_eq]
  by_cases hy : y ∈ univ.pi (box x (Finset.univ.filter fun j => x < y j))
  · rw [indicator_of_mem hy, gS_eq_Phi ψ tb i x _ y hy]
  · rw [indicator_of_notMem hy]; exact zero_le
lemma Phi_le_PsiS (ψ : Fin (m + 1) → (Fin (m + 1) → ℝ) → ℝ) (tb : TieBreak (m + 1))
    (i : Fin (m + 1)) (x : ℝ) (y : Fin m → ℝ) (hyx : ∀ j, y j ≠ x) :
    Phi ψ tb i x y ≤ PsiS ψ i x y := by
  have hy : y ∈ univ.pi (box x (Finset.univ.filter fun j => x < y j)) := by
    rw [mem_box]
    intro j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
    exact ⟨id, fun h => lt_of_le_of_ne h (hyx j)⟩
  rw [PsiS_eq, indicator_of_mem hy, gS_eq_Phi ψ tb i x _ y hy]
lemma per_S (G' G : Measure ℝ) [IsProbabilityMeasure G'] [IsProbabilityMeasure G]
    (hLR : LRle G' G) (hG0' : G' (Iio 0) = 0) (hG0 : G (Iio 0) = 0) (x : ℝ)
    (S : Finset (Fin m)) (f : (Fin m → ℝ) → ℝ≥0∞) (hf : Measurable f)
    (hmono : ∀ y y', (∀ j, 0 ≤ y j) → y ≤ y' → f y ≤ f y') :
    (∫⁻ y, (univ.pi (box x S)).indicator f y ∂(Measure.pi fun _ => G')) * G (Iio x) ^ m ≤
      (∫⁻ y, (univ.pi (box x S)).indicator f y ∂(Measure.pi fun _ => G)) * G' (Iio x) ^ m := by
  have hpi : ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν] (c : ℝ≥0∞), c ≠ ∞ →
      (∫⁻ y, (univ.pi (box x S)).indicator f y ∂(Measure.pi fun _ => ν)) * c ^ m =
        ∫⁻ y, f y ∂(Measure.pi fun j => c • ν.restrict (box x S j)) := by
    intro ν _ c hc
    rw [lintegral_indicator (MeasurableSet.univ_pi (box_meas x S)), Measure.restrict_pi_pi,
      pi_smul m _ c hc, lintegral_smul_measure, smul_eq_mul, mul_comm]
  rw [hpi G' _ (measure_ne_top _ _), hpi G _ (measure_ne_top _ _)]
  have : ∀ j, IsFiniteMeasure (G (Iio x) • G'.restrict (box x S j)) :=
    fun j => isFinite_smul _ (measure_ne_top _ _) _
  have : ∀ j, IsFiniteMeasure (G' (Iio x) • G.restrict (box x S j)) :=
    fun j => isFinite_smul _ (measure_ne_top _ _) _
  apply lintegral_pi_le' m _ _ _ _ _ f hf hmono
  · intro j t
    simp only [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply measurableSet_Ioi]
    unfold box
    split_ifs
    · exact tail_above hLR x t
    · exact tail_below hLR x t
  · intro j
    simp only [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply measurableSet_Iio]
    rw [measure_mono_null inter_subset_left hG0', mul_zero]
  · intro j
    simp only [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply measurableSet_Iio]
    rw [measure_mono_null inter_subset_left hG0, mul_zero]
lemma bot_nonneg (E : ValueFamily) (β : ℝ → ℝ → ℝ) (hβ : GoodBid E β) {θ : ℝ} (hθ : θ ∈ E.Θ) :
    0 ≤ β θ (E.vlo θ) :=
  (hβ θ hθ).2.2 _ ⟨le_rfl, E.vlo_lt_vhi θ hθ⟩
lemma bidLaw_Iio_zero (E : ValueFamily) (β : ℝ → ℝ → ℝ) (hβ : GoodBid E β) {θ : ℝ}
    (hθ : θ ∈ E.Θ) : bidLaw E β θ (Iio 0) = 0 :=
  measure_mono_null (Iio_subset_Iio (bot_nonneg E β hβ hθ)) (bidLaw_Iio_bot E β hβ hθ)
end AEL.PM
namespace AEL
open AuctionsExperiments
theorem cost_ratio_mono (E : ValueFamily) (n : ℕ) (hn : 2 ≤ n) (ψ : Fin n → (Fin n → ℝ) → ℝ)
    (hψ : IsStandardAuction ψ) (tb : TieBreak n) (β : ℝ → ℝ → ℝ) (hβ : GoodBid E β)
    {θ θ' : ℝ} (hθ : θ ∈ E.Θ) (hθ' : θ' ∈ E.Θ) (hLR : LRle (bidLaw E β θ') (bidLaw E β θ))
    (i : Fin n) (v v' x : ℝ) (hx : 0 < cdfOf (bidLaw E β θ) x) :
    cost (standardMech ψ tb 1) (iidGiven (E.valueLaw θ') i v') (β θ') i x *
        ENNReal.ofReal (cdfOf (bidLaw E β θ) x) ^ (n - 1) ≤
      cost (standardMech ψ tb 1) (iidGiven (E.valueLaw θ) i v) (β θ) i x *
        ENNReal.ofReal (cdfOf (bidLaw E β θ') x) ^ (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have := bidLaw_isProb E β hβ hθ
  have := bidLaw_isProb E β hβ hθ'
  have : NullSingletonClass (bidLaw E β θ') := bidLaw_noAtoms E β hβ hθ'
  have hx0 : 0 ≤ x := by
    by_contra hneg
    push Not at hneg
    have h0 : bidLaw E β θ (Iic x) = 0 :=
      measure_mono_null (Iic_subset_Iio.2 hneg) (PM.bidLaw_Iio_zero E β hβ hθ)
    rw [cdfOf, h0] at hx
    simp at hx
  rw [← bidLaw_Iio E β hβ hθ x, ← bidLaw_Iio E β hβ hθ' x]
  have step1 := PM.cost_le E β hβ hθ' ψ tb i v' x (PM.PsiS ψ i x) (PM.PsiS_meas ψ hψ.1 i x)
    (by
      filter_upwards [ae_all_iff.2 fun j => Measure.ae_eval_ne _ j x] with y hy
      exact PM.Phi_le_PsiS ψ tb i x y hy)
  have step2 := PM.le_cost E β hβ hθ ψ tb i v x (PM.PsiS ψ i x) (PM.PsiS_meas ψ hψ.1 i x)
    (ae_of_all _ fun y => PM.PsiS_le_Phi ψ tb i x y)
  refine le_trans (mul_le_mul_left step1 _) (le_trans ?_ (mul_le_mul_left step2 _))
  unfold PM.PsiS
  rw [lintegral_finsetSum _ (fun S _ => (PM.gS_meas ψ hψ.1 i x S).indicator
      (MeasurableSet.univ_pi (PM.box_meas x S))),
    lintegral_finsetSum _ (fun S _ => (PM.gS_meas ψ hψ.1 i x S).indicator
      (MeasurableSet.univ_pi (PM.box_meas x S))), Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun S _ => ?_
  refine PM.per_S _ _ hLR (PM.bidLaw_Iio_zero E β hβ hθ') (PM.bidLaw_Iio_zero E β hβ hθ) x S _
    (PM.gS_meas ψ hψ.1 i x S) ?_
  intro y y' hy hyy
  exact ENNReal.ofReal_le_ofReal (hψ.2.2.1 _ _ _ (PM.insertNth_nonneg i hx0 hy)
    (PM.insertNth_mono i x hyy))
theorem cost_lower (E : ValueFamily) (n : ℕ) (hn : 2 ≤ n) (ψ : Fin n → (Fin n → ℝ) → ℝ)
    (hψ : IsStandardAuction ψ) (tb : TieBreak n) (β : ℝ → ℝ → ℝ) (hβ : GoodBid E β)
    {θ : ℝ} (hθ : θ ∈ E.Θ) (i : Fin n) (v x : ℝ) (hx : β θ (E.vlo θ) ≤ x) :
    ENNReal.ofReal (ψ ⟨0, by omega⟩ (fun _ => β θ (E.vlo θ))) *
        ENNReal.ofReal (cdfOf (bidLaw E β θ) x) ^ (n - 1) ≤
      cost (standardMech ψ tb 1) (iidGiven (E.valueLaw θ) i v) (β θ) i x := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have := bidLaw_isProb E β hβ hθ
  set c := β θ (E.vlo θ) with hcdef
  have hc0 : 0 ≤ c := PM.bot_nonneg E β hβ hθ
  have hGc : ∀ᵐ a ∂(bidLaw E β θ), c ≤ a := PM.ae_ge_of _ c (bidLaw_Iio_bot E β hβ hθ)
  set R : Set (Fin m → ℝ) := univ.pi (fun _ => Iio x) with hRdef
  have hR : MeasurableSet R := MeasurableSet.univ_pi fun _ => measurableSet_Iio
  set K := ENNReal.ofReal (ψ ⟨0, by omega⟩ (fun _ => c)) with hK
  have hint : ∫⁻ y, R.indicator (fun _ => K) y ∂(Measure.pi fun _ => bidLaw E β θ) =
      K * ENNReal.ofReal (cdfOf (bidLaw E β θ) x) ^ m := by
    rw [lintegral_indicator_const hR, Measure.pi_pi, ← bidLaw_Iio E β hβ hθ x]
    simp
  rw [← hint]
  apply PM.le_cost E β hβ hθ ψ tb i v x _ (measurable_const.indicator hR)
  filter_upwards [PM.ae_pi_all _ _ (fun _ => hGc)] with y hy
  by_cases hyR : y ∈ R
  · rw [indicator_of_mem hyR]
    have hyx : ∀ j, y j < x := fun j => hyR j (mem_univ _)
    unfold PM.Phi
    rw [PM.rank_insertNth_zero tb i x y hyx]
    apply ENNReal.ofReal_le_ofReal
    apply hψ.2.2.1 _ _ _ (fun _ => hc0)
    intro k
    rcases Fin.eq_self_or_eq_succAbove i k with rfl | ⟨j, rfl⟩
    · simpa using hx
    · simpa using hy j
  · rw [indicator_of_notMem hyR]; exact zero_le
theorem cost_upper (E : ValueFamily) (n : ℕ) (hn : 2 ≤ n) (ψ : Fin n → (Fin n → ℝ) → ℝ)
    (hψ : IsStandardAuction ψ) (tb : TieBreak n) (β : ℝ → ℝ → ℝ) (hβ : GoodBid E β)
    {θ : ℝ} (hθ : θ ∈ E.Θ) (i : Fin n) (v x d : ℝ) (hx0 : 0 ≤ x) (hxd : x ≤ d)
    (hd : ∀ w ∈ E.I θ, β θ w ≤ d) :
    cost (standardMech ψ tb 1) (iidGiven (E.valueLaw θ) i v) (β θ) i x ≤
      ENNReal.ofReal (ψ ⟨0, by omega⟩ (fun _ => d)) *
          ENNReal.ofReal (cdfOf (bidLaw E β θ) x) ^ (n - 1) +
        (1 - ENNReal.ofReal (cdfOf (bidLaw E β θ) x) ^ (n - 1)) *
          ∑ k : Fin n, ENNReal.ofReal (ψ k (fun _ => d)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have := bidLaw_isProb E β hβ hθ
  have hG0 : ∀ᵐ a ∂(bidLaw E β θ), 0 ≤ a := PM.ae_ge_of _ 0 (PM.bidLaw_Iio_zero E β hβ hθ)
  have hGd : ∀ᵐ a ∂(bidLaw E β θ), a ≤ d := by
    rw [ae_iff]
    have : {a : ℝ | ¬ a ≤ d} = Ioi d := by ext; simp
    rw [this]; exact bidLaw_Ioi_of_bound E β hβ hθ d hd
  set R : Set (Fin m → ℝ) := univ.pi (fun _ => Iio x) with hRdef
  have hR : MeasurableSet R := MeasurableSet.univ_pi fun _ => measurableSet_Iio
  set K0 := ENNReal.ofReal (ψ ⟨0, by omega⟩ (fun _ => d)) with hK0
  set Ks := ∑ k : Fin (m + 1), ENNReal.ofReal (ψ k (fun _ => d)) with hKs
  have hRm : (Measure.pi fun _ : Fin m => bidLaw E β θ) R =
      ENNReal.ofReal (cdfOf (bidLaw E β θ) x) ^ m := by
    rw [Measure.pi_pi, ← bidLaw_Iio E β hβ hθ x]
    simp
  have hint : ∫⁻ y, (R.indicator (fun _ => K0) y + Rᶜ.indicator (fun _ => Ks) y)
      ∂(Measure.pi fun _ => bidLaw E β θ) =
      K0 * ENNReal.ofReal (cdfOf (bidLaw E β θ) x) ^ m +
        (1 - ENNReal.ofReal (cdfOf (bidLaw E β θ) x) ^ m) * Ks := by
    rw [lintegral_add_left (measurable_const.indicator hR), lintegral_indicator_const hR,
      lintegral_indicator_const hR.compl, prob_compl_eq_one_sub hR, hRm, mul_comm Ks]
  rw [← hint]
  apply PM.cost_le E β hβ hθ ψ tb i v x _
    ((measurable_const.indicator hR).add (measurable_const.indicator hR.compl))
  filter_upwards [PM.ae_pi_all _ _ (fun _ => hG0), PM.ae_pi_all _ _ (fun _ => hGd)]
    with y hy0 hyd
  have hle : ∀ k, ENNReal.ofReal (ψ k (Fin.insertNth (α := fun _ => ℝ) i x y)) ≤
      ENNReal.ofReal (ψ k (fun _ => d)) := by
    intro k
    apply ENNReal.ofReal_le_ofReal
    apply hψ.2.2.1 _ _ _ (PM.insertNth_nonneg i hx0 hy0)
    intro k'
    rcases Fin.eq_self_or_eq_succAbove i k' with rfl | ⟨j, rfl⟩
    · simpa using hxd
    · simpa using hyd j
  unfold PM.Phi
  rw [Pi.add_apply]
  by_cases hyR : y ∈ R
  · rw [indicator_of_mem hyR, indicator_of_notMem (show y ∉ Rᶜ from fun h => h hyR), add_zero]
    have hyx : ∀ j, y j < x := fun j => hyR j (mem_univ _)
    rw [PM.rank_insertNth_zero tb i x y hyx]
    exact hle _
  · rw [indicator_of_notMem hyR, indicator_of_mem (show y ∈ Rᶜ from hyR), zero_add]
    exact (hle _).trans (Finset.single_le_sum (f := fun k => ENNReal.ofReal (ψ k (fun _ => d)))
      (fun _ _ => zero_le) (Finset.mem_univ _))
end AEL
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal
noncomputable section
namespace AEL.PA1
open AuctionsExperiments AEL
theorem orderStat_one_ge {n : ℕ} (hn : 1 ≤ n) (b : Fin n → ℝ) (i : Fin n) :
    b i ≤ orderStat b 1 := by
  unfold orderStat
  rw [dif_pos ⟨le_rfl, hn⟩]
  have hm := Tuple.monotone_sort b
  have hle : (Tuple.sort b).symm i ≤ ⟨n - 1, by omega⟩ := by
    rw [Fin.le_def]
    have := ((Tuple.sort b).symm i).isLt
    simp only
    omega
  have h2 := hm hle
  simp only [Function.comp, Equiv.apply_symm_apply] at h2
  exact h2
theorem orderStat_one_exists {n : ℕ} (hn : 1 ≤ n) (b : Fin n → ℝ) :
    ∃ j, orderStat b 1 = b j := by
  unfold orderStat
  rw [dif_pos ⟨le_rfl, hn⟩]
  exact ⟨_, rfl⟩
theorem kthPrice_one_standard {n : ℕ} (hn : 1 ≤ n) : IsStandardAuction (kthPrice n 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro ℓ
    unfold kthPrice
    by_cases h : ℓ.val = 0
    · simp only [h, if_true]
      have hs : (Finset.univ : Finset (Fin n)).Nonempty := ⟨ℓ, Finset.mem_univ _⟩
      have heq : (fun b : Fin n → ℝ => orderStat b 1) =
          (Finset.univ.sup' hs (fun i (b : Fin n → ℝ) => b i)) := by
        funext b
        rw [Finset.sup'_apply]
        apply le_antisymm
        · obtain ⟨j, hj⟩ := orderStat_one_exists hn b
          rw [hj]
          exact Finset.le_sup' (fun i => b i) (Finset.mem_univ j)
        · exact Finset.sup'_le _ _ (fun i _ => orderStat_one_ge hn b i)
      rw [heq]
      exact Finset.measurable_sup' hs (fun i _ => measurable_pi_apply i)
    · simp only [h, if_false]
      exact measurable_const
  · intro ℓ b hb
    unfold kthPrice
    split_ifs
    · obtain ⟨j, hj⟩ := orderStat_one_exists hn b
      rw [hj]; exact hb j
    · exact le_rfl
  · intro ℓ b b' _ hbb'
    unfold kthPrice
    split_ifs
    · obtain ⟨j, hj⟩ := orderStat_one_exists hn b
      rw [hj]; exact (hbb' j).trans (orderStat_one_ge hn b' j)
    · exact le_rfl
  · intro ℓ b σ
    unfold kthPrice
    split_ifs
    · apply le_antisymm
      · obtain ⟨j, hj⟩ := orderStat_one_exists hn (b ∘ σ)
        rw [hj]; exact orderStat_one_ge hn b (σ j)
      · obtain ⟨j, hj⟩ := orderStat_one_exists hn b
        rw [hj]
        have := orderStat_one_ge hn (b ∘ σ) (σ.symm j)
        simpa [Function.comp] using this
    · rfl
  · intro ℓ b _ h
    unfold kthPrice
    split_ifs with h0
    · rw [h0] at h; simpa using h
    · rfl
theorem goodOf {E : ValueFamily} {n : ℕ} {ψ : Fin n → (Fin n → ℝ) → ℝ} {tb : TieBreak n}
    {β : ℝ → ℝ → ℝ} (h : IsSymMonoEq E n ψ tb β) : GoodBid E β :=
  fun θ hθ => ⟨(h θ hθ).1, (h θ hθ).2.1, (h θ hθ).2.2.1⟩
theorem key (E : ValueFamily) (n : ℕ) (hn : 2 ≤ n)
    (ψ : Fin n → (Fin n → ℝ) → ℝ) (hψ : IsStandardAuction ψ)
    (tb₁ tb : TieBreak n) (β₁ β : ℝ → ℝ → ℝ)
    (h₁ : IsSymMonoEq E n (kthPrice n 1) tb₁ β₁) (hβ : IsSymMonoEq E n ψ tb β)
    {t : ℝ} (ht : t ∈ E.Θ) (i : Fin n) {u : ℝ} (hu : u ∈ E.I t) :
    cost (standardMech ψ tb 1) (iidGiven (E.valueLaw t) i u) (β t) i (β t u) =
      ENNReal.ofReal (β₁ t u * E.cdf t u ^ (n - 1)) := by
  rw [revenue_equiv E n hn ψ hψ tb (β t) ht (hβ t ht) i hu,
    ← revenue_equiv E n hn (kthPrice n 1) (kthPrice_one_standard (by omega)) tb₁ (β₁ t) ht
      (h₁ t ht) i hu,
    cost_firstPrice E n hn tb₁ (β₁ t) ht (h₁ t ht).1 (h₁ t ht).2.1 (h₁ t ht).2.2.1 i u hu]
theorem cdfOf_pos_iff (E : ValueFamily) (β : ℝ → ℝ → ℝ) (hβ : GoodBid E β) {t : ℝ}
    (ht : t ∈ E.Θ) (x : ℝ) : 0 < cdfOf (bidLaw E β t) x ↔ β t (E.vlo t) < x := by
  rw [cdfOf_bidLaw E β hβ ht x]
  constructor
  · intro h
    by_contra hx
    rw [not_lt] at hx
    rw [leftInv_of_le E β hβ ht hx, cdf_of_le_vlo E ht le_rfl] at h
    exact lt_irrefl _ h
  · intro hx
    apply cdf_pos E ht
    by_cases h2 : (x : EReal) < extBid E β t (E.vhi t)
    · exact (leftInv_interior E β hβ ht hx h2).1.1
    · rw [leftInv_of_ge E β hβ ht (not_lt.1 h2)]
      exact E.vlo_lt_vhi t ht
theorem cdfOf_lt_one_iff (E : ValueFamily) (β : ℝ → ℝ → ℝ) (hβ : GoodBid E β) {t : ℝ}
    (ht : t ∈ E.Θ) (x : ℝ) :
    cdfOf (bidLaw E β t) x < 1 ↔ (x : EReal) < extBid E β t (E.vhi t) := by
  rw [cdfOf_bidLaw E β hβ ht x]
  constructor
  · intro h
    by_contra hx
    rw [not_lt] at hx
    rw [leftInv_of_ge E β hβ ht hx, cdf_of_vhi_le E ht le_rfl] at h
    exact lt_irrefl _ h
  · intro hx
    by_cases h1 : β t (E.vlo t) < x
    · exact cdf_lt_one E ht (leftInv_interior E β hβ ht h1 hx).1.2
    · rw [leftInv_of_le E β hβ ht (not_lt.1 h1), cdf_of_le_vlo E ht le_rfl]
      exact zero_lt_one
theorem fosd (E : ValueFamily) (β : ℝ → ℝ → ℝ) (hβ : GoodBid E β) {θ θ' : ℝ}
    (hθ : θ ∈ E.Θ) (hθ' : θ' ∈ E.Θ) (hLR : LRle (bidLaw E β θ') (bidLaw E β θ)) (x : ℝ) :
    cdfOf (bidLaw E β θ) x ≤ cdfOf (bidLaw E β θ') x := by
  have := bidLaw_isProb E β hβ hθ
  have := bidLaw_isProb E β hβ hθ'
  exact ENNReal.toReal_mono (measure_ne_top _ _) (LRle_Iic hLR x)
theorem phi_mono (E : ValueFamily) (β₁ β : ℝ → ℝ → ℝ) (hg1 : GoodBid E β₁) (hg : GoodBid E β)
    {t : ℝ} (ht : t ∈ E.Θ) : Monotone (fun y => extBid E β₁ t (leftInv E β t y)) :=
  fun _ _ hxy => extBid_monotoneOn E β₁ hg1 ht (leftInv_mem E β ht _) (leftInv_mem E β ht _)
    (leftInv_monotone E β hg ht hxy)
theorem phi_cont (E : ValueFamily) (β₁ β : ℝ → ℝ → ℝ) (hg1 : GoodBid E β₁) (hg : GoodBid E β)
    {t : ℝ} (ht : t ∈ E.Θ) : Continuous (fun y => extBid E β₁ t (leftInv E β t y)) :=
  (extBid_continuousOn E β₁ hg1 ht).comp_continuous (leftInv_continuous E β hg ht)
    (fun y => leftInv_mem E β ht y)
theorem arith1 {a a' p p' : ℝ} (k : ℕ) (ha : 0 ≤ a) (ha' : 0 ≤ a') (hp : 0 < p) (hp' : 0 < p')
    (h : ENNReal.ofReal (a' * p' ^ k) * ENNReal.ofReal p ^ k ≤
      ENNReal.ofReal (a * p ^ k) * ENNReal.ofReal p' ^ k) : a' ≤ a := by
  have e1 : ENNReal.ofReal (a' * p' ^ k) * ENNReal.ofReal p ^ k =
      ENNReal.ofReal (a' * p' ^ k * p ^ k) := by
    rw [ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ a' * p' ^ k), ENNReal.ofReal_pow hp.le]
  have e2 : ENNReal.ofReal (a * p ^ k) * ENNReal.ofReal p' ^ k =
      ENNReal.ofReal (a * p ^ k * p' ^ k) := by
    rw [ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ a * p ^ k), ENNReal.ofReal_pow hp'.le]
  rw [e1, e2, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  have hq : 0 < p' ^ k * p ^ k := by positivity
  have : a' * (p' ^ k * p ^ k) ≤ a * (p' ^ k * p ^ k) := by
    calc a' * (p' ^ k * p ^ k) = a' * p' ^ k * p ^ k := by ring
      _ ≤ a * p ^ k * p' ^ k := h
      _ = a * (p' ^ k * p ^ k) := by ring
  exact le_of_mul_le_mul_right this hq
theorem arith2 {a P0 S F : ℝ} (k : ℕ) (hP0 : 0 ≤ P0) (hS : 0 ≤ S) (hF0 : 0 < F) (hF1 : F ≤ 1)
    (h : ENNReal.ofReal (a * F ^ k) ≤ ENNReal.ofReal P0 * ENNReal.ofReal F ^ k +
      (1 - ENNReal.ofReal F ^ k) * ENNReal.ofReal S) :
    a ≤ P0 + (1 / F ^ k - 1) * S := by
  have hFk : F ^ k ≤ 1 := pow_le_one₀ hF0.le hF1
  have hFk0 : 0 < F ^ k := pow_pos hF0 k
  have hnn : 0 ≤ P0 * F ^ k + (1 - F ^ k) * S :=
    add_nonneg (mul_nonneg hP0 hFk0.le) (mul_nonneg (sub_nonneg.2 hFk) hS)
  have e : ENNReal.ofReal P0 * ENNReal.ofReal F ^ k +
      (1 - ENNReal.ofReal F ^ k) * ENNReal.ofReal S =
      ENNReal.ofReal (P0 * F ^ k + (1 - F ^ k) * S) := by
    rw [ENNReal.ofReal_add (mul_nonneg hP0 hFk0.le) (mul_nonneg (sub_nonneg.2 hFk) hS),
      ENNReal.ofReal_mul hP0, ENNReal.ofReal_mul (sub_nonneg.2 hFk),
      ENNReal.ofReal_sub _ hFk0.le, ENNReal.ofReal_one, ENNReal.ofReal_pow hF0.le]
  rw [e, ENNReal.ofReal_le_ofReal_iff hnn] at h
  have e2 : P0 + (1 / F ^ k - 1) * S = (P0 * F ^ k + (1 - F ^ k) * S) / F ^ k := by
    field_simp
  rw [e2, le_div_iff₀ hFk0]
  exact h
theorem arith3 {P a F : ℝ} (k : ℕ) (hP : 0 ≤ P) (ha : 0 ≤ a) (hF : 0 < F)
    (h : ENNReal.ofReal P * ENNReal.ofReal F ^ k ≤ ENNReal.ofReal (a * F ^ k)) : P ≤ a := by
  have hFk0 : 0 < F ^ k := pow_pos hF k
  rw [← ENNReal.ofReal_pow hF.le, ← ENNReal.ofReal_mul hP,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg ha hFk0.le)] at h
  exact le_of_mul_le_mul_right h hFk0
theorem interior (E : ValueFamily) (n : ℕ) (hn : 2 ≤ n)
    (ψ : Fin n → (Fin n → ℝ) → ℝ) (hψ : IsStandardAuction ψ)
    (tb₁ tb : TieBreak n) (β₁ β : ℝ → ℝ → ℝ)
    (h₁ : IsSymMonoEq E n (kthPrice n 1) tb₁ β₁) (hβ : IsSymMonoEq E n ψ tb β)
    (hG : FamilyMLRP E.Θ (bidLaw E β)) {θ θ' : ℝ} (hθ : θ ∈ E.Θ) (hθ' : θ' ∈ E.Θ)
    (hlt : θ' < θ) {y : ℝ} (h1 : β θ (E.vlo θ) < y)
    (h2 : (y : EReal) < extBid E β θ' (E.vhi θ')) :
    extBid E β₁ θ' (leftInv E β θ' y) ≤ extBid E β₁ θ (leftInv E β θ y) := by
  have hg := goodOf hβ
  have hg1 := goodOf h₁
  have hLR := hG θ hθ θ' hθ' hlt
  have hF := fosd E β hg hθ hθ' hLR y
  have hp : 0 < cdfOf (bidLaw E β θ) y := (cdfOf_pos_iff E β hg hθ y).2 h1
  have h1' : β θ' (E.vlo θ') < y := (cdfOf_pos_iff E β hg hθ' y).1 (hp.trans_le hF)
  have h2' : (y : EReal) < extBid E β θ (E.vhi θ) :=
    (cdfOf_lt_one_iff E β hg hθ y).1 (hF.trans_lt ((cdfOf_lt_one_iff E β hg hθ' y).2 h2))
  have hc := cdfOf_bidLaw E β hg hθ y
  have hc' := cdfOf_bidLaw E β hg hθ' y
  obtain ⟨hu, hbu⟩ := leftInv_interior E β hg hθ h1 h2'
  obtain ⟨hu', hbu'⟩ := leftInv_interior E β hg hθ' h1' h2
  have hm := cost_ratio_mono E n hn ψ hψ tb β hg hθ hθ' hLR ⟨0, by omega⟩
    (leftInv E β θ y) (leftInv E β θ' y) y hp
  have hk := key E n hn ψ hψ tb₁ tb β₁ β h₁ hβ hθ ⟨0, by omega⟩ (u := leftInv E β θ y)
    ⟨hu.1.le, hu.2⟩
  have hk' := key E n hn ψ hψ tb₁ tb β₁ β h₁ hβ hθ' ⟨0, by omega⟩ (u := leftInv E β θ' y)
    ⟨hu'.1.le, hu'.2⟩
  rw [hbu] at hk
  rw [hbu'] at hk'
  rw [hk, hk', hc, hc'] at hm
  rw [extBid_of_lt E β₁ hu.2, extBid_of_lt E β₁ hu'.2, EReal.coe_le_coe_iff]
  rw [hc] at hp
  have hp' : 0 < E.cdf θ' (leftInv E β θ' y) := cdf_pos E hθ' hu'.1
  exact arith1 (n - 1) ((hg1 θ hθ).2.2 _ ⟨hu.1.le, hu.2⟩) ((hg1 θ' hθ').2.2 _ ⟨hu'.1.le, hu'.2⟩)
    hp hp' hm
theorem upper_bound (E : ValueFamily) (n : ℕ) (hn : 2 ≤ n)
    (ψ : Fin n → (Fin n → ℝ) → ℝ) (hψ : IsStandardAuction ψ)
    (tb₁ tb : TieBreak n) (β₁ β : ℝ → ℝ → ℝ)
    (h₁ : IsSymMonoEq E n (kthPrice n 1) tb₁ β₁) (hβ : IsSymMonoEq E n ψ tb β)
    {θ' : ℝ} (hθ' : θ' ∈ E.Θ) {d : ℝ} (hd0 : 0 ≤ d)
    (hD : extBid E β θ' (E.vhi θ') ≤ (d : EReal)) :
    ∀ u' ∈ E.I θ', β₁ θ' u' ≤ ψ ⟨0, by omega⟩ (fun _ => d) := by
  have hg := goodOf hβ
  have hg1 := goodOf h₁
  intro u' hu'
  have hdall : ∀ w ∈ E.I θ', β θ' w ≤ d := fun w hw =>
    EReal.coe_le_coe_iff.1 ((bid_le_extBid_top E β hg hθ' hw).trans hD)
  set P0 := ψ ⟨0, by omega⟩ (fun _ => d) with hP0def
  set S := ∑ j : Fin n, ψ j (fun _ => d) with hSdef
  have hdnn : ∀ i : Fin n, 0 ≤ (fun _ : Fin n => d) i := fun _ => hd0
  have hP0 : 0 ≤ P0 := hψ.2.1 _ _ hdnn
  have hS : 0 ≤ S := Finset.sum_nonneg (fun j _ => hψ.2.1 j _ hdnn)
  have hbound : ∀ u'' ∈ Ioo u' (E.vhi θ'),
      β₁ θ' u' ≤ P0 + (1 / E.cdf θ' u'' ^ (n - 1) - 1) * S := by
    intro u'' hu''
    have hu''I : u'' ∈ E.I θ' := ⟨hu'.1.trans hu''.1.le, hu''.2⟩
    have hmono : β₁ θ' u' ≤ β₁ θ' u'' :=
      (hg1 θ' hθ').2.1.monotoneOn hu' hu''I hu''.1.le
    have hc := cost_upper E n hn ψ hψ tb β hg hθ' ⟨0, by omega⟩ u'' (β θ' u'') d
      ((hg θ' hθ').2.2 _ hu''I) (hdall _ hu''I) hdall
    rw [key E n hn ψ hψ tb₁ tb β₁ β h₁ hβ hθ' ⟨0, by omega⟩ hu''I,
      cdfOf_bidLaw E β hg hθ', leftInv_bid E β hg hθ' hu''I,
      ← ENNReal.ofReal_sum_of_nonneg (fun j _ => hψ.2.1 j _ hdnn)] at hc
    have hF0 : 0 < E.cdf θ' u'' := cdf_pos E hθ' (lt_of_le_of_lt hu'.1 hu''.1)
    exact hmono.trans (arith2 (n - 1) hP0 hS hF0 (cdf_le_one E hθ' _) hc)
  have hcF : ContinuousAt (fun u => E.cdf θ' u ^ (n - 1)) (E.vhi θ') :=
    ((cdf_continuous E hθ').pow _).continuousAt
  have h1 : E.cdf θ' (E.vhi θ') ^ (n - 1) = 1 := by
    rw [cdf_of_vhi_le E hθ' le_rfl, one_pow]
  have hgc : ContinuousAt (fun u => P0 + (1 / E.cdf θ' u ^ (n - 1) - 1) * S) (E.vhi θ') :=
    continuousAt_const.add (((continuousAt_const.div hcF (by rw [h1]; exact one_ne_zero)).sub
      continuousAt_const).mul continuousAt_const)
  have ht : Tendsto (fun u => P0 + (1 / E.cdf θ' u ^ (n - 1) - 1) * S) (𝓝[<] (E.vhi θ'))
      (𝓝 P0) := by
    have := hgc.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio (E.vhi θ')))
    convert this using 2
    show P0 = P0 + (1 / E.cdf θ' (E.vhi θ') ^ (n - 1) - 1) * S
    rw [h1]; ring
  exact ge_of_tendsto ht (Filter.mem_of_superset (Ioo_mem_nhdsLT hu'.2) hbound)
theorem lower_bound (E : ValueFamily) (n : ℕ) (hn : 2 ≤ n)
    (ψ : Fin n → (Fin n → ℝ) → ℝ) (hψ : IsStandardAuction ψ)
    (tb₁ tb : TieBreak n) (β₁ β : ℝ → ℝ → ℝ)
    (h₁ : IsSymMonoEq E n (kthPrice n 1) tb₁ β₁) (hβ : IsSymMonoEq E n ψ tb β)
    {θ : ℝ} (hθ : θ ∈ E.Θ) {d : ℝ} (hd0 : 0 ≤ d) (hdc : d ≤ β θ (E.vlo θ)) :
    ψ ⟨0, by omega⟩ (fun _ => d) ≤ β₁ θ (E.vlo θ) := by
  have hg := goodOf hβ
  have hg1 := goodOf h₁
  have hlohi := E.vlo_lt_vhi θ hθ
  have hloI : E.vlo θ ∈ E.I θ := ⟨le_rfl, hlohi⟩
  have hc0 : 0 ≤ β θ (E.vlo θ) := (hg θ hθ).2.2 _ hloI
  have hmon : ψ ⟨0, by omega⟩ (fun _ => d) ≤ ψ ⟨0, by omega⟩ (fun _ => β θ (E.vlo θ)) :=
    hψ.2.2.1 _ _ _ (fun _ => hd0) (fun _ => hdc)
  have hP : 0 ≤ ψ ⟨0, by omega⟩ (fun _ => β θ (E.vlo θ)) := hψ.2.1 _ _ (fun _ => hc0)
  have hb : ∀ u ∈ Ioo (E.vlo θ) (E.vhi θ),
      ψ ⟨0, by omega⟩ (fun _ => d) ≤ β₁ θ u := by
    intro u hu
    have huI : u ∈ E.I θ := ⟨hu.1.le, hu.2⟩
    have hc := cost_lower E n hn ψ hψ tb β hg hθ ⟨0, by omega⟩ u (β θ u)
      ((hg θ hθ).2.1.monotoneOn hloI huI hu.1.le)
    rw [key E n hn ψ hψ tb₁ tb β₁ β h₁ hβ hθ ⟨0, by omega⟩ huI,
      cdfOf_bidLaw E β hg hθ, leftInv_bid E β hg hθ huI] at hc
    exact hmon.trans (arith3 (n - 1) hP ((hg1 θ hθ).2.2 _ huI) (cdf_pos E hθ hu.1) hc)
  have hcw : ContinuousWithinAt (β₁ θ) (Ioi (E.vlo θ)) (E.vlo θ) :=
    ((hg1 θ hθ).1 _ hloI).mono_of_mem_nhdsWithin (Ico_mem_nhdsGT hlohi)
  exact ge_of_tendsto hcw.tendsto (Filter.mem_of_superset (Ioo_mem_nhdsGT hlohi) hb)
theorem main_ineq (E : ValueFamily) (n : ℕ) (hn : 2 ≤ n)
    (ψ : Fin n → (Fin n → ℝ) → ℝ) (hψ : IsStandardAuction ψ)
    (tb₁ tb : TieBreak n) (β₁ β : ℝ → ℝ → ℝ)
    (h₁ : IsSymMonoEq E n (kthPrice n 1) tb₁ β₁) (hβ : IsSymMonoEq E n ψ tb β)
    (hG : FamilyMLRP E.Θ (bidLaw E β)) {θ θ' : ℝ} (hθ : θ ∈ E.Θ) (hθ' : θ' ∈ E.Θ)
    (hlt : θ' < θ) (x : ℝ) :
    extBid E β₁ θ' (leftInv E β θ' x) ≤ extBid E β₁ θ (leftInv E β θ x) := by
  have hg := goodOf hβ
  have hg1 := goodOf h₁
  have hmono := phi_mono E β₁ β hg1 hg hθ
  have hmono' := phi_mono E β₁ β hg1 hg hθ'
  have hcont := phi_cont E β₁ β hg1 hg hθ
  have hcont' := phi_cont E β₁ β hg1 hg hθ'
  set a := β θ (E.vlo θ) with ha
  set D' := extBid E β θ' (E.vhi θ') with hD'
  have hD'0 : (0 : EReal) ≤ D' := by
    have hloI : E.vlo θ' ∈ E.I θ' := ⟨le_rfl, E.vlo_lt_vhi θ' hθ'⟩
    exact (EReal.coe_le_coe_iff.2 ((hg θ' hθ').2.2 _ hloI)).trans
      (bid_le_extBid_top E β hg hθ' hloI)
  have hD'bot : D' ≠ ⊥ := ne_bot_of_le_ne_bot (by simp) hD'0
  by_cases hA : (a : EReal) < D'
  · 
    obtain ⟨b, hab, hbD, hxb⟩ : ∃ b : ℝ, a < b ∧ (b : EReal) ≤ D' ∧ (x ≤ b ∨ D' = b) := by
      by_cases htop : D' = ⊤
      · refine ⟨max x a + 1, by linarith [le_max_right x a], by rw [htop]; exact le_top,
          Or.inl (by linarith [le_max_left x a])⟩
      · refine ⟨D'.toReal, ?_, by rw [EReal.coe_toReal htop hD'bot], Or.inr
          (EReal.coe_toReal htop hD'bot).symm⟩
        rw [← EReal.coe_lt_coe_iff, EReal.coe_toReal htop hD'bot]
        exact hA
    have hS : IsClosed {y : ℝ | extBid E β₁ θ' (leftInv E β θ' y) ≤
        extBid E β₁ θ (leftInv E β θ y)} := isClosed_le hcont' hcont
    have hsub : Ioo a b ⊆ {y : ℝ | extBid E β₁ θ' (leftInv E β θ' y) ≤
        extBid E β₁ θ (leftInv E β θ y)} := by
      intro y hy
      exact interior E n hn ψ hψ tb₁ tb β₁ β h₁ hβ hG hθ hθ' hlt hy.1
        (lt_of_lt_of_le (EReal.coe_lt_coe_iff.2 hy.2) hbD)
    have hIcc : Icc a b ⊆ {y : ℝ | extBid E β₁ θ' (leftInv E β θ' y) ≤
        extBid E β₁ θ (leftInv E β θ y)} := by
      rw [← closure_Ioo (ne_of_lt hab)]
      exact closure_minimal hsub hS
    rcases lt_or_ge x a with hxa | hxa
    · have e1 : leftInv E β θ x = leftInv E β θ a := by
        rw [leftInv_of_le E β hg hθ hxa.le, leftInv_of_le E β hg hθ le_rfl]
      calc extBid E β₁ θ' (leftInv E β θ' x) ≤ extBid E β₁ θ' (leftInv E β θ' a) :=
            hmono' hxa.le
        _ ≤ extBid E β₁ θ (leftInv E β θ a) := hIcc ⟨le_rfl, hab.le⟩
        _ = extBid E β₁ θ (leftInv E β θ x) := by rw [e1]
    · rcases le_or_gt x b with hxb' | hxb'
      · exact hIcc ⟨hxa, hxb'⟩
      · have hDb : D' = b := by
          rcases hxb with h | h
          · exact absurd h (not_le.2 hxb')
          · exact h
        have e1 : leftInv E β θ' x = leftInv E β θ' b := by
          rw [leftInv_of_ge E β hg hθ' (x := x) (by
                rw [← hD', hDb]; exact EReal.coe_le_coe_iff.2 hxb'.le),
            leftInv_of_ge E β hg hθ' (x := b) (by rw [← hD', hDb])]
        calc extBid E β₁ θ' (leftInv E β θ' x) = extBid E β₁ θ' (leftInv E β θ' b) := by
              rw [e1]
          _ ≤ extBid E β₁ θ (leftInv E β θ b) := hIcc ⟨hab.le, le_rfl⟩
          _ ≤ extBid E β₁ θ (leftInv E β θ x) := hmono hxb'.le
  · 
    rw [not_lt] at hA
    have htop : D' ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top a) hA
    set d := D'.toReal with hd
    have hdD : (d : EReal) = D' := EReal.coe_toReal htop hD'bot
    have hd0 : 0 ≤ d := by
      rw [← EReal.coe_le_coe_iff, hdD]; exact hD'0
    have hda : d ≤ a := by
      rw [← EReal.coe_le_coe_iff, hdD]; exact hA
    have hup := upper_bound E n hn ψ hψ tb₁ tb β₁ β h₁ hβ hθ' hd0 hdD.ge
    have hlow := lower_bound E n hn ψ hψ tb₁ tb β₁ β h₁ hβ hθ hd0 hda
    have hlohi := E.vlo_lt_vhi θ hθ
    have hlohi' := E.vlo_lt_vhi θ' hθ'
    have hsup : extBid E β₁ θ' (E.vhi θ') ≤ ((ψ ⟨0, by omega⟩ (fun _ => d) : ℝ) : EReal) := by
      unfold extBid
      rw [if_neg (lt_irrefl _)]
      apply sSup_le
      rintro _ ⟨w, hw, rfl⟩
      exact EReal.coe_le_coe_iff.2 (hup w hw)
    calc extBid E β₁ θ' (leftInv E β θ' x) ≤ extBid E β₁ θ' (E.vhi θ') :=
          extBid_monotoneOn E β₁ hg1 hθ' (leftInv_mem E β hθ' x)
            (right_mem_Icc.2 hlohi'.le) (leftInv_mem E β hθ' x).2
      _ ≤ ((ψ ⟨0, by omega⟩ (fun _ => d) : ℝ) : EReal) := hsup
      _ ≤ (β₁ θ (E.vlo θ) : EReal) := EReal.coe_le_coe_iff.2 hlow
      _ = extBid E β₁ θ (E.vlo θ) := (extBid_of_lt E β₁ hlohi).symm
      _ ≤ extBid E β₁ θ (leftInv E β θ x) :=
          extBid_monotoneOn E β₁ hg1 hθ (left_mem_Icc.2 hlohi.le) (leftInv_mem E β hθ x)
            (leftInv_mem E β hθ x).1
end AEL.PA1
namespace AEL
open AuctionsExperiments
theorem theorem_1_main (E : ValueFamily) (hE : E.MLRP) (n : ℕ) (hn : 2 ≤ n)
    (ψ : Fin n → (Fin n → ℝ) → ℝ) (hψ : IsStandardAuction ψ)
    (tb₁ tb : TieBreak n) (β₁ β : ℝ → ℝ → ℝ)
    (h₁ : IsSymMonoEq E n (kthPrice n 1) tb₁ β₁) (hβ : IsSymMonoEq E n ψ tb β)
    (hG : FamilyMLRP E.Θ (bidLaw E β)) :
    MoreAccurate E.Θ (bidLaw E β₁) (bidLaw E β) := by
  refine (lemma_1 E β₁ β (PA1.goodOf h₁) (PA1.goodOf hβ)).2 ?_
  intro θ hθ θ' hθ' hlt x _
  exact PA1.main_ineq E n hn ψ hψ tb₁ tb β₁ β h₁ hβ hG hθ hθ' hlt x
end AEL
open AuctionsExperiments
theorem solution (E : ValueFamily) (hE : E.MLRP) (n : ℕ) (hn : 2 ≤ n)
    (ψ : Fin n → (Fin n → ℝ) → ℝ) (hψ : IsStandardAuction ψ)
    (tb₁ tb : TieBreak n) (β₁ β : ℝ → ℝ → ℝ)
    (h₁ : IsSymMonoEq E n (kthPrice n 1) tb₁ β₁) (hβ : IsSymMonoEq E n ψ tb β)
    (hG : FamilyMLRP E.Θ (bidLaw E β)) :
    MoreAccurate E.Θ (bidLaw E β₁) (bidLaw E β) :=
  AEL.theorem_1_main E hE n hn ψ hψ tb₁ tb β₁ β h₁ hβ hG
