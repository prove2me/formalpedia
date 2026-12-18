-- Prove2me | solution 1 for NatInvMeasMWU.claim_5_3_2_unique_acim
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T06:28:31.327919+00:00
-- url     : https://prove2.me/submissions/028a4008-4d58-4842-9692-59efe8510a1d

import Theorems.hex_5a.hex_dd.Thm_NatInvMeasMWU_claim_5_3_2_params_exist
import Theorems.hex_5e.hex_0f.Thm_NatInvMeasMWU_claim_5_3_2_acim_exists
import Theorems.hex_de.hex_02.Thm_NatInvMeasMWU_claim_5_3_2_lebesgue_ergodic

set_option autoImplicit false

open MeasureTheory Filter Topology
open scoped ENNReal

namespace C532Aux

/-- An invariant measure absolutely continuous w.r.t. a pre-ergodic reference measure is ergodic. -/
theorem ergodic_of_ac {α : Type*} [MeasurableSpace α] {f : α → α} {ref μ : Measure α}
    (herg : PreErgodic f ref) (hμ : MeasurePreserving f μ μ) (hac : μ ≪ ref) : Ergodic f μ :=
  ⟨hμ, ⟨fun _s hs hfs => (herg.aeconst_set hs hfs).anti hac.ae_le⟩⟩

/-- Uniqueness of invariant probability measures absolutely continuous w.r.t. a pre-ergodic
reference measure. -/
theorem acip_unique {α : Type*} [MeasurableSpace α] {f : α → α} (hf : Measurable f)
    {ref : Measure α} (herg : PreErgodic f ref) (μ ν : Measure α) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : MeasurePreserving f μ μ) (hν : MeasurePreserving f ν ν)
    (hμr : μ ≪ ref) (hνr : ν ≪ ref) : μ = ν := by
  set l : Measure α := (2 : ℝ≥0∞)⁻¹ • (μ + ν) with hl_def
  have hl : IsProbabilityMeasure l := by
    constructor
    simp only [hl_def, Measure.smul_apply, Measure.add_apply, measure_univ, smul_eq_mul]
    rw [one_add_one_eq_two]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  have hlp : MeasurePreserving f l l := by
    refine ⟨hf, ?_⟩
    rw [hl_def, Measure.map_smul, Measure.map_add _ _ hf, hμ.map_eq, hν.map_eq]
  have hlr : l ≪ ref := by
    intro s hs
    simp [hl_def, hμr hs, hνr hs]
  have herg_l := ergodic_of_ac herg hlp hlr
  have hμl : μ ≪ l := by
    intro s hs
    simp only [hl_def, Measure.smul_apply, Measure.add_apply, smul_eq_mul, mul_eq_zero,
      ENNReal.inv_eq_zero, ENNReal.ofNat_ne_top, false_or, add_eq_zero] at hs
    exact hs.1
  have hνl : ν ≪ l := by
    intro s hs
    simp only [hl_def, Measure.smul_apply, Measure.add_apply, smul_eq_mul, mul_eq_zero,
      ENNReal.inv_eq_zero, ENNReal.ofNat_ne_top, false_or, add_eq_zero] at hs
    exact hs.2
  rw [herg_l.eq_of_absolutelyContinuous hμ hμl, herg_l.eq_of_absolutelyContinuous hν hνl]

/-- No attracting periodic orbit can coexist with an invariant probability measure that is
absolutely continuous w.r.t. a pre-ergodic, atomless reference measure charging open sets. -/
theorem no_attracting {α : Type*} [MetricSpace α] [MeasurableSpace α] [BorelSpace α]
    {f : α → α} (hf : Continuous f) {ref : Measure α} (herg : PreErgodic f ref)
    (hopen : ∀ U : Set α, IsOpen U → U.Nonempty → ref U ≠ 0)
    (μ : Measure α) [IsProbabilityMeasure μ] (hμ : MeasurePreserving f μ μ) (hμr : μ ≪ ref)
    (hsing : ∀ x, ref {x} = 0) :
    ¬ ∃ p : ℕ, ∃ z : α, NatInvMeasMWU.IsAttractingPeriodicPt f p z := by
  rintro ⟨p, z, hp, -, U, hUo, hzU, hmaps, hconv⟩
  set A : Set α := ⋃ n : ℕ, f^[n] ⁻¹' U with hA
  have hAm : MeasurableSet A :=
    MeasurableSet.iUnion fun n => (hUo.preimage (hf.iterate n)).measurableSet
  have hAinv : f ⁻¹' A = A := by
    ext x
    simp only [hA, Set.mem_preimage, Set.mem_iUnion]
    constructor
    · rintro ⟨n, hn⟩
      exact ⟨n + 1, by rwa [Function.iterate_succ_apply]⟩
    · rintro ⟨n, hn⟩
      cases n with
      | zero =>
        refine ⟨p - 1, ?_⟩
        rw [← Function.iterate_succ_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel hp]
        exact hmaps hn
      | succ n => exact ⟨n, by rwa [Function.iterate_succ_apply] at hn⟩
  have hUA : U ⊆ A := fun x hx => Set.mem_iUnion.2 ⟨0, hx⟩
  have hrefA : ref Aᶜ = 0 := by
    rcases herg.measure_self_or_compl_eq_zero hAm hAinv with h | h
    · exact absurd (measure_mono_null hUA h) (hopen U hUo ⟨z, hzU⟩)
    · exact h
  have hμA : μ A = 1 := (prob_compl_eq_zero_iff hAm).1 (hμr hrefA)
  -- the orbit
  set S : Set α := (fun j => f^[j] z) '' (Set.Iio p) with hS
  have hSfin : S.Finite := (Set.finite_Iio p).image _
  have : NullSingletonClass μ := ⟨fun x => hμr (hsing x)⟩
  have hμS : μ S = 0 := hSfin.measure_zero μ
  obtain ⟨W, hSW, hWo, hWlt⟩ := Set.exists_isOpen_lt_of_lt S 1 (by rw [hμS]; norm_num)
  have hev : ∀ x ∈ A, ∀ᶠ k in atTop, f^[k] x ∈ W := by
    intro x hx
    obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hx
    have hconvy := hconv (f^[n] x) hn
    have hj : ∀ j ∈ Finset.range p, ∀ᶠ m in atTop, f^[j] ((f^[p])^[m] (f^[n] x)) ∈ W := by
      intro j hj
      have hjS : f^[j] z ∈ W := hSW ⟨j, Finset.mem_range.1 hj, rfl⟩
      exact ((hf.iterate j).tendsto z).comp hconvy (hWo.mem_nhds hjS)
    have hall := (Filter.eventually_all_finset (Finset.range p)).2 hj
    obtain ⟨M, hM⟩ := eventually_atTop.1 hall
    refine eventually_atTop.2 ⟨n + p * M, fun k hk => ?_⟩
    have hq : M ≤ (k - n) / p := by
      rw [Nat.le_div_iff_mul_le hp]
      have : p * M ≤ k - n := by omega
      linarith [mul_comm p M]
    have hr : (k - n) % p < p := Nat.mod_lt _ hp
    have hk' : k = (k - n) % p + p * ((k - n) / p) + n := by
      have := Nat.mod_add_div (k - n) p
      omega
    have key := hM ((k - n) / p) hq ((k - n) % p) (Finset.mem_range.2 hr)
    rw [← Function.iterate_mul, ← Function.iterate_add_apply, ← Function.iterate_add_apply,
      ← hk'] at key
    exact key
  -- measure estimate
  set E : ℕ → Set α := fun K => ⋂ k ∈ Set.Ici K, f^[k] ⁻¹' W with hE
  have hEmono : Monotone E := by
    intro K L hKL x hx
    simp only [hE, Set.mem_iInter, Set.mem_Ici] at hx ⊢
    exact fun k hk => hx k (hKL.trans hk)
  have hAE : A ⊆ ⋃ K, E K := by
    intro x hx
    obtain ⟨K, hK⟩ := eventually_atTop.1 (hev x hx)
    exact Set.mem_iUnion.2 ⟨K, by simp only [hE, Set.mem_iInter, Set.mem_Ici]; exact hK⟩
  have hEle : ∀ K, μ (E K) ≤ μ W := by
    intro K
    calc μ (E K) ≤ μ (f^[K] ⁻¹' W) :=
          measure_mono (Set.biInter_subset_of_mem (Set.mem_Ici.2 le_rfl))
      _ = μ W := (hμ.iterate K).measure_preimage hWo.measurableSet.nullMeasurableSet
  have : (1 : ℝ≥0∞) ≤ μ W := by
    calc (1 : ℝ≥0∞) = μ A := hμA.symm
      _ ≤ μ (⋃ K, E K) := measure_mono hAE
      _ = ⨆ K, μ (E K) := hEmono.measure_iUnion
      _ ≤ μ W := iSup_le hEle
  exact absurd hWlt (not_lt.2 this)

/-- Open nonempty subsets of `[0,1]` have positive Lebesgue measure. -/
theorem unitInterval_open_pos (U : Set unitInterval) (hU : IsOpen U) (hne : U.Nonempty) :
    (volume : Measure unitInterval) U ≠ 0 := by
  obtain ⟨z, hz⟩ := hne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU z hz
  set δ : ℝ := min (ε / 2) (1 / 2) with hδ
  have hδpos : 0 < δ := by positivity
  have hδε : δ < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hδh : δ ≤ 1 / 2 := min_le_right _ _
  have hz0 : 0 ≤ (z : ℝ) := z.2.1
  have hz1 : (z : ℝ) ≤ 1 := z.2.2
  by_cases hzh : (z : ℝ) ≤ 1 / 2
  · set w : unitInterval := ⟨z + δ, by constructor <;> linarith⟩
    have hsub : Set.Ioo z w ⊆ U := by
      intro t ht
      apply hball
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
      have h1 : (z : ℝ) < t := ht.1
      have h2 : (t : ℝ) < z + δ := ht.2
      rw [abs_lt]; constructor <;> linarith
    intro h0
    have := measure_mono_null hsub h0
    rw [unitInterval.volume_Ioo] at this
    simp only [w, ENNReal.ofReal_eq_zero] at this
    linarith
  · set w : unitInterval := ⟨z - δ, by constructor <;> linarith⟩
    have hsub : Set.Ioo w z ⊆ U := by
      intro t ht
      apply hball
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
      have h1 : (z : ℝ) - δ < t := ht.1
      have h2 : (t : ℝ) < z := ht.2
      rw [abs_lt]; constructor <;> linarith
    intro h0
    have := measure_mono_null hsub h0
    rw [unitInterval.volume_Ioo] at this
    simp only [w, ENNReal.ofReal_eq_zero] at this
    linarith

/-- `f_MW` is continuous on `[0,1]`. -/
theorem fMWI_continuous (a b : ℝ) : Continuous (NatInvMeasMWU.fMWI a b) := by
  have hc : ContinuousOn (NatInvMeasMWU.fMW a b) unitInterval := by
    intro x hx
    obtain ⟨h0, h1⟩ := hx
    have hE : 0 < Real.exp (a * (x - b)) := Real.exp_pos _
    have hD : x + (1 - x) * Real.exp (a * (x - b)) ≠ 0 := by
      rcases eq_or_lt_of_le h0 with h | h
      · subst h; simpa using (Real.exp_pos (a * (0 - b))).ne'
      · have : 0 ≤ (1 - x) * Real.exp (a * (x - b)) := mul_nonneg (by linarith) hE.le
        linarith
    unfold NatInvMeasMWU.fMW
    exact (continuousAt_id.div (continuousAt_id.add ((continuousAt_const.sub continuousAt_id).mul
      (Real.continuous_exp.continuousAt.comp (continuousAt_const.mul
        (continuousAt_id.sub continuousAt_const))))) hD).continuousWithinAt
  exact hc.mapsToRestrict (NatInvMeasMWU.fMW_mapsTo a b)

end C532Aux

open NatInvMeasMWU C532Aux

theorem solution :
    (∃ a b : ℝ, 55 / 2 ≤ a ∧ a ≤ 40 ∧ 1 / 4 ≤ b ∧ b ≤ 1 / 2 ∧
      (Fconj a b)^[2] (yr a) = yl a ∧ (Fconj a b)^[3] (yl a) = yf a b) ∧
    ∀ a b : ℝ, 55 / 2 ≤ a → a ≤ 40 → 1 / 4 ≤ b → b ≤ 1 / 2 →
      (Fconj a b)^[2] (yr a) = yl a → (Fconj a b)^[3] (yl a) = yf a b →
      (∃! μ : Measure unitInterval, IsACIP (fMWI a b) μ) ∧
      ¬ ∃ p : ℕ, ∃ z : unitInterval, IsAttractingPeriodicPt (fMWI a b) p z := by
  refine ⟨claim_5_3_2_params_exist, fun a b ha₁ ha₂ hb₁ hb₂ h₂ h₃ => ?_⟩
  obtain ⟨μ, hμp, hμ, hμr⟩ := claim_5_3_2_acim_exists a b ha₁ ha₂ hb₁ hb₂ h₂ h₃
  have herg := claim_5_3_2_lebesgue_ergodic a b ha₁ ha₂ hb₁ hb₂ h₂ h₃
  have hcont : Continuous (fMWI a b) := fMWI_continuous a b
  refine ⟨⟨μ, ⟨hμp, hμ, hμr⟩, fun ν ⟨hνp, hν, hνr⟩ => ?_⟩, ?_⟩
  · exact acip_unique hcont.measurable herg ν μ hν hμ hνr hμr
  · exact no_attracting hcont herg unitInterval_open_pos μ hμ hμr (fun x => measure_singleton x)
