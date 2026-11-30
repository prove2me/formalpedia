-- Prove2me | solution 1 for PeskirShiryaev.AmericanPut.optional_sampling_super
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T01:05:08.524749+00:00
-- url     : https://prove2.me/submissions/c459602a-01b2-4171-a34f-98e810de7783

import Definitions.hex_93.hex_ab.Def_PeskirShiryaev_AmericanPut_Premium

open MeasureTheory ProbabilityTheory PeskirShiryaev.AmericanPut Filter Topology
open scoped NNReal ENNReal

namespace OSBs

noncomputable def gp (n : ℕ) (T0 : ℝ≥0) (k : ℕ) : ℝ≥0 := min ((k : ℝ≥0) / 2 ^ n) T0

noncomputable def idx (n : ℕ) (t : ℝ≥0) : ℕ := ⌊(2 : ℝ≥0) ^ n * t⌋₊ + 1

lemma gp_mono (n : ℕ) (T0 : ℝ≥0) : Monotone (gp n T0) := by
  intro a b h
  unfold gp
  gcongr

lemma gp_le (n : ℕ) (T0 : ℝ≥0) (k : ℕ) : gp n T0 k ≤ T0 := min_le_right _ _

lemma idx_le_iff (n : ℕ) (t : ℝ≥0) (k : ℕ) : idx n t ≤ k ↔ t < (k : ℝ≥0) / 2 ^ n := by
  unfold idx
  rw [Nat.add_one_le_iff, Nat.floor_lt (by positivity), lt_div_iff₀ (by positivity), mul_comm]

lemma idx_mono (n : ℕ) {s t : ℝ≥0} (h : s ≤ t) : idx n s ≤ idx n t := by
  unfold idx
  gcongr

lemma le_gp_idx (n : ℕ) (T0 t : ℝ≥0) (ht : t ≤ T0) : t ≤ gp n T0 (idx n t) := by
  unfold gp
  refine le_min ?_ ht
  exact ((idx_le_iff n t (idx n t)).1 le_rfl).le

lemma gp_idx_le (n : ℕ) (T0 t : ℝ≥0) : gp n T0 (idx n t) ≤ t + (1 / 2) ^ n := by
  unfold gp
  refine (min_le_left _ _).trans ?_
  rw [← NNReal.coe_le_coe]
  unfold idx
  push_cast
  have h1 : ((⌊(2 : ℝ≥0) ^ n * t⌋₊ : ℝ≥0) : ℝ) ≤ (2 : ℝ) ^ n * t := by
    have := Nat.floor_le (a := (2 : ℝ≥0) ^ n * t) (by positivity)
    exact_mod_cast this
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  rw [div_le_iff₀ h2]
  have : ((1 : ℝ) / 2) ^ n * 2 ^ n = 1 := by
    rw [← mul_pow]; norm_num
  have h3 : ((⌊(2 : ℝ≥0) ^ n * t⌋₊ : ℝ≥0) : ℝ) = ((⌊(2 : ℝ≥0) ^ n * t⌋₊ : ℕ) : ℝ) := by simp
  rw [h3] at h1
  nlinarith

lemma tendsto_gp_idx (T0 t : ℝ≥0) (ht : t ≤ T0) :
    Tendsto (fun n => gp n T0 (idx n t)) atTop (𝓝 t) := by
  have h1 : Tendsto (fun n : ℕ => t + (1 / 2 : ℝ≥0) ^ n) atTop (𝓝 (t + 0)) :=
    tendsto_const_nhds.add (NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num))
  rw [add_zero] at h1
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1
    (fun n => le_gp_idx n T0 t ht) (fun n => gp_idx_le n T0 t)

section
variable {Ω : Type*} [MeasurableSpace Ω]

lemma meas_idx_le (M : Model Ω) (T0 : ℝ≥0) (τ : Ω → ℝ≥0) (hτ : ∀ ω, τ ω ≤ T0)
    (hopt : ∀ s : ℝ≥0, MeasurableSet[M.filtration s] {ω | τ ω < s}) (n k : ℕ) :
    MeasurableSet[M.filtration (gp n T0 k)] {ω | idx n (τ ω) ≤ k} := by
  simp_rw [idx_le_iff]
  by_cases h : (k : ℝ≥0) / 2 ^ n ≤ T0
  · have : gp n T0 k = (k : ℝ≥0) / 2 ^ n := min_eq_left h
    rw [this]; exact hopt _
  · push Not at h
    have : {ω | τ ω < (k : ℝ≥0) / 2 ^ n} = Set.univ :=
      Set.eq_univ_of_forall fun ω => (hτ ω).trans_lt h
    rw [this]; exact @MeasurableSet.univ _ (M.filtration _)

lemma meas_idx_eq (M : Model Ω) (T0 : ℝ≥0) (τ : Ω → ℝ≥0) (hτ : ∀ ω, τ ω ≤ T0)
    (hopt : ∀ s : ℝ≥0, MeasurableSet[M.filtration s] {ω | τ ω < s}) (n k : ℕ) :
    MeasurableSet[M.filtration (gp n T0 k)] {ω | idx n (τ ω) = k} := by
  cases k with
  | zero =>
    have : {ω | idx n (τ ω) = 0} = {ω | idx n (τ ω) ≤ 0} := by ext; simp
    rw [this]; exact meas_idx_le M T0 τ hτ hopt n 0
  | succ j =>
    have : {ω | idx n (τ ω) = j + 1} =
        {ω | idx n (τ ω) ≤ j + 1} \ {ω | idx n (τ ω) ≤ j} := by ext; simp; omega
    rw [this]
    exact (meas_idx_le M T0 τ hτ hopt n (j + 1)).diff
      (M.filtration.mono (gp_mono n T0 (Nat.le_succ j)) _ (meas_idx_le M T0 τ hτ hopt n j))


lemma meas_comp (M : Model Ω) (Y : ℝ≥0 → Ω → ℝ) (T0 : ℝ≥0)
    (hadapt : ∀ s, s ≤ T0 → Measurable[M.filtration s] (Y s)) (n : ℕ) (i : Ω → ℕ)
    (hi : ∀ k, MeasurableSet {ω | i ω = k}) :
    Measurable (fun ω => Y (gp n T0 (i ω)) ω) := by
  have h1 : Measurable (fun p : Ω × ℕ => Y (gp n T0 p.2) p.1) :=
    measurable_from_prod_countable_left fun k => by
      have hk : Measurable (Y (gp n T0 k)) :=
        (hadapt (gp n T0 k) (gp_le n T0 k)).mono (M.filtration.le (gp n T0 k)) le_rfl
      exact hk
  have h2 : Measurable i := measurable_to_countable' fun k => by
    have : i ⁻¹' {k} = {ω | i ω = k} := rfl
    rw [this]; exact hi k
  have h2' : Measurable (fun ω => (ω, i ω)) := measurable_id.prodMk h2
  have h3 := h1.comp h2'
  have e : ((fun p : Ω × ℕ => Y (gp n T0 p.2) p.1) ∘ (fun ω => (ω, i ω))) =
      (fun ω => Y (gp n T0 (i ω)) ω) := by
    funext ω; simp only [Function.comp_apply]
  rw [e] at h3
  exact h3

lemma path_tendsto (Y : ℝ≥0 → Ω → ℝ) (T0 : ℝ≥0)
    (hcont : ∀ ω, ContinuousOn (fun s => Y s ω) (Set.Iic T0)) (t : ℝ≥0) (ht : t ≤ T0) (ω : Ω) :
    Tendsto (fun n => Y (gp n T0 (idx n t)) ω) atTop (𝓝 (Y t ω)) := by
  have h := (hcont ω t ht).tendsto
  refine h.comp ?_
  exact tendsto_nhdsWithin_iff.2 ⟨tendsto_gp_idx T0 t ht, Eventually.of_forall fun n => gp_le n T0 _⟩

lemma sum_lt_ite (d : ℕ → ℝ) (b N : ℕ) (hb : b ≤ N) :
    ∑ k ∈ Finset.range N, (if k < b then d k else 0) = ∑ k ∈ Finset.range b, d k := by
  rw [← Finset.sum_filter]
  congr 1
  ext k; simp; omega

lemma tele (f : ℕ → ℝ) (a b N : ℕ) (hab : a ≤ b) (hbN : b ≤ N) :
    f b - f a = ∑ k ∈ Finset.range N, (if a ≤ k ∧ k < b then f (k+1) - f k else 0) := by
  have e : ∀ k, (if a ≤ k ∧ k < b then f (k+1) - f k else 0) =
      (if k < b then f (k+1) - f k else 0) - (if k < a then f (k+1) - f k else 0) := by
    intro k; split_ifs <;> first | (exfalso; omega) | ring
  simp_rw [e, Finset.sum_sub_distrib, sum_lt_ite _ b N hbN, sum_lt_ite _ a N (hab.trans hbN),
    Finset.sum_range_sub]
  ring

lemma discrete_super (M : Model Ω) (Y : ℝ≥0 → Ω → ℝ) (T0 : ℝ≥0) (C : ℝ)
    (hadapt : ∀ s, s ≤ T0 → Measurable[M.filtration s] (Y s))
    (hbdd : ∀ s ω, |Y s ω| ≤ C)
    (hsuper : ∀ s s', s ≤ s' → s' ≤ T0 → ∀ A, MeasurableSet[M.filtration s] A →
      ∫ ω in A, Y s' ω ∂M.P ≤ ∫ ω in A, Y s ω ∂M.P)
    (σ τ : Ω → ℝ≥0) (hστ : ∀ ω, σ ω ≤ τ ω) (hτ : ∀ ω, τ ω ≤ T0)
    (hσo : ∀ s : ℝ≥0, MeasurableSet[M.filtration s] {ω | σ ω < s})
    (hτo : ∀ s : ℝ≥0, MeasurableSet[M.filtration s] {ω | τ ω < s}) (n : ℕ) :
    ∫ ω, Y (gp n T0 (idx n (τ ω))) ω ∂M.P ≤ ∫ ω, Y (gp n T0 (idx n (σ ω))) ω ∂M.P := by
  haveI := M.probability
  have hσ : ∀ ω, σ ω ≤ T0 := fun ω => (hστ ω).trans (hτ ω)
  have hA : ∀ k, MeasurableSet[M.filtration (gp n T0 k)]
      {ω | idx n (σ ω) ≤ k ∧ k < idx n (τ ω)} := by
    intro k
    have : {ω | idx n (σ ω) ≤ k ∧ k < idx n (τ ω)} =
        {ω | idx n (σ ω) ≤ k} ∩ {ω | idx n (τ ω) ≤ k}ᶜ := by
      ext ω; simp
    rw [this]
    exact (meas_idx_le M T0 σ hσ hσo n k).inter (meas_idx_le M T0 τ hτ hτo n k).compl
  have hYm : ∀ k, Measurable (Y (gp n T0 k)) := fun k =>
    (hadapt _ (gp_le n T0 k)).mono (M.filtration.le _) le_rfl
  have hYi : ∀ k, Integrable (Y (gp n T0 k)) M.P := fun k =>
    Integrable.of_bound (hYm k).aestronglyMeasurable C
      (ae_of_all _ fun ω => by simpa [Real.norm_eq_abs] using hbdd _ ω)
  have hcomp : ∀ ρ : Ω → ℝ≥0, (∀ ω, ρ ω ≤ T0) →
      (∀ s : ℝ≥0, MeasurableSet[M.filtration s] {ω | ρ ω < s}) →
      Integrable (fun ω => Y (gp n T0 (idx n (ρ ω))) ω) M.P := by
    intro ρ hρ hρo
    exact Integrable.of_bound
      (meas_comp M Y T0 hadapt n (fun ω => idx n (ρ ω))
        (fun k => M.filtration.le _ _ (meas_idx_eq M T0 ρ hρ hρo n k))).aestronglyMeasurable C
      (ae_of_all _ fun ω => by simpa [Real.norm_eq_abs] using hbdd _ ω)
  have hpt : ∀ ω, Y (gp n T0 (idx n (τ ω))) ω - Y (gp n T0 (idx n (σ ω))) ω =
      ∑ k ∈ Finset.range (idx n T0), {ω | idx n (σ ω) ≤ k ∧ k < idx n (τ ω)}.indicator
        (fun ω => Y (gp n T0 (k+1)) ω - Y (gp n T0 k) ω) ω := by
    intro ω
    rw [tele (fun j => Y (gp n T0 j) ω) (idx n (σ ω)) (idx n (τ ω)) (idx n T0)
      (idx_mono n (hστ ω)) (idx_mono n (hτ ω))]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Set.indicator_apply, Set.mem_ofPred_eq]
  have hk : ∀ k, ∫ ω, {ω | idx n (σ ω) ≤ k ∧ k < idx n (τ ω)}.indicator
        (fun ω => Y (gp n T0 (k+1)) ω - Y (gp n T0 k) ω) ω ∂M.P ≤ 0 := by
    intro k
    rw [integral_indicator (M.filtration.le _ _ (hA k)),
      integral_sub (hYi _).integrableOn (hYi _).integrableOn]
    exact sub_nonpos.2 (hsuper _ _ (gp_mono n T0 (Nat.le_succ k)) (gp_le n T0 _) _ (hA k))
  have hsum : ∫ ω, Y (gp n T0 (idx n (τ ω))) ω ∂M.P - ∫ ω, Y (gp n T0 (idx n (σ ω))) ω ∂M.P =
      ∑ k ∈ Finset.range (idx n T0), ∫ ω, {ω | idx n (σ ω) ≤ k ∧ k < idx n (τ ω)}.indicator
        (fun ω => Y (gp n T0 (k+1)) ω - Y (gp n T0 k) ω) ω ∂M.P := by
    rw [← integral_sub (hcomp τ hτ hτo) (hcomp σ hσ hσo)]
    simp_rw [hpt]
    exact integral_finsetSum _ fun k _ =>
      ((hYi (k+1)).sub (hYi k)).indicator (M.filtration.le _ _ (hA k))
  linarith [Finset.sum_nonpos fun k (_ : k ∈ Finset.range (idx n T0)) => hk k]

end
end OSBs

open OSBs in
theorem solution {Ω : Type*} [MeasurableSpace Ω] (M : Model Ω)
    (Y : ℝ≥0 → Ω → ℝ) (T0 : ℝ≥0) (C : ℝ)
    (hcont : ∀ ω, ContinuousOn (fun s => Y s ω) (Set.Iic T0))
    (hadapt : ∀ s, s ≤ T0 → Measurable[M.filtration s] (Y s))
    (hbdd : ∀ s ω, |Y s ω| ≤ C)
    (hsuper : ∀ s s', s ≤ s' → s' ≤ T0 → ∀ A, MeasurableSet[M.filtration s] A →
      ∫ ω in A, Y s' ω ∂M.P ≤ ∫ ω in A, Y s ω ∂M.P)
    (σ τ : Ω → ℝ≥0) (hστ : ∀ ω, σ ω ≤ τ ω) (hτ : ∀ ω, τ ω ≤ T0)
    (hσo : ∀ s : ℝ≥0, MeasurableSet[M.filtration s] {ω | σ ω < s})
    (hτo : ∀ s : ℝ≥0, MeasurableSet[M.filtration s] {ω | τ ω < s}) :
    ∫ ω, Y (τ ω) ω ∂M.P ≤ ∫ ω, Y (σ ω) ω ∂M.P := by
  haveI := M.probability
  have hσ : ∀ ω, σ ω ≤ T0 := fun ω => (hστ ω).trans (hτ ω)
  have lim : ∀ ρ : Ω → ℝ≥0, (∀ ω, ρ ω ≤ T0) →
      (∀ s : ℝ≥0, MeasurableSet[M.filtration s] {ω | ρ ω < s}) →
      Tendsto (fun n => ∫ ω, Y (gp n T0 (idx n (ρ ω))) ω ∂M.P) atTop
        (𝓝 (∫ ω, Y (ρ ω) ω ∂M.P)) := by
    intro ρ hρ hρo
    refine tendsto_integral_of_dominated_convergence (fun _ => C)
      (fun n => (meas_comp M Y T0 hadapt n (fun ω => idx n (ρ ω))
        (fun k => M.filtration.le _ _ (meas_idx_eq M T0 ρ hρ hρo n k))).aestronglyMeasurable)
      (integrable_const C)
      (fun n => ae_of_all _ fun ω => by simpa [Real.norm_eq_abs] using hbdd _ ω)
      (ae_of_all _ fun ω => path_tendsto Y T0 hcont (ρ ω) (hρ ω) ω)
  exact le_of_tendsto_of_tendsto' (lim τ hτ hτo) (lim σ hσ hσo)
    (discrete_super M Y T0 C hadapt hbdd hsuper σ τ hστ hτ hσo hτo)
