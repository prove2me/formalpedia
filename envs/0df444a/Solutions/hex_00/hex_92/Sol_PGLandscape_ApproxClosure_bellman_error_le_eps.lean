-- Prove2me | solution 1 for PGLandscape.ApproxClosure.bellman_error_le_eps
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-17T19:24:10.204503+00:00
-- url     : https://prove2.me/submissions/e7a92e0d-f656-46a5-95d5-1b2dcba58ceb

import Mathlib
import Definitions.hex_91.hex_9b.Def_PGLandscape_Closure_MDP
import Definitions.hex_f8.hex_db.Def_PGLandscape_Closure_Conditions
import Definitions.hex_71.hex_8c.Def_PGLandscape_ApproxClosure_Condition5
set_option autoImplicit false
namespace PGLandscape.ApproxClosure

open MeasureTheory ProbabilityTheory PGLandscape.Closure

section p1
variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]

theorem step_apply (M : MDP S A) (π : MPolicy S A) (s : S) :
    stepKernel M π s = M.P (s, π.1 s) := by
  unfold stepKernel; rw [Kernel.comap_apply]

instance step_markov (M : MDP S A) (π : MPolicy S A) : IsMarkovKernel (stepKernel M π) := by
  unfold stepKernel; infer_instance

theorem iter_markov (M : MDP S A) (π : MPolicy S A) (t : ℕ) : IsMarkovKernel (iterKernel M π t) := by
  induction t with
  | zero => exact (inferInstance : IsMarkovKernel (Kernel.id : Kernel S S))
  | succ t ih =>
    have := ih
    exact (inferInstance : IsMarkovKernel (stepKernel M π ∘ₖ iterKernel M π t))

theorem iter_zero_apply (M : MDP S A) (π : MPolicy S A) (s : S) :
    iterKernel M π 0 s = Measure.dirac s := by
  simp [iterKernel, Kernel.id_apply]

theorem iter_comm (M : MDP S A) (π : MPolicy S A) (t : ℕ) :
    iterKernel M π t ∘ₖ stepKernel M π = stepKernel M π ∘ₖ iterKernel M π t := by
  induction t with
  | zero => simp [iterKernel]
  | succ t ih =>
    have e : iterKernel M π (t + 1) = stepKernel M π ∘ₖ iterKernel M π t := rfl
    rw [e, Kernel.comp_assoc, ih]

theorem iter_succ_first (M : MDP S A) (π : MPolicy S A) (t : ℕ) :
    iterKernel M π (t + 1) = iterKernel M π t ∘ₖ stepKernel M π := by
  rw [iter_comm]; rfl

theorem bdd_integrable {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    {f : α → ℝ} (hf : Measurable f) (B : ℝ) (hB : ∀ x, |f x| ≤ B) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable B (Filter.Eventually.of_forall (fun x => by simpa using hB x))

theorem int_abs_le {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {f : α → ℝ} (B : ℝ) (hB : ∀ x, |f x| ≤ B) : |∫ x, f x ∂μ| ≤ B := by
  have := norm_integral_le_of_norm_le_const (μ := μ) (f := f) (C := B)
    (Filter.Eventually.of_forall (fun x => by simpa using hB x))
  simpa using this

theorem kint_meas (κ : Kernel S S) [IsFiniteKernel κ] {f : S → ℝ} (hf : Measurable f) :
    Measurable (fun s => ∫ x, f x ∂κ s) :=
  (hf.stronglyMeasurable.integral_kernel (κ := κ)).measurable

theorem tsum_int_swap {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (F : ℕ → α → ℝ) (hm : ∀ t, Measurable (F t)) (c : ℕ → ℝ) (hc : Summable c)
    (hb : ∀ t x, |F t x| ≤ c t) :
    ∫ x, ∑' t, F t x ∂μ = ∑' t, ∫ x, F t x ∂μ := by
  symm
  refine integral_tsum_of_summable_integral_norm (fun t => bdd_integrable μ (hm t) (c t) (hb t)) ?_
  refine Summable.of_nonneg_of_le (fun t => integral_nonneg (fun x => norm_nonneg _)) (fun t => ?_) hc
  have := int_abs_le μ (f := fun x => ‖F t x‖) (c t) (fun x => by simpa using hb t x)
  exact (le_abs_self _).trans this

theorem g_meas (M : MDP S A) (π : MPolicy S A) : Measurable (fun s => M.g (s, π.1 s)) :=
  M.g_measurable.comp (measurable_id.prodMk π.2)

theorem geom_summable (M : MDP S A) (C : ℝ) : Summable (fun t : ℕ => C * M.γ ^ t) :=
  (summable_geometric_of_lt_one M.γ_pos.le M.γ_lt_one).mul_left _

theorem phi_bound (M : MDP S A) (π : MPolicy S A) (C : ℝ) (hC : ∀ p, |M.g p| ≤ C) (t : ℕ) (s : S) :
    |∫ s', M.g (s', π.1 s') ∂(iterKernel M π t s)| ≤ C := by
  have := iter_markov M π t
  exact int_abs_le _ C (fun x => hC _)

theorem F_bound (M : MDP S A) (π : MPolicy S A) (C : ℝ) (hC : ∀ p, |M.g p| ≤ C) (t : ℕ) (s : S) :
    |M.γ ^ t * ∫ s', M.g (s', π.1 s') ∂(iterKernel M π t s)| ≤ C * M.γ ^ t := by
  rw [abs_mul, abs_of_nonneg (pow_nonneg M.γ_pos.le t), mul_comm]
  exact mul_le_mul_of_nonneg_right (phi_bound M π C hC t s) (pow_nonneg M.γ_pos.le t)

theorem F_meas (M : MDP S A) (π : MPolicy S A) (t : ℕ) :
    Measurable (fun s => M.γ ^ t * ∫ s', M.g (s', π.1 s') ∂(iterKernel M π t s)) := by
  have := iter_markov M π t
  exact (kint_meas (iterKernel M π t) (g_meas M π)).const_mul _

theorem ctg_eq_tsum (M : MDP S A) (π : MPolicy S A) (s : S) :
    costToGo M π s = ∑' t : ℕ, M.γ ^ t * ∫ s', M.g (s', π.1 s') ∂(iterKernel M π t s) := rfl

theorem ctg_hasSum (M : MDP S A) (π : MPolicy S A) (s : S) :
    HasSum (fun t : ℕ => M.γ ^ t * ∫ s', M.g (s', π.1 s') ∂(iterKernel M π t s)) (costToGo M π s) := by
  obtain ⟨C, hC⟩ := M.g_bounded
  exact (Summable.of_norm_bounded (g := fun t : ℕ => C * M.γ ^ t) (geom_summable M C)
    (fun t => by rw [Real.norm_eq_abs]; exact F_bound M π C hC t s)).hasSum

theorem ctg_meas (M : MDP S A) (π : MPolicy S A) : Measurable (costToGo M π) := by
  have : Measurable (fun s => ∑' t : ℕ, M.γ ^ t * ∫ s', M.g (s', π.1 s') ∂(iterKernel M π t s)) := by
    refine measurable_of_tendsto_metrizable (f := fun n s => ∑ t ∈ Finset.range n,
      M.γ ^ t * ∫ s', M.g (s', π.1 s') ∂(iterKernel M π t s)) (fun n => ?_) ?_
    · exact Finset.measurable_sum _ (fun t _ => F_meas M π t)
    · rw [tendsto_pi_nhds]; intro s; exact (ctg_hasSum M π s).tendsto_sum_nat
  exact this

theorem ctg_bdd (M : MDP S A) (π : MPolicy S A) : ∃ B : ℝ, ∀ s, |costToGo M π s| ≤ B := by
  obtain ⟨C, hC⟩ := M.g_bounded
  refine ⟨∑' t : ℕ, C * M.γ ^ t, fun s => ?_⟩
  have := tsum_of_norm_bounded (f := fun t : ℕ => M.γ ^ t * ∫ s', M.g (s', π.1 s') ∂(iterKernel M π t s))
    (geom_summable M C).hasSum
    (fun t => by rw [Real.norm_eq_abs]; exact F_bound M π C hC t s)
  rw [← ctg_eq_tsum, Real.norm_eq_abs] at this
  exact this

theorem bellman_eq (M : MDP S A) (π : MPolicy S A) (s : S) :
    costToGo M π s = bellmanPi M π.1 (costToGo M π) s := by
  obtain ⟨C, hC⟩ := M.g_bounded
  have hγ := M.γ_pos
  set φ : ℕ → S → ℝ := fun t s => ∫ s', M.g (s', π.1 s') ∂(iterKernel M π t s) with hφ
  have hsum : Summable (fun t : ℕ => M.γ ^ t * φ t s) := (ctg_hasSum M π s).summable
  have h1 : costToGo M π s = M.γ ^ 0 * φ 0 s + ∑' t : ℕ, M.γ ^ (t + 1) * φ (t + 1) s :=
    hsum.tsum_eq_zero_add
  have h0 : φ 0 s = M.g (s, π.1 s) := by
    simp only [hφ, iter_zero_apply]
    exact integral_dirac' _ _ (g_meas M π).stronglyMeasurable
  have h2 : ∀ t, φ (t + 1) s = ∫ s', φ t s' ∂(stepKernel M π s) := by
    intro t
    have := iter_markov M π t
    simp only [hφ]
    rw [iter_succ_first]
    exact Kernel.integral_comp (bdd_integrable _ (g_meas M π) C (fun x => hC _))
  have hφm : ∀ t, Measurable (φ t) := fun t => by
    have := iter_markov M π t
    exact kint_meas (iterKernel M π t) (g_meas M π)
  have h3 : ∑' t : ℕ, M.γ ^ (t + 1) * φ (t + 1) s
      = M.γ * ∫ s', costToGo M π s' ∂(stepKernel M π s) := by
    have e : ∀ s', costToGo M π s' = ∑' t : ℕ, M.γ ^ t * φ t s' := fun s' => rfl
    simp_rw [e]
    rw [tsum_int_swap (stepKernel M π s) (fun t s' => M.γ ^ t * φ t s')
      (fun t => (hφm t).const_mul _) (fun t => C * M.γ ^ t) (geom_summable M C)
      (fun t x => F_bound M π C hC t x)]
    rw [← tsum_mul_left]
    refine tsum_congr (fun t => ?_)
    rw [h2, integral_const_mul]; ring
  rw [h1, h3, h0]
  unfold bellmanPi
  rw [step_apply]; simp

theorem bind_integral (ρ : Measure S) [IsProbabilityMeasure ρ] (κ : Kernel S S) [IsMarkovKernel κ]
    {f : S → ℝ} (hf : Measurable f) (B : ℝ) (hB : ∀ x, |f x| ≤ B) :
    ∫ x, f x ∂(ρ.bind κ) = ∫ s, ∫ x, f x ∂κ s ∂ρ := by
  have h1 : ρ.bind κ = (ρ ⊗ₘ κ).snd := (Measure.snd_compProd ρ κ).symm
  rw [h1, Measure.snd, integral_map measurable_snd.aemeasurable (hf.aestronglyMeasurable)]
  exact Measure.integral_compProd (f := fun p : S × S => f p.2)
    (bdd_integrable _ (hf.comp measurable_snd) B (fun x => hB _))

theorem occ_prob (M : MDP S A) (π : MPolicy S A) : IsProbabilityMeasure (occupancy M π) := by
  constructor
  have hb : ∀ t : ℕ, (M.ρ.bind (iterKernel M π t)) Set.univ = 1 := by
    intro t
    have := iter_markov M π t
    have : IsProbabilityMeasure (M.ρ.bind (iterKernel M π t)) :=
      inferInstanceAs (IsProbabilityMeasure (iterKernel M π t ∘ₘ M.ρ))
    exact measure_univ
  unfold occupancy
  rw [Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply, hb, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun t => mul_nonneg (by linarith [M.γ_lt_one]) (pow_nonneg M.γ_pos.le t))
    ((summable_geometric_of_lt_one M.γ_pos.le M.γ_lt_one).mul_left _)]
  rw [tsum_mul_left, tsum_geometric_of_lt_one M.γ_pos.le M.γ_lt_one]
  have : (1 - M.γ) * (1 - M.γ)⁻¹ = 1 := mul_inv_cancel₀ (by linarith [M.γ_lt_one])
  rw [this]; simp

theorem Ff_bound (M : MDP S A) (π : MPolicy S A) {f : S → ℝ} (B : ℝ) (hB : ∀ x, |f x| ≤ B) (t : ℕ) (s : S) :
    |M.γ ^ t * ∫ x, f x ∂(iterKernel M π t s)| ≤ B * M.γ ^ t := by
  have := iter_markov M π t
  rw [abs_mul, abs_of_nonneg (pow_nonneg M.γ_pos.le t), mul_comm]
  exact mul_le_mul_of_nonneg_right (int_abs_le _ B hB) (pow_nonneg M.γ_pos.le t)

theorem Ff_meas (M : MDP S A) (π : MPolicy S A) {f : S → ℝ} (hf : Measurable f) (t : ℕ) :
    Measurable (fun s => M.γ ^ t * ∫ x, f x ∂(iterKernel M π t s)) := by
  have := iter_markov M π t
  exact (kint_meas (iterKernel M π t) hf).const_mul _

theorem occ_integral (M : MDP S A) (π : MPolicy S A) {f : S → ℝ} (hf : Measurable f) (B : ℝ)
    (hB : ∀ x, |f x| ≤ B) :
    ∫ x, f x ∂(occupancy M π) =
      (1 - M.γ) * ∫ s, ∑' t : ℕ, M.γ ^ t * ∫ x, f x ∂(iterKernel M π t s) ∂M.ρ := by
  have := occ_prob M π
  have hint : Integrable f (occupancy M π) := bdd_integrable _ hf B hB
  have hg : (0 : ℝ) ≤ 1 - M.γ := by linarith [M.γ_lt_one]
  unfold occupancy at hint ⊢
  rw [integral_sum_measure hint]
  have e : ∀ t : ℕ, ∫ x, f x ∂(ENNReal.ofReal ((1 - M.γ) * M.γ ^ t) • M.ρ.bind (iterKernel M π t))
      = (1 - M.γ) * ∫ s, M.γ ^ t * ∫ x, f x ∂(iterKernel M π t s) ∂M.ρ := by
    intro t
    have := iter_markov M π t
    rw [integral_smul_measure, ENNReal.toReal_ofReal (mul_nonneg hg (pow_nonneg M.γ_pos.le t)),
      bind_integral M.ρ (iterKernel M π t) hf B hB, smul_eq_mul, integral_const_mul]
    ring
  simp_rw [e]
  rw [tsum_mul_left]
  congr 1
  exact (tsum_int_swap M.ρ (fun t s => M.γ ^ t * ∫ x, f x ∂(iterKernel M π t s))
    (fun t => Ff_meas M π hf t) (fun t => B * M.γ ^ t) (geom_summable M B)
    (fun t s => Ff_bound M π B hB t s)).symm

theorem pJ_meas (M : MDP S A) (π : MPolicy S A) {J : S → ℝ} (hJ : Measurable J) :
    Measurable (fun s => ∫ s', J s' ∂(M.P (s, π.1 s))) := by
  have := kint_meas (stepKernel M π) hJ
  simpa [step_apply] using this

theorem pJ_bound (M : MDP S A) (π : MPolicy S A) {J : S → ℝ} (B : ℝ) (hB : ∀ x, |J x| ≤ B) (s : S) :
    |∫ s', J s' ∂(M.P (s, π.1 s))| ≤ B := by
  have := step_markov M π
  have h := int_abs_le (stepKernel M π s) B hB
  simpa [step_apply] using h

theorem bpi_meas (M : MDP S A) (π : MPolicy S A) {J : S → ℝ} (hJ : Measurable J) :
    Measurable (bellmanPi M π.1 J) :=
  (g_meas M π).add ((pJ_meas M π hJ).const_mul _)

theorem bpi_bound (M : MDP S A) (π : MPolicy S A) {J : S → ℝ} (B C : ℝ) (hB : ∀ x, |J x| ≤ B)
    (hC : ∀ p, |M.g p| ≤ C) (s : S) : |bellmanPi M π.1 J s| ≤ C + M.γ * B := by
  unfold bellmanPi
  calc _ ≤ |M.g (s, π.1 s)| + |M.γ * ∫ s', J s' ∂(M.P (s, π.1 s))| := abs_add_le _ _
    _ ≤ C + M.γ * B := by
      rw [abs_mul, abs_of_pos M.γ_pos]
      exact add_le_add (hC _) (mul_le_mul_of_nonneg_left (pJ_bound M π B hB s) M.γ_pos.le)

theorem tele (M : MDP S A) (a : ℕ → ℝ) (B : ℝ) (hb : ∀ t, |a t| ≤ B * M.γ ^ t) :
    HasSum (fun t => a (t + 1) - a t) (-a 0) := by
  have hs : Summable a := Summable.of_norm_bounded (g := fun t : ℕ => B * M.γ ^ t)
    (geom_summable M B) (fun t => by rw [Real.norm_eq_abs]; exact hb t)
  have h1 := (hasSum_nat_add_iff' 1).mpr hs.hasSum
  have := h1.sub hs.hasSum
  simpa using this

theorem pd_pointwise (M : MDP S A) (π : MPolicy S A) {J : S → ℝ} (hJ : Measurable J) (B : ℝ)
    (hB : ∀ x, |J x| ≤ B) (s : S) :
    ∑' t : ℕ, M.γ ^ t * ∫ x, (bellmanPi M π.1 J x - J x) ∂(iterKernel M π t s)
      = costToGo M π s - J s := by
  obtain ⟨C, hC⟩ := M.g_bounded
  set a : ℕ → ℝ := fun t => M.γ ^ t * ∫ x, J x ∂(iterKernel M π t s) with ha
  have hab : ∀ t, |a t| ≤ B * M.γ ^ t := fun t => Ff_bound M π B hB t s
  have hterm : ∀ t : ℕ, M.γ ^ t * ∫ x, (bellmanPi M π.1 J x - J x) ∂(iterKernel M π t s)
      = M.γ ^ t * ∫ s', M.g (s', π.1 s') ∂(iterKernel M π t s) + (a (t + 1) - a t) := by
    intro t
    have := iter_markov M π t
    have hI1 : Integrable (fun s' => M.g (s', π.1 s')) (iterKernel M π t s) :=
      bdd_integrable _ (g_meas M π) C (fun x => hC _)
    have hI2 : Integrable (fun s' => ∫ s'', J s'' ∂(M.P (s', π.1 s'))) (iterKernel M π t s) :=
      bdd_integrable _ (pJ_meas M π hJ) B (pJ_bound M π B hB)
    have hI3 : Integrable J (iterKernel M π t s) := bdd_integrable _ hJ B hB
    have hnext : ∫ x, J x ∂(iterKernel M π (t + 1) s)
        = ∫ s', ∫ s'', J s'' ∂(M.P (s', π.1 s')) ∂(iterKernel M π t s) := by
      have e : iterKernel M π (t + 1) = stepKernel M π ∘ₖ iterKernel M π t := rfl
      rw [e]
      have := step_markov M π
      rw [Kernel.integral_comp (bdd_integrable _ hJ B hB)]
      simp only [step_apply]
    have hD : ∫ x, (bellmanPi M π.1 J x - J x) ∂(iterKernel M π t s)
        = ∫ s', M.g (s', π.1 s') ∂(iterKernel M π t s)
          + M.γ * ∫ x, J x ∂(iterKernel M π (t + 1) s) - ∫ x, J x ∂(iterKernel M π t s) := by
      unfold bellmanPi
      rw [hnext]
      have hI4 : Integrable (fun x => M.g (x, π.1 x) + M.γ * ∫ s', J s' ∂(M.P (x, π.1 x)))
          (iterKernel M π t s) := hI1.add (hI2.const_mul _)
      rw [integral_sub hI4 hI3, integral_add hI1 (hI2.const_mul _), integral_const_mul]
    simp only [ha]
    rw [hD, pow_succ]; ring
  simp_rw [hterm]
  rw [((ctg_hasSum M π s).add (tele M a B hab)).tsum_eq]
  simp [ha, iter_zero_apply]
  rw [integral_dirac' _ _ hJ.stronglyMeasurable]
  ring

theorem perf_diff (M : MDP S A) (π : MPolicy S A) {J : S → ℝ} (hJ : Measurable J) (B : ℝ)
    (hB : ∀ x, |J x| ≤ B) :
    ∫ s, (bellmanPi M π.1 J s - J s) ∂(occupancy M π) = loss M π - (1 - M.γ) * ∫ s, J s ∂M.ρ := by
  obtain ⟨C, hC⟩ := M.g_bounded
  obtain ⟨B', hB'⟩ := ctg_bdd M π
  have hDm : Measurable (fun s => bellmanPi M π.1 J s - J s) := (bpi_meas M π hJ).sub hJ
  have hDb : ∀ s, |bellmanPi M π.1 J s - J s| ≤ (C + M.γ * B) + B := fun s =>
    (abs_sub _ _).trans (add_le_add (bpi_bound M π B C hB hC s) (hB s))
  rw [occ_integral M π hDm _ hDb]
  simp_rw [pd_pointwise M π hJ B hB]
  rw [integral_sub (bdd_integrable _ (ctg_meas M π) B' hB') (bdd_integrable _ hJ B hB)]
  unfold loss; ring


section p2
theorem chain_stationary {d : ℕ} (Hf : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) (θ : EuclideanSpace ℝ (Fin d))
    (hUo : IsOpen U) (hU : (θ, θ) ∈ U) (hC : ContDiffOn ℝ 1 Hf U)
    (ℓ : EuclideanSpace ℝ (Fin d) → ℝ) (c : ℝ) (hℓ : ∀ x, ℓ x = c + Hf (x, x) - Hf (θ, x))
    (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (hst : IsStationary ℓ Θ θ) : IsStationary (fun y => Hf (y, θ)) Θ θ := by
  have hd : DifferentiableAt ℝ Hf (θ, θ) :=
    (hC.differentiableOn (by simp)).differentiableAt (hUo.mem_nhds hU)
  set L := fderiv ℝ Hf (θ, θ) with hLdef
  have hL : HasFDerivAt Hf L (θ, θ) := hd.hasFDerivAt
  have h1 : HasFDerivAt (fun x => Hf (x, x))
      (L.comp ((ContinuousLinearMap.id ℝ _).prod (ContinuousLinearMap.id ℝ _))) θ :=
    HasFDerivAt.comp θ (g := Hf) hL ((hasFDerivAt_id θ).prodMk (hasFDerivAt_id θ))
  have h2 : HasFDerivAt (fun x => Hf (θ, x))
      (L.comp ((0 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)).prod
        (ContinuousLinearMap.id ℝ _))) θ :=
    HasFDerivAt.comp θ (g := Hf) hL ((hasFDerivAt_const θ θ).prodMk (hasFDerivAt_id θ))
  have h3 : HasFDerivAt (fun y => Hf (y, θ))
      (L.comp ((ContinuousLinearMap.id ℝ _).prod
        (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)))) θ :=
    HasFDerivAt.comp θ (g := Hf) hL ((hasFDerivAt_id θ).prodMk (hasFDerivAt_const θ θ))
  have h4 : HasFDerivAt ℓ
      (L.comp ((ContinuousLinearMap.id ℝ _).prod
        (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)))) θ := by
    have h5 := (h1.sub h2).const_add c
    have e : ℓ = fun x => c + (Hf (x, x) - Hf (θ, x)) := by
      funext x; rw [hℓ x]; ring
    have hEq : L.comp ((ContinuousLinearMap.id ℝ _).prod (ContinuousLinearMap.id ℝ _))
        - L.comp ((0 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)).prod
          (ContinuousLinearMap.id ℝ _))
        = L.comp ((ContinuousLinearMap.id ℝ _).prod
          (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))) := by
      refine ContinuousLinearMap.ext (fun v => ?_)
      simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply]
      rw [← map_sub]
      congr 1
      simp
    rw [e]
    exact h5.congr_fderiv hEq
  have hg : gradient ℓ θ = gradient (fun y => Hf (y, θ)) θ := by
    unfold gradient
    rw [h4.fderiv, h3.fderiv]
  obtain ⟨hθ, _, hin⟩ := hst
  refine ⟨hθ, h3.differentiableAt, fun x' hx' => ?_⟩
  rw [← hg]; exact hin x' hx'
end p2


section p3
theorem main {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : PGLandscape.Closure.MDP S A) (πstar : PGLandscape.Closure.MPolicy S A) (hopt : PGLandscape.Closure.IsOptimal M πstar)
    (hA1 : PGLandscape.Closure.Assumption1 M πstar) (hA2 : PGLandscape.Closure.Assumption2 M)
    {d : ℕ} (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (πθ : EuclideanSpace ℝ (Fin d) → PGLandscape.Closure.MPolicy S A) (hΘ : PGLandscape.Closure.IsPolicyClass M Θ πθ)
    (ε : ℝ) (hC0 : PGLandscape.Closure.Condition0 M Θ πθ) (hC2 : PGLandscape.Closure.Condition2A M Θ πθ)
    (hC5 : Condition5 M Θ πθ ε)
    (θ : EuclideanSpace ℝ (Fin d)) (hθ : PGLandscape.Closure.IsStationary (PGLandscape.Closure.lossParam M πθ) Θ θ) :
    ∫ s, |PGLandscape.Closure.costToGo M (πθ θ) s - PGLandscape.Closure.bellmanOpt M (PGLandscape.Closure.costToGo M (πθ θ)) s|
      ∂(PGLandscape.Closure.occupancy M (πθ θ)) ≤ ε := by
  obtain ⟨hε, hC5'⟩ := hC5
  have hθΘ : θ ∈ Θ := hθ.1
  obtain ⟨C, hC⟩ := M.g_bounded
  have hJm := ctg_meas M (πθ θ)
  obtain ⟨B, hB⟩ := ctg_bdd M (πθ θ)
  have hocc : ∀ x, IsProbabilityMeasure (occupancy M (πθ x)) := fun x => occ_prob M (πθ x)
  obtain ⟨U, hUo, hU, hCD⟩ := hC0 θ hθΘ
  -- Bellman identity integrated
  have hT : ∀ b, bellmanObj M (πθ θ).1 (occupancy M (πθ b)) (costToGo M (πθ θ))
      = ∫ s, costToGo M (πθ θ) s ∂(occupancy M (πθ b)) := by
    intro b
    unfold bellmanObj
    exact integral_congr_ae (Filter.Eventually.of_forall (fun s => (bellman_eq M (πθ θ) s).symm))
  have hℓ : ∀ x, lossParam M πθ x = lossParam M πθ θ
      + bellmanObj M (πθ x).1 (occupancy M (πθ x)) (costToGo M (πθ θ))
      - bellmanObj M (πθ θ).1 (occupancy M (πθ x)) (costToGo M (πθ θ)) := by
    intro x
    have hpd := perf_diff M (πθ x) hJm B hB
    have h1 : ∫ s, (bellmanPi M (πθ x).1 (costToGo M (πθ θ)) s - costToGo M (πθ θ) s)
        ∂(occupancy M (πθ x))
        = bellmanObj M (πθ x).1 (occupancy M (πθ x)) (costToGo M (πθ θ))
          - ∫ s, costToGo M (πθ θ) s ∂(occupancy M (πθ x)) := by
      unfold bellmanObj
      exact integral_sub (bdd_integrable _ (bpi_meas M (πθ x) hJm) _ (bpi_bound M (πθ x) B C hB hC))
        (bdd_integrable _ hJm B hB)
    rw [h1] at hpd
    rw [hT x]
    have : lossParam M πθ θ = (1 - M.γ) * ∫ s, costToGo M (πθ θ) s ∂M.ρ := rfl
    have h2 : lossParam M πθ x = loss M (πθ x) := rfl
    rw [this, h2]; linarith
  have hst : PGLandscape.Closure.IsStationary (piObjective M πθ θ) Θ θ :=
    chain_stationary (fun p => bellmanObj M (πθ p.1).1 (occupancy M (πθ p.2)) (costToGo M (πθ θ)))
      U θ hUo hU hCD (lossParam M πθ) (lossParam M πθ θ) hℓ Θ hθ
  have h2 := hC2 θ hθΘ θ hst
  obtain ⟨θp, hθp, hθp'⟩ := hC5' θ hθΘ
  obtain ⟨π', hπ'f, hπ'⟩ := hA2 (costToGo M (πθ θ)) hJm ⟨B, hB⟩
  have hbdd : ∀ s, BddBelow (Set.range (fun a : M.As s =>
      M.g (s, a.1) + M.γ * ∫ s', costToGo M (πθ θ) s' ∂(M.P (s, a.1)))) := by
    intro s
    refine ⟨-C - M.γ * B, ?_⟩
    rintro _ ⟨a, rfl⟩
    have h1 := (abs_le.1 (hC (s, a.1))).1
    have h2 := (abs_le.1 (int_abs_le (M.P (s, a.1)) B hB)).1
    nlinarith [M.γ_pos]
  have hkey : ∀ s, bellmanOpt M (costToGo M (πθ θ)) s = bellmanPi M π'.1 (costToGo M (πθ θ)) s := by
    intro s
    apply le_antisymm
    · exact ciInf_le (hbdd s) ⟨π'.1 s, hπ'f s⟩
    · haveI : Nonempty (M.As s) := (M.As_nonempty s).to_subtype
      exact le_ciInf (fun a => hπ' s a.1 a.2)
  have hle : ∀ s, bellmanOpt M (costToGo M (πθ θ)) s ≤ costToGo M (πθ θ) s := by
    intro s
    rw [bellman_eq M (πθ θ) s]
    exact ciInf_le (hbdd s) ⟨(πθ θ).1 s, hΘ.2 θ hθΘ s⟩
  have habs : ∀ s, |costToGo M (πθ θ) s - bellmanOpt M (costToGo M (πθ θ)) s|
      = costToGo M (πθ θ) s - bellmanPi M π'.1 (costToGo M (πθ θ)) s := by
    intro s
    rw [← hkey s]
    exact abs_of_nonneg (sub_nonneg.2 (hle s))
  simp_rw [habs]
  rw [integral_sub (bdd_integrable _ hJm B hB)
    (bdd_integrable _ (bpi_meas M π' hJm) _ (bpi_bound M π' B C hB hC))]
  have e1 : piObjective M πθ θ θ = ∫ s, costToGo M (πθ θ) s ∂(occupancy M (πθ θ)) := hT θ
  have e2 : bellmanObj M π'.1 (occupancy M (πθ θ)) (costToGo M (πθ θ))
      = ∫ s, bellmanPi M π'.1 (costToGo M (πθ θ)) s ∂(occupancy M (πθ θ)) := rfl
  rw [← e2, ← e1]
  have := hθp' π' hπ'f
  have := h2 θp hθp
  linarith
end p3

end p1
end PGLandscape.ApproxClosure

theorem solution {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : PGLandscape.Closure.MDP S A) (πstar : PGLandscape.Closure.MPolicy S A) (hopt : PGLandscape.Closure.IsOptimal M πstar)
    (hA1 : PGLandscape.Closure.Assumption1 M πstar) (hA2 : PGLandscape.Closure.Assumption2 M)
    {d : ℕ} (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (πθ : EuclideanSpace ℝ (Fin d) → PGLandscape.Closure.MPolicy S A) (hΘ : PGLandscape.Closure.IsPolicyClass M Θ πθ)
    (ε : ℝ) (hC0 : PGLandscape.Closure.Condition0 M Θ πθ) (hC2 : PGLandscape.Closure.Condition2A M Θ πθ)
    (hC5 : PGLandscape.ApproxClosure.Condition5 M Θ πθ ε)
    (θ : EuclideanSpace ℝ (Fin d)) (hθ : PGLandscape.Closure.IsStationary (PGLandscape.Closure.lossParam M πθ) Θ θ) :
    ∫ s, |PGLandscape.Closure.costToGo M (πθ θ) s - PGLandscape.Closure.bellmanOpt M (PGLandscape.Closure.costToGo M (πθ θ)) s|
      ∂(PGLandscape.Closure.occupancy M (πθ θ)) ≤ ε :=
  PGLandscape.ApproxClosure.main M πstar hopt hA1 hA2 Θ πθ hΘ ε hC0 hC2 hC5 θ hθ
