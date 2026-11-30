-- Prove2me | solution 1 for OffPolicyDRL.CrossFit.theorem_6
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-11-30T02:08:01.752151+00:00
-- url     : https://prove2.me/submissions/d9c4fd2a-b763-4a35-8b8a-9e8f0a0754bd

import Definitions.hex_7b.hex_44.Def_OffPolicyDRL_CrossFit_Estimator

set_option autoImplicit false

section AssemblyScope
open MeasureTheory ProbabilityTheory Filter Topology Finset

namespace OffPolicyDRL.CrossFit.Assembly

theorem fold_sum {R : Type*} [AddCommMonoid R] (n : ℕ) (f : ℕ → R) :
    (∑ k : Fin (foldSize 0 n), f (foldIdx 0 n k)) +
      (∑ k : Fin (foldSize 1 n), f (foldIdx 1 n k)) = ∑ i ∈ range n, f i := by
  have h : n / 2 + (n - n / 2) = n := Nat.add_sub_of_le (Nat.div_le_self n 2)
  have hs := sum_range_add f (n / 2) (n - n / 2)
  rw [h] at hs
  have h0 : (0 : Fin 2) = 0 := rfl
  have h1 : (1 : Fin 2) ≠ 0 := by decide
  have hleft : (∑ k : Fin (foldSize 0 n), f (foldIdx 0 n k)) =
      ∑ i ∈ range (n / 2), f i := by
    calc
      _ = ∑ k : Fin (foldSize 0 n), f (k : ℕ) := by simp [foldIdx]
      _ = _ := by rw [Fin.sum_univ_eq_sum_range, foldSize, if_pos h0]
  have hright : (∑ k : Fin (foldSize 1 n), f (foldIdx 1 n k)) =
      ∑ i ∈ range (n - n / 2), f (n / 2 + i) := by
    calc
      _ = ∑ k : Fin (foldSize 1 n), f (n / 2 + (k : ℕ)) := by simp [foldIdx, h1]
      _ = _ := by rw [Fin.sum_univ_eq_sum_range (fun i => f (n / 2 + i)), foldSize, if_neg h1]
  rw [hleft, hright]
  exact hs.symm

theorem fold_of_idx (j : Fin 2) (n : ℕ) (k : Fin (foldSize j n)) :
    foldOf n (foldIdx j n k) = j := by
  fin_cases j
  · have hk := k.isLt
    simpa [foldSize, foldIdx, foldOf] using hk
  · have hi : ¬ n / 2 + (k : ℕ) < n / 2 := by omega
    simp [foldOf, foldIdx, hi]

theorem fold_size_le (j : Fin 2) (n : ℕ) : foldSize j n ≤ n := by
  unfold foldSize
  split
  · exact Nat.div_le_self n 2
  · exact Nat.sub_le _ _

theorem one_sub_one_sub (j : Fin 2) : 1 - (1 - j) = j := by
  fin_cases j <;> decide

theorem center_sum (n : ℕ) (g : ℕ → ℝ) (fit : Fin 2 → ℕ → ℝ)
    (rho : ℝ) (score : ∀ i, g i = rho + (g i - rho)) (hn : n ≠ 0) :
    √(n : ℝ) * ((n : ℝ)⁻¹ * ∑ i ∈ range n, fit (1 - foldOf n i) i) -
      √(n : ℝ) * rho - (√(n : ℝ))⁻¹ * ∑ i ∈ range n, (g i - rho) =
      (√(n : ℝ))⁻¹ * (∑ j : Fin 2, ∑ k : Fin (foldSize (1 - j) n),
        (fit j (foldIdx (1 - j) n k) - g (foldIdx (1 - j) n k))) := by
  have hpos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hs : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  have hsq := Real.mul_self_sqrt hpos.le
  have hcoeff : √(n : ℝ) * (n : ℝ)⁻¹ = (√(n : ℝ))⁻¹ := by
    field_simp
    exact Real.sq_sqrt hpos.le
  have hconst : (√(n : ℝ))⁻¹ * ((n : ℝ) * rho) = √(n : ℝ) * rho := by
    field_simp
    nlinarith [congrArg (· * rho) hsq]
  have hsplit := fold_sum n (fun i => fit (1 - foldOf n i) i - g i)
  have h0 : (1 : Fin 2) - 0 = 1 := by decide
  have h1 : (1 : Fin 2) - 1 = 0 := by decide
  simp only [fold_of_idx, h0, h1] at hsplit
  conv at hsplit => rhs; rw [sum_sub_distrib]
  have hscores : (∑ i ∈ range n, g i) = (n : ℝ) * rho + ∑ i ∈ range n, (g i - rho) := by
    conv_lhs => arg 2; intro i; rw [score i]
    simp [nsmul_eq_mul]
  rw [← mul_assoc, hcoeff, Fin.sum_univ_two]
  change _ = (√(n : ℝ))⁻¹ *
    ((∑ k : Fin (foldSize 1 n), (fit 0 (foldIdx 1 n k) - g (foldIdx 1 n k))) +
      ∑ k : Fin (foldSize 0 n), (fit 1 (foldIdx 0 n k) - g (foldIdx 0 n k)))
  rw [add_comm (∑ k : Fin (foldSize 1 n), _), hsplit, hscores, mul_sub,
      mul_add, hconst]
  ring

theorem rate_domination {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : ℕ → Ω → ℝ} (hg : TendstoInMeasure μ g atTop (fun _ => 0))
    (h : ∀ n ω, |f n ω| ≤ |g n ω|) :
    TendstoInMeasure μ f atTop (fun _ => 0) := by
  rw [tendstoInMeasure_iff_norm] at hg ⊢
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hg ε hε)
    (fun _ => bot_le) (fun n => measure_mono ?_)
  intro ω hω
  simpa only [Set.mem_ofPred_eq, sub_zero, Real.norm_eq_abs] using
    le_trans (by simpa only [Set.mem_ofPred_eq, sub_zero, Real.norm_eq_abs] using hω) (h n ω)

theorem rate_add {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : ℕ → Ω → ℝ} (hf : TendstoInMeasure μ f atTop (fun _ => 0))
    (hg : TendstoInMeasure μ g atTop (fun _ => 0)) :
    TendstoInMeasure μ (fun n ω => f n ω + g n ω) atTop (fun _ => 0) := by
  rw [tendstoInMeasure_iff_norm] at hf hg ⊢
  intro ε hε
  have hε₂ : 0 < ε / 2 := by positivity
  have hlim := (hf (ε / 2) hε₂).add (hg (ε / 2) hε₂)
  rw [zero_add] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => bot_le) (fun n => (measure_mono ?_).trans (measure_union_le _ _))
  intro ω hω
  simp only [Set.mem_union, Set.mem_ofPred_eq, sub_zero, Real.norm_eq_abs] at *
  by_contra! h
  linarith [abs_add_le (f n ω) (g n ω)]

theorem rescale_fold (n m : ℕ) (hm : m ≤ n) (x : ℝ) (hzero : m = 0 → x = 0) :
    |(√(n : ℝ))⁻¹ * x| ≤ |(√(m : ℝ))⁻¹ * x| := by
  by_cases hz : m = 0
  · simp [hzero hz]
  · have hs : 0 < √(m : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hz))
    have hle : √(m : ℝ) ≤ √(n : ℝ) := Real.sqrt_le_sqrt (Nat.cast_le.mpr hm)
    rw [abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
      abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hs hle) (abs_nonneg _)

end OffPolicyDRL.CrossFit.Assembly

end AssemblyScope

section LimitScope
open MeasureTheory ProbabilityTheory Filter Topology Finset

namespace OffPolicyDRL.CrossFit.Assembly

theorem rate_const_mul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : ℕ → Ω → ℝ} (hf : TendstoInMeasure μ f atTop (fun _ => 0)) (c : ℝ) :
    TendstoInMeasure μ (fun n ω => c * f n ω) atTop (fun _ => 0) := by
  by_cases hc : c = 0
  · rw [tendstoInMeasure_iff_norm]
    intro ε hε
    simp [hc, not_le.mpr hε, tendsto_const_nhds]
  have hc' : 0 < |c| := abs_pos.mpr hc
  rw [tendstoInMeasure_iff_norm] at hf ⊢
  intro ε hε
  have hpos : 0 < ε / |c| := div_pos hε hc'
  convert hf (ε / |c|) hpos using 1
  ext n
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq, sub_zero, Real.norm_eq_abs, abs_mul]
  rw [div_le_iff₀ hc', mul_comm]

theorem scaled_fold_bias (n m : ℕ) (hm : m ≤ n) (b : ℝ) :
    |(√(n : ℝ))⁻¹ * ((m : ℝ) * b)| ≤ √(n : ℝ) * |b| := by
  rw [abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
    abs_of_nonneg (Nat.cast_nonneg _), ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  calc
    (√(n : ℝ))⁻¹ * (m : ℝ) ≤ (√(n : ℝ))⁻¹ * (n : ℝ) :=
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hm) (inv_nonneg.mpr (Real.sqrt_nonneg _))
    _ = √(n : ℝ) := by
      by_cases hn : n = 0
      · simp [hn]
      have hp : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      calc
        (√(n : ℝ))⁻¹ * (n : ℝ) = (√(n : ℝ))⁻¹ * (√(n : ℝ) * √(n : ℝ)) :=
          congrArg ((√(n : ℝ))⁻¹ * ·) (Real.mul_self_sqrt hp.le).symm
        _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.2 hp).ne', one_mul]

theorem rate_fold {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (j : Fin 2)
    (d : (n : ℕ) → Ω → Fin (foldSize (1 - j) n) → ℝ)
    (b err : ℕ → Ω → ℝ) (C : ℝ)
    (hcenter : TendstoInMeasure μ
      (fun n ω => (√(foldSize (1 - j) n : ℝ))⁻¹ * ∑ k, (d n ω k - b n ω)) atTop
      (fun _ => 0))
    (herr : TendstoInMeasure μ (fun (n : ℕ) ω => √(n : ℝ) * err n ω) atTop (fun _ => 0))
    (hb : ∀ n ω, |b n ω| ≤ |C| * |err n ω|) :
    TendstoInMeasure μ (fun (n : ℕ) ω => (√(n : ℝ))⁻¹ * ∑ k, d n ω k) atTop (fun _ => 0) := by
  have hcent : TendstoInMeasure μ (fun (n : ℕ) ω => (√(n : ℝ))⁻¹ * ∑ k, (d n ω k - b n ω))
      atTop (fun _ => 0) := by
    apply rate_domination hcenter
    intro n ω
    apply rescale_fold _ _ (fold_size_le _ _)
    intro hz
    letI : IsEmpty (Fin (foldSize (1 - j) n)) := ⟨fun k => by
      exact (Nat.not_lt_zero (k : ℕ)) (by simpa only [hz] using k.isLt)⟩
    exact Finset.sum_of_isEmpty _
  have hbiased : TendstoInMeasure μ
      (fun (n : ℕ) ω => (√(n : ℝ))⁻¹ * ((foldSize (1 - j) n : ℝ) * b n ω))
      atTop (fun _ => 0) := by
    apply rate_domination (rate_const_mul herr C)
    intro n ω
    calc
      _ ≤ √(n : ℝ) * |b n ω| := scaled_fold_bias _ _ (fold_size_le _ _) _
      _ ≤ √(n : ℝ) * (|C| * |err n ω|) :=
        mul_le_mul_of_nonneg_left (hb n ω) (Real.sqrt_nonneg _)
      _ = _ := by
        rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
        ring
  apply TendstoInMeasure.congr_left _ (rate_add hcent hbiased)
  intro n
  filter_upwards [] with ω
  simp [Finset.sum_sub_distrib, nsmul_eq_mul, mul_sub]

end OffPolicyDRL.CrossFit.Assembly

end LimitScope

section LinearScope
open MeasureTheory ProbabilityTheory Filter Topology Finset

namespace OffPolicyDRL.CrossFit.Assembly

theorem assembled_linear {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [MeasurableSpace.CountablyGenerated A] (M : Model S A)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (O : ℕ → Ω → S × A × ℝ × S) (L : Learners S A)
    (hscore : ∀ o, M.ψ M.w M.q o = M.ρ + M.φeff o)
    (hmean : ∫ o, M.ψ M.w M.q o ∂M.obsLaw = M.ρ)
    (hcenter : ∀ j : Fin 2, TendstoInMeasure μ
      (fun n ω => (√(foldSize (1 - j) n : ℝ))⁻¹ *
        ∑ k : Fin (foldSize (1 - j) n),
          (M.ψ (what L O j n ω) (qhat L O j n ω) (O (foldIdx (1 - j) n k) ω) -
            M.ψ M.w M.q (O (foldIdx (1 - j) n k) ω) -
            (∫ o, M.ψ (what L O j n ω) (qhat L O j n ω) o ∂M.obsLaw -
              ∫ o, M.ψ M.w M.q o ∂M.obsLaw)))
      atTop (fun _ => 0))
    (C : ℝ)
    (hb : ∀ j n ω, |∫ o, M.ψ (what L O j n ω) (qhat L O j n ω) o ∂M.obsLaw - M.ρ| ≤
      C * errW M L O j n ω * errQ M L O j n ω)
    (herr : ∀ j, TendstoInMeasure μ
      (fun (n : ℕ) ω => √(n : ℝ) * errW M L O j n ω * errQ M L O j n ω) atTop (fun _ => 0)) :
    TendstoInMeasure μ
      (fun (n : ℕ) ω => √(n : ℝ) * (estimate M L O n ω - M.ρ) -
        (√(n : ℝ))⁻¹ * ∑ i ∈ range n, M.φeff (O i ω))
      atTop (fun _ => 0) := by
  let d (j : Fin 2) (n : ℕ) (ω : Ω) (k : Fin (foldSize (1 - j) n)) :=
    M.ψ (what L O j n ω) (qhat L O j n ω) (O (foldIdx (1 - j) n k) ω) -
      M.ψ M.w M.q (O (foldIdx (1 - j) n k) ω)
  let b (j : Fin 2) (n : ℕ) (ω : Ω) :=
    (∫ o, M.ψ (what L O j n ω) (qhat L O j n ω) o ∂M.obsLaw) - M.ρ
  have hfold (j : Fin 2) : TendstoInMeasure μ
      (fun (n : ℕ) ω => (√(n : ℝ))⁻¹ * ∑ k, d j n ω k) atTop (fun _ => 0) := by
    refine rate_fold j (d j) (b j) (fun n ω => errW M L O j n ω * errQ M L O j n ω) C ?_ ?_ ?_
    · simpa only [d, b, hmean] using hcenter j
    · simpa only [mul_assoc] using herr j
    · intro n ω
      refine (hb j n ω).trans ?_
      rw [mul_assoc, ← abs_mul]
      exact le_abs_self _
  apply TendstoInMeasure.congr_left _ (rate_add (hfold 0) (hfold 1))
  intro n
  filter_upwards [] with ω
  by_cases hn : n = 0
  · simp [hn]
  have hid (i : ℕ) : M.ψ M.w M.q (O i ω) - M.ρ = M.φeff (O i ω) := by
    rw [hscore]; ring
  have hh := center_sum n (fun i => M.ψ M.w M.q (O i ω))
    (fun j i => M.ψ (what L O j n ω) (qhat L O j n ω) (O i ω)) M.ρ
    (fun i => by ring) hn
  rw [Fin.sum_univ_two, mul_add] at hh
  simp_rw [hid] at hh
  simpa only [d, estimate, mul_sub] using hh.symm

end OffPolicyDRL.CrossFit.Assembly

end LinearScope

section NormalLimitScope
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ProbabilityTheory

namespace OffPolicyDRL.CrossFit.Assembly

theorem distribution_of_linear {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {μ' : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    (E X : ℕ → Ω → ℝ) (Z : Ω' → ℝ)
    (hE : ∀ n, Measurable (E n)) (hX : ∀ n, Measurable (X n))
    (hi : iIndepFun X μ) (hsame : ∀ n, IdentDistrib (X n) (X 0) μ μ)
    (h2 : MemLp (X 0) 2 μ) (hmean : ∫ ω, X 0 ω ∂μ = 0)
    (hZ : HasLaw Z (gaussianReal 0 (Var[X 0; μ]).toNNReal) μ')
    (hlin : TendstoInMeasure μ
      (fun (n : ℕ) ω => E n ω - (√(n : ℝ))⁻¹ * ∑ i ∈ Finset.range n, X i ω)
      atTop (fun _ => 0)) :
    TendstoInDistribution E atTop Z (fun _ => μ) μ' := by
  let H (n : ℕ) (ω : Ω) := (√(n : ℝ))⁻¹ * ∑ i ∈ Finset.range n, X i ω
  have hH (n : ℕ) : Measurable (H n) := by
    unfold H
    fun_prop
  have ht : TendstoInDistribution H atTop Z (fun _ => μ) μ' := by
    simpa only [H, hmean, mul_zero, sub_zero] using
      tendstoInDistribution_inv_sqrt_mul_sum_sub hZ h2 hi hsame
  have hdiff (n : ℕ) : AEMeasurable (fun ω => E n ω - H n ω) μ :=
    ((hE n).sub (hH n)).aemeasurable
  have hs := ht.add_of_tendstoInMeasure_const hlin hdiff
  refine TendstoInDistribution.congr (fun n => ?_) ?_ hs
  · filter_upwards [] with ω
    change H n ω + (E n ω - H n ω) = E n ω
    ring
  · filter_upwards [] with ω
    simp

end OffPolicyDRL.CrossFit.Assembly

end NormalLimitScope

section MixedReplayScope
set_option autoImplicit false

section OccupancyPacket
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace OffPolicyDRL.CrossFit.Occupancy

-- Bounded integrals and Markov powers reused from the accepted variance packet.
theorem integ_bounded {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {f : X → ℝ} {C : ℝ}
    (hf : Measurable f) (hC : ∀ x, ‖f x‖ ≤ C) : Integrable f μ :=
  (integrable_const C).mono' hf.aestronglyMeasurable (Eventually.of_forall hC)

theorem norm_integ_bounded {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {f : X → ℝ} {C : ℝ}
    (hC : ∀ᵐ x ∂μ, ‖f x‖ ≤ C) : ‖∫ x, f x ∂μ‖ ≤ C := by
  simpa [Measure.real] using norm_integral_le_of_norm_le_const hC

theorem step_markov {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : Model S A) (hM : M.Standing) (k : ℕ) :
    IsMarkovKernel (M.toMDP.stepKernelPow M.πe k) := by
  letI : IsMarkovKernel M.πe := hM.markov_πe
  letI : IsMarkovKernel M.P := hM.bounded.markov_P
  induction k with
  | zero =>
    rw [MDP.stepKernelPow]
    infer_instance
  | succ k ih =>
    letI := ih
    rw [MDP.stepKernelPow, MDP.stepKernel]
    infer_instance

theorem mean_measurable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : Model S A) (hM : M.Standing) : Measurable M.toMDP.meanReward := by
  letI : IsMarkovKernel M.Rw := hM.bounded.markov_Rw
  exact (stronglyMeasurable_id.integral_kernel (κ := M.Rw)).measurable

theorem mean_norm_le {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : Model S A) (hM : M.Standing) (x : S × A) :
    ‖M.toMDP.meanReward x‖ ≤ M.Rmax := by
  letI : IsMarkovKernel M.Rw := hM.bounded.markov_Rw
  apply norm_integ_bounded (μ := M.Rw x)
  have hm : ∀ᵐ r ∂M.Rw x, r ∈ Set.Icc (0 : ℝ) M.Rmax := hM.bounded.reward_mem x
  filter_upwards [hm] with r hr
  rw [Real.norm_eq_abs, abs_of_nonneg hr.1]
  exact hr.2


variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
variable (M : Model S A) (hM : M.Standing)

noncomputable def stateAction (t : ℕ) : Measure (S × A) := M.margSA M.ν0e M.πe t
noncomputable def stateOnly (t : ℕ) : Measure S := M.margS M.ν0e M.πe t

include hM in
theorem stateAction_prob (t : ℕ) : IsProbabilityMeasure (stateAction M t) := by
  letI := hM.markov_πe
  letI := hM.prob_ν0e
  letI := step_markov M hM t
  unfold stateAction MDP.margSA
  infer_instance

include hM in
theorem stateOnly_prob (t : ℕ) : IsProbabilityMeasure (stateOnly M t) := by
  letI := stateAction_prob M hM t
  change IsProbabilityMeasure ((stateAction M t).map Prod.fst)
  exact Measure.isProbabilityMeasure_map measurable_fst.aemeasurable

theorem stateAction_zero : stateAction M 0 = M.ν0e ⊗ₘ M.πe := by
  simp [stateAction, MDP.margSA, MDP.stepKernelPow, Measure.id_comp]

include hM in
theorem stateAction_succ (t : ℕ) :
    stateAction M (t+1) = (M.P ∘ₘ stateAction M t) ⊗ₘ M.πe := by
  letI := hM.bounded.markov_P
  letI := hM.markov_πe
  letI := stateAction_prob M hM t
  calc
    _ = (Kernel.id ×ₖ M.πe) ∘ₘ (M.P ∘ₘ stateAction M t) := by
      rw [Measure.comp_assoc]
      unfold stateAction MDP.margSA
      rw [MDP.stepKernelPow, MDP.stepKernel, Measure.comp_assoc]
    _ = _ := (Measure.compProd_eq_comp_prod _ _).symm

include hM in
theorem stateOnly_zero : stateOnly M 0 = M.ν0e := by
  letI := hM.prob_ν0e
  letI := hM.markov_πe
  change (stateAction M 0).fst = M.ν0e
  rw [stateAction_zero, Measure.fst_compProd]

include hM in
theorem stateOnly_succ (t : ℕ) : stateOnly M (t+1) = M.P ∘ₘ stateAction M t := by
  letI := hM.bounded.markov_P
  letI := hM.markov_πe
  letI := stateAction_prob M hM t
  change (stateAction M (t+1)).fst = _
  rw [stateAction_succ M hM, Measure.fst_compProd]

include hM in
theorem stateAction_disintegrate (t : ℕ) : stateAction M t = stateOnly M t ⊗ₘ M.πe := by
  cases t with
  | zero => rw [stateOnly_zero M hM, stateAction_zero]
  | succ t => rw [stateOnly_succ M hM, stateAction_succ M hM]

noncomputable def weights (t : ℕ) : ENNReal := ENNReal.ofReal (M.γ ^ t)
noncomputable def scale : ENNReal := ENNReal.ofReal (1-M.γ)
noncomputable def stateSeries : Measure S := Measure.sum fun t => weights M t • stateOnly M t

include hM in
theorem weights_succ (t : ℕ) : weights M (t+1) = weights M t * ENNReal.ofReal M.γ := by
  unfold weights
  rw [pow_succ, ENNReal.ofReal_mul (pow_nonneg hM.γ_nonneg _)]

include hM in
theorem stateSeries_mass : stateSeries M Set.univ = (scale M)⁻¹ := by
  have hprob (t : ℕ) : stateOnly M t Set.univ = 1 := (stateOnly_prob M hM t).measure_univ
  simp only [stateSeries, Measure.sum_apply _ MeasurableSet.univ, Measure.smul_apply, smul_eq_mul,
    hprob, mul_one, weights, ENNReal.ofReal_pow hM.γ_nonneg]
  rw [ENNReal.tsum_geometric, scale, ENNReal.ofReal_sub _ hM.γ_nonneg, ENNReal.ofReal_one]

include hM in
theorem stateSeries_finite : IsFiniteMeasure (stateSeries M) := by
  constructor
  rw [stateSeries_mass M hM]
  exact lt_of_le_of_ne le_top (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_ne_zero_iff.mpr (sub_pos.mpr hM.γ_lt_one)))

theorem occ_eq : M.occ = scale M • stateSeries M := rfl

include hM in
theorem occ_prob : IsProbabilityMeasure M.occ := by
  constructor
  rw [occ_eq, Measure.smul_apply, smul_eq_mul, stateSeries_mass M hM]
  exact ENNReal.mul_inv_cancel (ENNReal.ofReal_ne_zero_iff.mpr (sub_pos.mpr hM.γ_lt_one)) ENNReal.ofReal_ne_top

include hM in
theorem occ_state_action : M.occ ⊗ₘ M.πe =
    scale M • Measure.sum (fun t => weights M t • stateAction M t) := by
  letI := hM.markov_πe
  letI := stateSeries_finite M hM
  letI (t : ℕ) := stateOnly_prob M hM t
  haveI (t : ℕ) : SFinite (weights M t • stateOnly M t) := by
    letI : IsFiniteMeasure (weights M t • stateOnly M t) := by
      constructor
      rw [Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
      exact ENNReal.ofReal_lt_top
    infer_instance
  rw [occ_eq, Measure.compProd_smul_left, stateSeries, Measure.compProd_sum_left]
  congr 1
  apply congrArg Measure.sum
  funext t
  rw [Measure.compProd_smul_left, ← stateAction_disintegrate M hM]

include hM in
theorem occ_balance : M.occ = scale M • M.ν0e +
    ENNReal.ofReal M.γ • (M.P ∘ₘ (M.occ ⊗ₘ M.πe)) := by
  rw [occ_state_action M hM, Measure.comp_smul, Measure.bind_sum _ _ M.P.aemeasurable, occ_eq]
  simp_rw [Measure.comp_smul, ← stateOnly_succ M hM]
  ext s hs
  simp only [stateSeries, Measure.smul_apply, Measure.add_apply, smul_eq_mul, Measure.sum_apply _ hs]
  have htail : (∑' t, weights M (t+1) * stateOnly M (t+1) s) =
      ENNReal.ofReal M.γ * ∑' t, weights M t * stateOnly M (t+1) s := by
    rw [← ENNReal.tsum_mul_left]
    apply tsum_congr
    intro t
    rw [weights_succ M hM]
    ac_rfl
  rw [tsum_eq_zero_add' ENNReal.summable, stateOnly_zero M hM, htail,
    show weights M 0 = 1 by simp [weights], one_mul, mul_add]
  ac_rfl

end OffPolicyDRL.CrossFit.Occupancy
end OccupancyPacket

section ObservationChangePacket
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace OffPolicyDRL.CrossFit.Occupancy

/-- Change the first marginal of a composition product, leaving the kernel fixed. -/
theorem density_compProd_fst {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (κ : Kernel X Y) [IsFiniteKernel κ] (d : X → ℝ≥0∞) (hd : Measurable d)
    (heq : ν.withDensity d = μ) : (ν ⊗ₘ κ).withDensity (fun x => d x.1) = μ ⊗ₘ κ := by
  have hac : μ ≪ ν := heq ▸ withDensity_absolutelyContinuous ν d
  have hr : μ.rnDeriv ν =ᵐ[ν] d := heq ▸ Measure.rnDeriv_withDensity ν hd
  have hrprod := Measure.ae_eq_compProd_of_ae_eq_fst κ (by fun_prop) hd hr
  have h := (rnDeriv_measure_compProd_left μ ν κ).trans hrprod
  rw [withDensity_congr_ae h.symm]
  exact Measure.withDensity_rnDeriv_eq _ _ (hac.compProd_left _)

/-- A finite change of measure gives both weighted integrability and the
integral identity, even if the density itself is unbounded. -/
theorem integral_of_density {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) [SigmaFinite μ] [IsFiniteMeasure ν] {d : X → ℝ≥0∞} (hd : Measurable d)
    (hν : μ.withDensity d = ν) {f : X → ℝ} (hf : Integrable f ν) :
    Integrable (fun x => (d x).toReal * f x) μ ∧
      (∫ x, (d x).toReal * f x ∂μ) = ∫ x, f x ∂ν := by
  have hderiv : ν.rnDeriv μ =ᵐ[μ] d := hν ▸ Measure.rnDeriv_withDensity μ hd
  have hdtop : ∀ᵐ x ∂μ, d x < ∞ := by
    filter_upwards [hderiv, Measure.rnDeriv_lt_top ν μ] with x hx ht
    exact hx ▸ ht
  constructor
  · exact (integrable_withDensity_iff_integrable_smul' hd hdtop).mp (hν.symm ▸ hf)
  · rw [← hν, integral_withDensity_eq_integral_toReal_smul hd hdtop]
    simp only [smul_eq_mul]

-- The exact recorded observation marginals from the accepted variance packet.
theorem obs_state_action {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : Model S A) (hM : M.Standing) :
    M.obsLaw.map (fun o => (o.1, o.2.1)) = M.ν0b ⊗ₘ M.πb := by
  letI : IsMarkovKernel M.πb := hM.markov_πb
  letI : IsMarkovKernel M.Rw := hM.bounded.markov_Rw
  letI : IsMarkovKernel M.P := hM.bounded.markov_P
  letI : IsProbabilityMeasure M.ν0b := hM.prob_ν0b
  unfold Model.obsLaw
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  exact Measure.fst_compProd (M.ν0b ⊗ₘ M.πb) (M.Rw ×ₖ M.P)

theorem obs_state {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : Model S A) (hM : M.Standing) : M.obsLaw.map Prod.fst = M.ν0b := by
  letI : IsMarkovKernel M.πb := hM.markov_πb
  letI : IsProbabilityMeasure M.ν0b := hM.prob_ν0b
  calc
    M.obsLaw.map Prod.fst =
        (M.obsLaw.map (fun o => (o.1, o.2.1))).map Prod.fst := by
      rw [Measure.map_map (by fun_prop) (by fun_prop)]
      rfl
    _ = M.ν0b := by
      rw [obs_state_action M hM]
      exact Measure.fst_compProd M.ν0b M.πb


variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
variable (M : Model S A) (hM : M.Standing)

abbrev Observation (S A : Type*) := S × A × ℝ × S
abbrev RawObservation (S A : Type*) := (S × A) × (ℝ × S)

def regroup (x : RawObservation S A) : Observation S A := (x.1.1, x.1.2, x.2.1, x.2.2)

noncomputable def rawBehavior : Measure (RawObservation S A) :=
  (M.ν0b ⊗ₘ M.πb) ⊗ₘ (M.Rw ×ₖ M.P)

noncomputable def rawEvaluation : Measure (RawObservation S A) :=
  (M.occ ⊗ₘ M.πe) ⊗ₘ (M.Rw ×ₖ M.P)

noncomputable def actionDensity [MeasurableSpace.CountablyGenerated A] (x : S × A) : ℝ≥0∞ :=
  M.occ.rnDeriv M.ν0b x.1 * Kernel.rnDeriv M.πe M.πb x.1 x.2

variable [MeasurableSpace.CountablyGenerated A]

theorem actionDensity_measurable : Measurable (actionDensity M) :=
  ((Measure.measurable_rnDeriv _ _).comp measurable_fst).mul (Kernel.measurable_rnDeriv _ _)

include hM in
theorem weighted_state_action : (M.ν0b ⊗ₘ M.πb).withDensity (actionDensity M) = M.occ ⊗ₘ M.πe := by
  letI := hM.markov_πb
  letI := hM.markov_πe
  letI := hM.prob_ν0b
  letI := occ_prob M hM
  let d := Kernel.rnDeriv M.πe M.πb
  have hK : M.πb.withDensity d = M.πe :=
    Kernel.ext fun s => Kernel.withDensity_rnDeriv_eq (hM.policy_ac s)
  haveI : IsMarkovKernel (M.πb.withDensity d) := hK ▸ hM.markov_πe
  have hObs : (M.ν0b ⊗ₘ M.πb).withDensity (fun x => M.occ.rnDeriv M.ν0b x.1) = M.occ ⊗ₘ M.πb :=
    density_compProd_fst M.occ M.ν0b M.πb _ (Measure.measurable_rnDeriv _ _)
      (Measure.withDensity_rnDeriv_eq _ _ hM.visitation_ac)
  unfold actionDensity
  rw [show (fun x : S × A => M.occ.rnDeriv M.ν0b x.1 * d x.1 x.2) =
      ((fun x => M.occ.rnDeriv M.ν0b x.1) * fun x => d x.1 x.2) by rfl,
    withDensity_mul _ (by fun_prop) (Kernel.measurable_rnDeriv _ _), hObs,
    ← Measure.compProd_withDensity (Kernel.measurable_rnDeriv _ _), hK]

include hM in
theorem raw_eval_prob : IsProbabilityMeasure (rawEvaluation M) := by
  letI := occ_prob M hM
  letI := hM.markov_πe
  letI := hM.bounded.markov_Rw
  letI := hM.bounded.markov_P
  unfold rawEvaluation
  infer_instance

include hM in
theorem raw_density : (rawBehavior M).withDensity (fun x => actionDensity M x.1) = rawEvaluation M := by
  letI := occ_prob M hM
  letI := hM.prob_ν0b
  letI := hM.markov_πe
  letI := hM.markov_πb
  letI := hM.bounded.markov_Rw
  letI := hM.bounded.markov_P
  unfold rawBehavior rawEvaluation
  exact density_compProd_fst _ _ _ _ (actionDensity_measurable M) (weighted_state_action M hM)

include hM in
theorem integral_weighted_observation {G : Observation S A → ℝ} (hG : Measurable G)
    (hInt : Integrable (G ∘ regroup) (rawEvaluation M)) :
    Integrable (fun o => M.w o.1 * M.η o.1 o.2.1 * G o) M.obsLaw ∧
    (∫ o, M.w o.1 * M.η o.1 o.2.1 * G o ∂M.obsLaw) = ∫ x, G (regroup x) ∂rawEvaluation M := by
  letI := raw_eval_prob M hM
  letI := hM.prob_ν0b
  letI := hM.markov_πb
  letI := hM.bounded.markov_Rw
  letI := hM.bounded.markov_P
  letI : IsProbabilityMeasure (rawBehavior M) := by unfold rawBehavior; infer_instance
  let W : Observation S A → ℝ := fun o => M.w o.1 * M.η o.1 o.2.1 * G o
  have hD : Measurable (fun x : RawObservation S A => actionDensity M x.1) :=
    (actionDensity_measurable M).comp measurable_fst
  have hm : Measurable (regroup : RawObservation S A → Observation S A) := by unfold regroup; fun_prop
  have hW : Measurable W := by
    have hw : Measurable M.w := (Measure.measurable_rnDeriv _ _).ennreal_toReal
    have he : Measurable (fun x : S × A => M.η x.1 x.2) :=
      (Kernel.measurable_rnDeriv M.πe M.πb).ennreal_toReal
    have hsa : Measurable (fun o : Observation S A => (o.1, o.2.1)) := by fun_prop
    exact ((hw.comp measurable_fst).mul (he.comp hsa)).mul hG
  have hcomp : W ∘ regroup = fun x => (actionDensity M x.1).toReal * G (regroup x) := by
    funext x
    simp only [W, Function.comp_apply, regroup, actionDensity, ENNReal.toReal_mul, Model.w, Model.η]
  have h := integral_of_density (rawBehavior M) (rawEvaluation M) hD (raw_density M hM) hInt
  change Integrable W ((rawBehavior M).map regroup) ∧
    (∫ o, W o ∂((rawBehavior M).map regroup)) = _
  refine ⟨(integrable_map_measure hW.aestronglyMeasurable hm.aemeasurable).2 ?_, ?_⟩
  · rw [hcomp]; exact h.1
  · rw [integral_map hm.aemeasurable hW.aestronglyMeasurable]
    change (∫ x, (W ∘ regroup) x ∂rawBehavior M) = _
    rw [hcomp]
    exact h.2

include hM in
theorem integral_weighted_state {f : S → ℝ} (hf : Measurable f) (hInt : Integrable f M.occ) :
    Integrable (fun o : Observation S A => M.w o.1 * f o.1) M.obsLaw ∧
    (∫ o, M.w o.1 * f o.1 ∂M.obsLaw) = ∫ s, f s ∂M.occ := by
  letI := occ_prob M hM
  letI := hM.prob_ν0b
  let F := fun s => M.w s * f s
  have hF : Measurable F := ((Measure.measurable_rnDeriv _ _).ennreal_toReal).mul hf
  have h := integral_of_density M.ν0b M.occ (Measure.measurable_rnDeriv _ _)
    (Measure.withDensity_rnDeriv_eq _ _ hM.visitation_ac) hInt
  change Integrable (F ∘ Prod.fst) M.obsLaw ∧ (∫ o, (F ∘ Prod.fst) o ∂M.obsLaw) = _
  constructor
  · apply (integrable_map_measure hF.aestronglyMeasurable measurable_fst.aemeasurable).1
    rw [obs_state M hM]
    exact h.1
  · have hm : Measurable (Prod.fst : Observation S A → S) := measurable_fst
    calc
      _ = ∫ s, F s ∂(M.obsLaw.map Prod.fst) := (integral_map hm.aemeasurable hF.aestronglyMeasurable).symm
      _ = _ := by rw [obs_state M hM]; exact h.2

include hM in
theorem rawEvaluation_next : (rawEvaluation M).map (fun x => x.2.2) = M.P ∘ₘ (M.occ ⊗ₘ M.πe) := by
  letI := occ_prob M hM
  letI := hM.markov_πe
  letI := hM.bounded.markov_Rw
  letI := hM.bounded.markov_P
  rw [show (rawEvaluation M).map (fun x => x.2.2) = (rawEvaluation M).snd.map Prod.snd by
    rw [Measure.snd, Measure.map_map measurable_snd measurable_snd]; rfl]
  rw [rawEvaluation, Measure.snd_compProd, Measure.map_comp _ _ measurable_snd]
  rw [← Kernel.snd_eq, Kernel.snd_prod]

end OffPolicyDRL.CrossFit.Occupancy
end ObservationChangePacket

section RewardIdentityPacket
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace OffPolicyDRL.CrossFit.Occupancy

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
variable [MeasurableSpace.CountablyGenerated A]
variable (M : Model S A) (hM : M.Standing)

noncomputable def actionSeries : Measure (S × A) := Measure.sum fun t => weights M t • stateAction M t

include hM in
theorem actionSeries_finite : IsFiniteMeasure (actionSeries M) := by
  have ha (t : ℕ) : stateAction M t Set.univ = 1 := (stateAction_prob M hM t).measure_univ
  have hb (t : ℕ) : stateOnly M t Set.univ = 1 := (stateOnly_prob M hM t).measure_univ
  have he : actionSeries M Set.univ = stateSeries M Set.univ := by
    simp only [actionSeries, stateSeries, Measure.sum_apply _ MeasurableSet.univ,
      Measure.smul_apply, smul_eq_mul, ha, hb]
  constructor
  rw [he]
  exact (stateSeries_finite M hM).measure_univ_lt_top

noncomputable def discountedTerms (t : ℕ) : ℝ :=
  M.γ ^ t * ∫ x, M.meanReward x ∂stateAction M t

include hM in
theorem discountedTerms_summable : Summable (discountedTerms M) := by
  have hbound (t : ℕ) : ‖discountedTerms M t‖ ≤ M.γ ^ t * M.Rmax := by
    letI := stateAction_prob M hM t
    unfold discountedTerms
    rw [norm_mul, Real.norm_of_nonneg (pow_nonneg hM.γ_nonneg _)]
    exact mul_le_mul_of_nonneg_left
      (norm_integ_bounded (Eventually.of_forall (mean_norm_le M hM))) (pow_nonneg hM.γ_nonneg _)
  exact (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbound
    ((summable_geometric_of_lt_one hM.γ_nonneg hM.γ_lt_one).mul_right M.Rmax)).of_norm

include hM in
theorem value_series : M.ρ = (1-M.γ) * ∑' t, discountedTerms M t := by
  have hγ := (hasSum_geometric_of_lt_one hM.γ_nonneg hM.γ_lt_one).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hh := (discountedTerms_summable M hM).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have H := (hγ.inv₀ (inv_ne_zero (sub_ne_zero.mpr hM.γ_lt_one.ne'))).mul hh
  have H' : Tendsto (fun T : ℕ => M.policyValueT M.γ M.ν0e M.πe T) atTop
      (𝓝 ((1 - M.γ) * ∑' t, discountedTerms M t)) := by
    simpa only [Function.comp_apply, inv_inv, MDP.policyValueT, discountedTerms, stateAction] using H
  exact H'.limUnder_eq

private theorem bounded_integrable_finite {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {f : X → ℝ} {C : ℝ} (hf : Measurable f) (hC : ∀ x, ‖f x‖ ≤ C) : Integrable f μ :=
  (integrable_const C).mono' hf.aestronglyMeasurable (Eventually.of_forall hC)

include hM in
theorem value_occ_integral : M.ρ = ∫ x, M.meanReward x ∂(M.occ ⊗ₘ M.πe) := by
  letI := actionSeries_finite M hM
  have hi : Integrable M.toMDP.meanReward (actionSeries M) :=
    bounded_integrable_finite (mean_measurable M hM) (mean_norm_le M hM)
  rw [value_series M hM, occ_state_action M hM]
  rw [integral_smul_measure, integral_sum_measure hi]
  simp only [scale, ENNReal.toReal_ofReal (sub_nonneg.mpr hM.γ_lt_one.le), smul_eq_mul]
  congr 1
  apply tsum_congr
  intro t
  rw [integral_smul_measure, weights, ENNReal.toReal_ofReal (pow_nonneg hM.γ_nonneg _)]
  rfl

include hM in
theorem raw_reward_integrable : Integrable (fun x : RawObservation S A => x.2.1) (rawEvaluation M) := by
  letI := occ_prob M hM
  letI := hM.markov_πe
  letI := hM.bounded.markov_Rw
  letI := hM.bounded.markov_P
  letI := raw_eval_prob M hM
  have hs : ∀ᵐ x : RawObservation S A ∂rawEvaluation M, x.2.1 ∈ Set.Icc (0 : ℝ) M.Rmax := by
    unfold rawEvaluation
    apply (Measure.ae_compProd_iff (measurableSet_Icc.preimage (by fun_prop))).2
    refine Eventually.of_forall fun x => ?_
    change ∀ᵐ b : ℝ × S ∂(M.Rw ×ₖ M.P) x, b.1 ∈ Set.Icc (0 : ℝ) M.Rmax
    apply (ae_map_iff measurable_fst.aemeasurable measurableSet_Icc).1
    change ∀ᵐ r ∂(M.Rw ×ₖ M.P).fst x, r ∈ Set.Icc (0 : ℝ) M.Rmax
    rw [Kernel.fst_prod]
    exact hM.bounded.reward_mem x
  have hm : Measurable (fun x : RawObservation S A => x.2.1) := by fun_prop
  apply (integrable_const M.Rmax).mono' hm.aestronglyMeasurable
  filter_upwards [hs] with x hx
  exact (Real.norm_of_nonneg hx.1).trans_le hx.2

include hM in
theorem raw_reward_eval : (∫ x : RawObservation S A, x.2.1 ∂rawEvaluation M) =
    ∫ y, M.meanReward y ∂(M.occ ⊗ₘ M.πe) := by
  letI := occ_prob M hM
  letI := hM.markov_πe
  letI := hM.bounded.markov_Rw
  letI := hM.bounded.markov_P
  unfold rawEvaluation
  rw [Measure.integral_compProd (raw_reward_integrable M hM)]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  change (∫ o : ℝ × S, o.1 ∂(M.Rw ×ₖ M.P) x) = ∫ r, r ∂M.Rw x
  have hmap : ((M.Rw ×ₖ M.P) x).map Prod.fst = M.Rw x := by
    rw [← Kernel.fst_apply, Kernel.fst_prod]
  rw [← hmap]
  exact (integral_map measurable_fst.aemeasurable measurable_id.aestronglyMeasurable).symm

include hM in
theorem weighted_reward :
    Integrable (fun o : Observation S A => M.w o.1 * M.η o.1 o.2.1 * o.2.2.1) M.obsLaw ∧
    M.ρ = ∫ o, M.w o.1 * M.η o.1 o.2.1 * o.2.2.1 ∂M.obsLaw := by
  let G : Observation S A → ℝ := fun o => o.2.2.1
  have hG : Measurable G := by unfold G; fun_prop
  have hi : Integrable (G ∘ regroup) (rawEvaluation M) := raw_reward_integrable M hM
  obtain ⟨hI,hEq⟩ := integral_weighted_observation M hM hG hi
  exact ⟨hI, (value_occ_integral M hM).trans ((raw_reward_eval M hM).symm.trans hEq.symm)⟩

end OffPolicyDRL.CrossFit.Occupancy
end RewardIdentityPacket

section BellmanPacket
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace OffPolicyDRL.CrossFit.Occupancy

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] [MeasurableSpace.CountablyGenerated A]
variable (M : Model S A) (hM : M.Standing)

noncomputable def returnTerm (t : ℕ) (x : S × A) : ℝ :=
  M.γ ^ t * ∫ y, M.meanReward y ∂(M.stepKernelPow M.πe t x)

include hM in
theorem returnTerm_meas (k : ℕ) : Measurable (returnTerm M k) := by
  letI := step_markov M hM k
  exact measurable_const.mul ((mean_measurable M hM).stronglyMeasurable.integral_kernel
    (κ := M.stepKernelPow M.πe k)).measurable

include hM in
theorem returnTerm_bound (k : ℕ) (x : S × A) : ‖returnTerm M k x‖ ≤ M.γ ^ k * M.Rmax := by
  letI := step_markov M hM k
  unfold returnTerm
  rw [norm_mul, Real.norm_of_nonneg (pow_nonneg hM.γ_nonneg _)]
  exact mul_le_mul_of_nonneg_left
    (norm_integ_bounded (Eventually.of_forall (mean_norm_le M hM))) (pow_nonneg hM.γ_nonneg _)

include hM in
theorem discounted_return_integral (μ : Measure (S × A)) [IsProbabilityMeasure μ] :
    (∫ x, M.q x ∂μ) = ∑' k, ∫ x, returnTerm M k x ∂μ := by
  change (∫ x, ∑' k, returnTerm M k x ∂μ) = _
  symm
  apply integral_tsum_of_summable_integral_norm
  · intro k
    exact integ_bounded (returnTerm_meas M hM k) (returnTerm_bound M hM k)
  · apply Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
    · intro k
      exact (le_abs_self _).trans (norm_integ_bounded
        (Eventually.of_forall fun x => by simpa only [Real.norm_of_nonneg (norm_nonneg _)] using returnTerm_bound M hM k x))
    · exact (summable_geometric_of_lt_one hM.γ_nonneg hM.γ_lt_one).mul_right M.Rmax

theorem step_pow_right (k : ℕ) :
    M.stepKernelPow M.πe (k+1) = M.stepKernelPow M.πe k ∘ₖ M.stepKernel M.πe := by
  induction k with
  | zero => simp [MDP.stepKernelPow]
  | succ k ih =>
    calc
      _ = M.stepKernel M.πe ∘ₖ M.stepKernelPow M.πe (k+1) := rfl
      _ = M.stepKernel M.πe ∘ₖ (M.stepKernelPow M.πe k ∘ₖ M.stepKernel M.πe) := by rw [ih]
      _ = _ := (Kernel.comp_assoc _ _ _).symm

include hM in
theorem q_bellman_step (x : S × A) :
    M.q x = M.meanReward x + M.γ * ∫ y, M.q y ∂M.stepKernel M.πe x := by
  letI := hM.markov_πe
  letI := hM.bounded.markov_P
  letI : IsMarkovKernel (M.stepKernel M.πe) := by unfold MDP.stepKernel; infer_instance
  have hsum : Summable (fun k => returnTerm M k x) :=
    (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => returnTerm_bound M hM k x)
      ((summable_geometric_of_lt_one hM.γ_nonneg hM.γ_lt_one).mul_right M.Rmax)).of_norm
  let K := M.stepKernel M.πe
  have hzero : returnTerm M 0 x = M.meanReward x := by
    unfold returnTerm
    rw [pow_zero, one_mul, MDP.stepKernelPow, Kernel.id_apply]
    exact integral_dirac' _ _ (mean_measurable M hM).stronglyMeasurable
  have htail (k : ℕ) :
      returnTerm M (k+1) x = M.γ * (∫ y, returnTerm M k y ∂K x) := by
    letI := step_markov M hM (k+1)
    letI := step_markov M hM k
    let κ := M.stepKernelPow M.πe k
    have heq : M.stepKernelPow M.πe (k+1) = κ ∘ₖ K := step_pow_right M k
    have hi : Integrable M.toMDP.meanReward (M.stepKernelPow M.πe (k+1) x) :=
      integ_bounded (mean_measurable M hM) (mean_norm_le M hM)
    rw [heq] at hi
    have hc : (∫ z, M.meanReward z ∂((κ ∘ₖ K) x)) =
        ∫ y, (∫ z, M.meanReward z ∂κ y) ∂K x :=
      Kernel.integral_comp hi
    have hs : (∫ y, returnTerm M k y ∂K x) =
        M.γ ^ k * (∫ y, (∫ z, M.meanReward z ∂κ y) ∂K x) :=
      integral_const_mul (M.γ ^ k) _
    change M.γ ^ (k+1) * (∫ z, M.meanReward z ∂(M.stepKernelPow M.πe (k+1) x)) = _
    rw [heq, hc, hs, pow_succ]
    ring
  calc
    M.q x = returnTerm M 0 x + ∑' k, returnTerm M (k+1) x := tsum_eq_zero_add' ((summable_nat_add_iff 1).mpr hsum)
    _ = M.meanReward x + ∑' k, M.γ * (∫ y, returnTerm M k y ∂K x) := by
      simp only [hzero, htail]
    _ = _ := by rw [tsum_mul_left, ← discounted_return_integral M hM (K x)]


include hM in
theorem initial_value_formula : (1-M.γ) * (∫ s, M.v s ∂M.ν0e) = M.ρ := by
  letI := hM.markov_πe
  letI := hM.prob_ν0e
  let μ := M.ν0e ⊗ₘ M.πe
  have hmeas : Measurable M.q := by
    change Measurable (fun x => ∑' k, returnTerm M k x)
    exact Measurable.tsum (returnTerm_meas M hM)
  have hbound : ∀ x, ‖M.q x‖ ≤ ∑' k : ℕ, M.γ^k * M.Rmax := by
    intro x
    change ‖∑' k, returnTerm M k x‖ ≤ _
    have h := (summable_geometric_of_lt_one hM.γ_nonneg hM.γ_lt_one).mul_right M.Rmax
    have hs := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => returnTerm_bound M hM k x) h
    exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum (fun k => returnTerm_bound M hM k x) h)
  have hq : Integrable M.q μ := integ_bounded hmeas hbound
  have he : (∫ x, M.q x ∂μ) = ∫ s, M.v s ∂M.ν0e := Measure.integral_compProd hq
  rw [← he, discounted_return_integral M hM μ, value_series M hM]
  congr 1
  apply tsum_congr
  intro k
  unfold returnTerm discountedTerms
  rw [integral_const_mul]
  congr 1
  letI := step_markov M hM k
  letI := stateAction_prob M hM k
  have hi : Integrable M.toMDP.meanReward (stateAction M k) :=
    integ_bounded (mean_measurable M hM) (mean_norm_le M hM)
  have heq : stateAction M k = (M.stepKernelPow M.πe k ∘ₖ Kernel.const Unit μ) () :=
    Measure.comp_eq_comp_const_apply
  rw [heq] at hi ⊢
  exact (Kernel.integral_comp hi).symm

end OffPolicyDRL.CrossFit.Occupancy
end BellmanPacket

section BiasCorePacket
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace OffPolicyDRL.CrossFit.Occupancy

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
variable [MeasurableSpace.CountablyGenerated A]
variable (M : Model S A) (hM : M.Standing)

noncomputable def returnBound : ℝ := ∑' k : ℕ, M.γ ^ k * M.Rmax

include hM in
theorem q_bounds : Measurable M.q ∧ ∀ x, ‖M.q x‖ ≤ returnBound M := by
  refine ⟨Measurable.tsum (returnTerm_meas M hM), ?_⟩
  intro x
  change ‖∑' k, returnTerm M k x‖ ≤ returnBound M
  have h := (summable_geometric_of_lt_one hM.γ_nonneg hM.γ_lt_one).mul_right M.Rmax
  have hs := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => returnTerm_bound M hM k x) h
  exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum (fun k => returnTerm_bound M hM k x) h)

include hM in
theorem v_bounds : Measurable M.v ∧ ∀ s, ‖M.v s‖ ≤ returnBound M := by
  letI := hM.markov_πe
  have hq := q_bounds M hM
  refine ⟨hq.1.stronglyMeasurable.integral_kernel_prod_right' (κ := M.πe) |>.measurable, ?_⟩
  intro s
  change ‖∫ a, M.q (s, a) ∂M.πe s‖ ≤ returnBound M
  exact norm_integ_bounded (Eventually.of_forall fun a => hq.2 (s, a))

include hM in
theorem step_expectation (x : S × A) :
    (∫ y, M.q y ∂M.stepKernel M.πe x) = ∫ s, M.v s ∂M.P x := by
  letI := hM.markov_πe
  letI := hM.bounded.markov_P
  let K : Kernel S (S × A) := Kernel.id ×ₖ M.πe
  have hq := q_bounds M hM
  have hI : Integrable M.q ((K ∘ₖ M.P) x) := integ_bounded hq.1 hq.2
  change (∫ y, M.q y ∂(K ∘ₖ M.P) x) = _
  rw [Kernel.integral_comp hI]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  change (∫ y : S × A, M.q y ∂(Kernel.id ×ₖ M.πe) s) = M.v s
  rw [Kernel.prod_apply, Kernel.id_apply]
  have hi : Integrable M.q ((Measure.dirac s).prod (M.πe s)) := integ_bounded hq.1 hq.2
  rw [integral_prod M.q hi]
  exact integral_dirac' _ _
    (hq.1.stronglyMeasurable.integral_prod_right' (ν := M.πe s))

noncomputable def bellmanResidual (x : S × A) (z : ℝ × S) : ℝ :=
  z.1 + M.γ * M.v z.2 - M.q x

include hM in
theorem reward_range_on_row (x : S × A) :
    ∀ᵐ z : ℝ × S ∂(M.Rw ×ₖ M.P) x, z.1 ∈ Set.Icc (0 : ℝ) M.Rmax := by
  letI := hM.bounded.markov_Rw
  letI := hM.bounded.markov_P
  apply (ae_map_iff measurable_fst.aemeasurable measurableSet_Icc).1
  change ∀ᵐ r ∂(M.Rw ×ₖ M.P).fst x, r ∈ Set.Icc (0 : ℝ) M.Rmax
  rw [Kernel.fst_prod]
  exact hM.bounded.reward_mem x

include hM in
theorem reward_integrable_on_row (x : S × A) :
    Integrable (Prod.fst : ℝ × S → ℝ) ((M.Rw ×ₖ M.P) x) := by
  letI := hM.bounded.markov_Rw
  letI := hM.bounded.markov_P
  apply (integrable_const M.Rmax).mono' measurable_fst.aestronglyMeasurable
  filter_upwards [reward_range_on_row M hM x] with z hz
  exact (Real.norm_of_nonneg hz.1).trans_le hz.2

include hM in
theorem bellman_residual_zero (x : S × A) :
    (∫ z, bellmanResidual M x z ∂(M.Rw ×ₖ M.P) x) = 0 := by
  letI := hM.bounded.markov_Rw
  letI := hM.bounded.markov_P
  let μ := (M.Rw ×ₖ M.P) x
  have hR : Integrable (Prod.fst : ℝ × S → ℝ) μ := reward_integrable_on_row M hM x
  have hvb := v_bounds M hM
  have hV : Integrable (fun z : ℝ × S => M.v z.2) μ :=
    integ_bounded (hvb.1.comp measurable_snd) (fun z => hvb.2 z.2)
  have hmapR : μ.map Prod.fst = M.Rw x := by
    rw [← Kernel.fst_apply, Kernel.fst_prod]
  have hmapV : μ.map Prod.snd = M.P x := by
    rw [← Kernel.snd_apply, Kernel.snd_prod]
  have hmean : (∫ z : ℝ × S, z.1 ∂μ) = M.meanReward x := by
    conv_rhs => change (∫ r, r ∂M.Rw x); rw [← hmapR]
    exact (integral_map measurable_fst.aemeasurable measurable_id.aestronglyMeasurable).symm
  have hnext : (∫ z : ℝ × S, M.v z.2 ∂μ) = ∫ s, M.v s ∂M.P x := by
    conv_rhs => rw [← hmapV]
    exact (integral_map measurable_snd.aemeasurable hvb.1.aestronglyMeasurable).symm
  have hconst : (∫ _ : ℝ × S, M.q x ∂μ) = M.q x := by simp [measureReal_def]
  have hb := q_bellman_step M hM x
  rw [step_expectation M hM] at hb
  change (∫ z : ℝ × S, z.1 + M.γ * M.v z.2 - M.q x ∂μ) = 0
  have hsum : Integrable (fun z : ℝ × S => z.1 + M.γ * M.v z.2) μ :=
    hR.add (hV.const_mul M.γ)
  rw [integral_sub hsum (integrable_const (M.q x)),
    integral_add hR (hV.const_mul M.γ), integral_const_mul, hmean, hnext, hconst]
  exact sub_eq_zero.mpr hb.symm

/-- Keep the observation-state law and change only the action policy. -/
noncomputable def rawActionPolicy : Measure (RawObservation S A) :=
  (M.ν0b ⊗ₘ M.πe) ⊗ₘ (M.Rw ×ₖ M.P)

include hM in
theorem action_only_change (G : Observation S A → ℝ) (hG : Measurable G)
    (hInt : Integrable (G ∘ regroup) (rawActionPolicy M)) :
    Integrable (fun o => M.η o.1 o.2.1 * G o) M.obsLaw ∧
      (∫ o, M.η o.1 o.2.1 * G o ∂M.obsLaw) =
        ∫ x, (G ∘ regroup) x ∂rawActionPolicy M := by
  letI := hM.prob_ν0b
  letI := hM.markov_πb
  letI := hM.markov_πe
  letI := hM.bounded.markov_Rw
  letI := hM.bounded.markov_P
  letI : IsProbabilityMeasure (rawBehavior M) := by unfold rawBehavior; infer_instance
  letI : IsProbabilityMeasure (rawActionPolicy M) := by unfold rawActionPolicy; infer_instance
  let d := Kernel.rnDeriv M.πe M.πb
  have hd : Measurable (fun x : S × A => d x.1 x.2) := Kernel.measurable_rnDeriv _ _
  have hpol : M.πb.withDensity d = M.πe :=
    Kernel.ext fun s => Kernel.withDensity_rnDeriv_eq (hM.policy_ac s)
  have hSA : (M.ν0b ⊗ₘ M.πb).withDensity (fun x => d x.1 x.2) = M.ν0b ⊗ₘ M.πe := by
    rw [← Measure.compProd_withDensity hd, hpol]
  have hraw : (rawBehavior M).withDensity (fun x => d x.1.1 x.1.2) = rawActionPolicy M := by
    unfold rawBehavior rawActionPolicy
    exact density_compProd_fst (M.ν0b ⊗ₘ M.πe) (M.ν0b ⊗ₘ M.πb)
      (M.Rw ×ₖ M.P) (fun x : S × A => d x.1 x.2) hd hSA
  have hreg : Measurable (regroup : RawObservation S A → Observation S A) := by unfold regroup; fun_prop
  let F : Observation S A → ℝ := fun o => M.η o.1 o.2.1 * G o
  have hsa : Measurable (fun o : Observation S A => (o.1, o.2.1)) := by fun_prop
  have hF : Measurable F := (hd.ennreal_toReal.comp hsa).mul hG
  have hf : F ∘ regroup = fun x => (d x.1.1 x.1.2).toReal * (G ∘ regroup) x := rfl
  obtain ⟨hi, he⟩ := integral_of_density (rawBehavior M) (rawActionPolicy M)
    (hd.comp (measurable_fst : Measurable (Prod.fst : RawObservation S A → S × A))) hraw hInt
  change Integrable F ((rawBehavior M).map regroup) ∧
    (∫ o, F o ∂(rawBehavior M).map regroup) = _
  refine ⟨(integrable_map_measure hF.aestronglyMeasurable hreg.aemeasurable).2 ?_, ?_⟩
  · rw [hf]; exact hi
  · rw [integral_map hreg.aemeasurable hF.aestronglyMeasurable]
    change (∫ x, (F ∘ regroup) x ∂rawBehavior M) = _
    rw [hf]
    exact he

include hM in
theorem true_q_score (w' : S → ℝ) (hw : Measurable w')
    (hwb : ∃ C : ℝ, ∀ s, |w' s| ≤ C) :
    (∫ o, M.ψ w' M.q o ∂M.obsLaw) = (1 - M.γ) * (∫ s, M.v s ∂M.ν0e) := by
  letI := hM.prob_ν0b
  letI := hM.markov_πb
  letI := hM.markov_πe
  letI := hM.bounded.markov_Rw
  letI := hM.bounded.markov_P
  letI : IsProbabilityMeasure M.obsLaw := by
    unfold Model.obsLaw
    exact Measure.isProbabilityMeasure_map (by fun_prop)
  letI : IsProbabilityMeasure (rawActionPolicy M) := by unfold rawActionPolicy; infer_instance
  obtain ⟨C, hC⟩ := hwb
  have hqb := q_bounds M hM
  have hvb := v_bounds M hM
  let G : Observation S A → ℝ := fun o => w' o.1 * bellmanResidual M (o.1, o.2.1) (o.2.2.1, o.2.2.2)
  have hmSA : Measurable (fun o : Observation S A => (o.1, o.2.1)) := by fun_prop
  have hmR : Measurable (fun o : Observation S A => o.2.2.1) := by fun_prop
  have hmS : Measurable (fun o : Observation S A => o.2.2.2) := by fun_prop
  have hG : Measurable G := (hw.comp measurable_fst).mul
    ((hmR.add (measurable_const.mul (hvb.1.comp hmS))).sub (hqb.1.comp hmSA))
  have hreg : Measurable (regroup : RawObservation S A → Observation S A) := by unfold regroup; fun_prop
  have reward_ae : ∀ᵐ x : RawObservation S A ∂rawActionPolicy M, x.2.1 ∈ Set.Icc (0 : ℝ) M.Rmax := by
    unfold rawActionPolicy
    exact (Measure.ae_compProd_iff (measurableSet_Icc.preimage (by fun_prop))).2
      (Eventually.of_forall (reward_range_on_row M hM))
  have hi : Integrable (G ∘ regroup) (rawActionPolicy M) := by
    apply (integrable_const (|C| * (M.Rmax + ‖M.γ‖ * returnBound M + returnBound M))).mono'
      (hG.comp hreg).aestronglyMeasurable
    filter_upwards [reward_ae] with x hr
    change ‖w' x.1.1 * bellmanResidual M x.1 x.2‖ ≤ _
    rw [norm_mul]
    refine mul_le_mul ((hC x.1.1).trans (le_abs_self C)) ?_ (norm_nonneg _) (abs_nonneg C)
    unfold bellmanResidual
    calc
      _ ≤ ‖x.2.1 + M.γ * M.v x.2.2‖ + ‖M.q x.1‖ := norm_sub_le _ _
      _ ≤ (‖x.2.1‖ + ‖M.γ * M.v x.2.2‖) + ‖M.q x.1‖ := add_le_add (norm_add_le _ _) le_rfl
      _ ≤ _ := by
        rw [Real.norm_of_nonneg hr.1, norm_mul]
        exact add_le_add (add_le_add hr.2 (mul_le_mul_of_nonneg_left (hvb.2 _) (norm_nonneg _))) (hqb.2 _)
  have hexpect : (∫ x, (G ∘ regroup) x ∂rawActionPolicy M) = 0 := by
    have hf := Measure.integral_compProd hi
    change (∫ x, (G ∘ regroup) x ∂rawActionPolicy M) = _ at hf
    rw [hf]
    calc
      _ = ∫ _ : S × A, (0 : ℝ) ∂(M.ν0b ⊗ₘ M.πe) := by
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        change (∫ z, w' x.1 * bellmanResidual M x z ∂(M.Rw ×ₖ M.P) x) = 0
        rw [integral_const_mul, bellman_residual_zero M hM x, mul_zero]
      _ = _ := integral_zero _ _
  obtain ⟨hW, hEq⟩ := action_only_change M hM G hG hi
  let I := (1 - M.γ) * (∫ s, M.v s ∂M.ν0e)
  have hsplit : M.ψ w' M.q = fun o => I + M.η o.1 o.2.1 * G o := by
    funext o
    unfold Model.ψ G I bellmanResidual
    have hv : M.vOf' M.q = M.v := rfl
    rw [hv]
    ring
  rw [hsplit, integral_add (integrable_const I) hW, hEq, hexpect, add_zero]
  simp [I, measureReal_def]

end OffPolicyDRL.CrossFit.Occupancy
end BiasCorePacket

section BalanceMomentPacket
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace OffPolicyDRL.CrossFit.Occupancy

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
variable [MeasurableSpace.CountablyGenerated A]
variable (M : Model S A) (hM : M.Standing)

include hM in
theorem integral_weighted_next {f : S → ℝ} {B : ℝ} (hf : Measurable f) (hb : ∀ s, ‖f s‖ ≤ B) :
    Integrable (fun o : Observation S A => M.w o.1 * M.η o.1 o.2.1 * f o.2.2.2) M.obsLaw ∧
    (∫ o, M.w o.1 * M.η o.1 o.2.1 * f o.2.2.2 ∂M.obsLaw) =
      ∫ s, f s ∂(M.P ∘ₘ (M.occ ⊗ₘ M.πe)) := by
  letI := raw_eval_prob M hM
  let G : Observation S A → ℝ := fun o => f o.2.2.2
  have hG : Measurable G := hf.comp (by fun_prop)
  have hmf : Measurable (fun x : RawObservation S A => f x.2.2) := hf.comp (by fun_prop)
  have hInt : Integrable (G ∘ regroup) (rawEvaluation M) :=
    integ_bounded hmf fun x => hb x.2.2
  obtain ⟨h₁, h₂⟩ := integral_weighted_observation M hM hG hInt
  refine ⟨h₁, h₂.trans ?_⟩
  change (∫ x, f x.2.2 ∂rawEvaluation M) = _
  rw [← integral_map (by fun_prop : Measurable (fun x : RawObservation S A => x.2.2)).aemeasurable
    hf.aestronglyMeasurable, rawEvaluation_next M hM]

omit [MeasurableSpace.CountablyGenerated A] in
include hM in
theorem occ_integral_balance {f : S → ℝ} {B : ℝ} (hf : Measurable f) (hb : ∀ s, ‖f s‖ ≤ B) :
    (∫ s, f s ∂M.occ) = (1-M.γ) * (∫ s, f s ∂M.ν0e) +
      M.γ * (∫ s, f s ∂(M.P ∘ₘ (M.occ ⊗ₘ M.πe))) := by
  letI := hM.prob_ν0e
  letI := occ_prob M hM
  letI := hM.markov_πe
  letI := hM.bounded.markov_P
  have h0 := (integ_bounded (μ := M.ν0e) hf hb).smul_measure (c := scale M) ENNReal.ofReal_ne_top
  have h1 := (integ_bounded (μ := M.P ∘ₘ (M.occ ⊗ₘ M.πe)) hf hb).smul_measure
    (c := ENNReal.ofReal M.γ) ENNReal.ofReal_ne_top
  have he := congrArg (fun μ : Measure S => ∫ s, f s ∂μ) (occ_balance M hM)
  rw [integral_add_measure h0 h1, integral_smul_measure, integral_smul_measure] at he
  simpa [scale, smul_eq_mul, ENNReal.toReal_ofReal hM.γ_nonneg,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hM.γ_lt_one.le)] using he

include hM in
theorem discounted_moment (f : S → ℝ) (hf : Measurable f) (hfb : ∃ C : ℝ, ∀ s, |f s| ≤ C) :
    M.Lfun M.w f = 0 := by
  obtain ⟨C, hC⟩ := hfb
  have hb : ∀ s, ‖f s‖ ≤ C := fun s => by simpa only [Real.norm_eq_abs] using hC s
  letI := occ_prob M hM
  have hnext := integral_weighted_next M hM hf hb
  have hstate := integral_weighted_state M hM hf (integ_bounded hf hb)
  have hsplit : (∫ o, (M.γ * M.w o.1 * M.η o.1 o.2.1 * f o.2.2.2 - M.w o.1 * f o.1) ∂M.obsLaw) =
      M.γ * (∫ o, M.w o.1 * M.η o.1 o.2.1 * f o.2.2.2 ∂M.obsLaw) -
      (∫ o, M.w o.1 * f o.1 ∂M.obsLaw) := by
    rw [← integral_const_mul]
    calc
      _ = ∫ o, (M.γ * (M.w o.1 * M.η o.1 o.2.1 * f o.2.2.2) - M.w o.1 * f o.1) ∂M.obsLaw :=
        integral_congr_ae (Eventually.of_forall fun _ => by ring)
      _ = _ := integral_sub (hnext.1.const_mul M.γ) hstate.1
  rw [Model.Lfun, hsplit, hnext.2, hstate.2, occ_integral_balance M hM hf hb]
  ring

end OffPolicyDRL.CrossFit.Occupancy
end BalanceMomentPacket

section WeightScorePacket
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace OffPolicyDRL.CrossFit.Occupancy

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
variable [MeasurableSpace.CountablyGenerated A]
variable (M : Model S A) (hM : M.Standing)

include hM in
theorem eval_bounded {q' : S × A → ℝ} {C : ℝ} (hq : Measurable q') (hb : ∀ x, ‖q' x‖ ≤ C) :
    Measurable (M.vOf' q') ∧ ∀ s, ‖M.vOf' q' s‖ ≤ C := by
  letI := hM.markov_πe
  refine ⟨(hq.stronglyMeasurable.integral_kernel_prod_right' (κ := M.πe)).measurable, ?_⟩
  intro s
  change ‖∫ a, q' (s,a) ∂M.πe s‖ ≤ C
  exact norm_integ_bounded (Eventually.of_forall fun a => hb (s,a))

include hM in
theorem integral_weighted_q {q' : S × A → ℝ} {C : ℝ} (hq : Measurable q') (hb : ∀ x, ‖q' x‖ ≤ C) :
    Integrable (fun o : Observation S A => M.w o.1 * M.η o.1 o.2.1 * q' (o.1,o.2.1)) M.obsLaw ∧
    (∫ o, M.w o.1 * M.η o.1 o.2.1 * q' (o.1,o.2.1) ∂M.obsLaw) =
      ∫ s, M.vOf' q' s ∂M.occ := by
  letI := raw_eval_prob M hM
  letI := occ_prob M hM
  letI := hM.markov_πe
  letI := hM.bounded.markov_Rw
  letI := hM.bounded.markov_P
  let G : Observation S A → ℝ := fun o => q' (o.1,o.2.1)
  have hm : Measurable (fun o : Observation S A => (o.1,o.2.1)) := by fun_prop
  have hG : Measurable G := hq.comp hm
  have hi : Integrable (G ∘ regroup) (rawEvaluation M) :=
    integ_bounded (hq.comp (measurable_fst : Measurable (Prod.fst : RawObservation S A → S × A)))
      (fun x => hb x.1)
  obtain ⟨h1,h2⟩ := integral_weighted_observation M hM hG hi
  refine ⟨h1, h2.trans ?_⟩
  have mapfst : (rawEvaluation M).map Prod.fst = M.occ ⊗ₘ M.πe := by
    exact Measure.fst_compProd (M.occ ⊗ₘ M.πe) (M.Rw ×ₖ M.P)
  have hF : Measurable (Prod.fst : RawObservation S A → S × A) := measurable_fst
  calc
    _ = ∫ x, q' x ∂((rawEvaluation M).map Prod.fst) :=
      (integral_map hF.aemeasurable hq.aestronglyMeasurable).symm
    _ = _ := by
      rw [mapfst, Measure.integral_compProd (integ_bounded hq hb)]
      rfl

include hM in
theorem right_weight_score (q' : S × A → ℝ) (hq' : Measurable q')
    (hq'b : ∃ C : ℝ, ∀ x, |q' x| ≤ C) : ∫ o, M.ψ M.w q' o ∂M.obsLaw = M.ρ := by
  obtain ⟨C,hC⟩ := hq'b
  have hb : ∀ x, ‖q' x‖ ≤ C := fun x => by simpa only [Real.norm_eq_abs] using hC x
  letI := hM.prob_ν0b
  letI := hM.markov_πb
  letI := hM.bounded.markov_Rw
  letI := hM.bounded.markov_P
  letI : IsProbabilityMeasure M.obsLaw := by
    unfold Model.obsLaw
    exact Measure.isProbabilityMeasure_map (by fun_prop)
  let F := M.vOf' q'
  obtain ⟨hF,hFb⟩ := eval_bounded M hM hq' hb
  have hnext := integral_weighted_next M hM hF hFb
  have hq := integral_weighted_q M hM hq' hb
  have hr := weighted_reward M hM
  let I := (1-M.γ) * ∫ s, F s ∂M.ν0e
  let R : Observation S A → ℝ := fun o => M.w o.1 * M.η o.1 o.2.1 * o.2.2.1
  let V : Observation S A → ℝ := fun o => M.w o.1 * M.η o.1 o.2.1 * F o.2.2.2
  let Q : Observation S A → ℝ := fun o => M.w o.1 * M.η o.1 o.2.1 * q' (o.1,o.2.1)
  have hbalance := occ_integral_balance M hM hF hFb
  calc
    _ = ∫ o, I + (R o + M.γ * V o - Q o) ∂M.obsLaw :=
      integral_congr_ae (Eventually.of_forall fun o => by unfold Model.ψ I R V Q F; ring)
    _ = I + ((∫ o, R o ∂M.obsLaw) + M.γ * (∫ o, V o ∂M.obsLaw) - (∫ o, Q o ∂M.obsLaw)) := by
      have hR : Integrable R M.obsLaw := hr.1
      have hV : Integrable (fun o => M.γ * V o) M.obsLaw := hnext.1.const_mul M.γ
      have hQ : Integrable Q M.obsLaw := hq.1
      have ha := integral_add (integrable_const (μ := M.obsLaw) I) ((hR.add hV).sub hQ)
      have hs := integral_sub' (hR.add hV) hQ
      have ht := integral_add' hR hV
      change (∫ o, I + (R o + M.γ * V o - Q o) ∂M.obsLaw) = _ at ha
      have hScale : (∫ o, M.γ * V o ∂M.obsLaw) = M.γ * (∫ o, V o ∂M.obsLaw) :=
        integral_const_mul M.γ V
      have hInit : (∫ _ : Observation S A, I ∂M.obsLaw) = I := by
        simp [measureReal_def]
      rw [ha, hs, ht, hInit, hScale]
    _ = _ := by
      unfold I R V Q
      rw [← hr.2, hnext.2, hq.2, hbalance]
      ring

end OffPolicyDRL.CrossFit.Occupancy
end WeightScorePacket

section VarianceSupportPacket
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace OffPolicyDRL.CrossFit.MixedBiasSupport

private theorem integ_bounded {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {f : X → ℝ} {C : ℝ}
    (hf : Measurable f) (hC : ∀ x, ‖f x‖ ≤ C) : Integrable f μ :=
  (integrable_const C).mono' hf.aestronglyMeasurable (Eventually.of_forall hC)

private theorem norm_integ_bounded {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {f : X → ℝ} {C : ℝ}
    (hC : ∀ᵐ x ∂μ, ‖f x‖ ≤ C) : ‖∫ x, f x ∂μ‖ ≤ C := by
  simpa [Measure.real] using norm_integral_le_of_norm_le_const hC

private theorem step_markov {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : Model S A) (hM : M.Standing) (k : ℕ) :
    IsMarkovKernel (M.toMDP.stepKernelPow M.πe k) := by
  letI : IsMarkovKernel M.πe := hM.markov_πe
  letI : IsMarkovKernel M.P := hM.bounded.markov_P
  induction k with
  | zero =>
    rw [MDP.stepKernelPow]
    infer_instance
  | succ k ih =>
    letI := ih
    rw [MDP.stepKernelPow, MDP.stepKernel]
    infer_instance

private theorem mean_measurable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : Model S A) (hM : M.Standing) : Measurable M.toMDP.meanReward := by
  letI : IsMarkovKernel M.Rw := hM.bounded.markov_Rw
  exact (stronglyMeasurable_id.integral_kernel (κ := M.Rw)).measurable

private theorem mean_norm_le {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : Model S A) (hM : M.Standing) (x : S × A) :
    ‖M.toMDP.meanReward x‖ ≤ M.Rmax := by
  letI : IsMarkovKernel M.Rw := hM.bounded.markov_Rw
  apply norm_integ_bounded (μ := M.Rw x)
  have hm : ∀ᵐ r ∂M.Rw x, r ∈ Set.Icc (0 : ℝ) M.Rmax := hM.bounded.reward_mem x
  filter_upwards [hm] with r hr
  rw [Real.norm_eq_abs, abs_of_nonneg hr.1]
  exact hr.2

private theorem q_measurable_bounded {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : Model S A) (hM : M.Standing) :
    Measurable M.q ∧ ∃ B : ℝ, ∀ x, ‖M.q x‖ ≤ B := by
  let K (k : ℕ) := M.toMDP.stepKernelPow M.πe k
  let F (k : ℕ) (x : S × A) := M.γ ^ k * ∫ y, M.toMDP.meanReward y ∂K k x
  let B (k : ℕ) := M.γ ^ k * M.Rmax
  have hFm (k : ℕ) : Measurable (F k) := by
    letI : IsMarkovKernel (K k) := step_markov M hM k
    exact measurable_const.mul
      ((mean_measurable M hM).stronglyMeasurable.integral_kernel (κ := K k)).measurable
  constructor
  · change Measurable (fun x => ∑' k, F k x)
    exact Measurable.tsum hFm
  · refine ⟨∑' k, B k, ?_⟩
    intro x
    have hF (k : ℕ) : ‖F k x‖ ≤ B k := by
      letI : IsMarkovKernel (K k) := step_markov M hM k
      have hm : ‖∫ y, M.toMDP.meanReward y ∂K k x‖ ≤ M.Rmax :=
        norm_integ_bounded (Eventually.of_forall (mean_norm_le M hM))
      dsimp only [F, B]
      rw [norm_mul, Real.norm_of_nonneg (pow_nonneg hM.γ_nonneg _)]
      exact mul_le_mul_of_nonneg_left hm (pow_nonneg hM.γ_nonneg _)
    have hB : Summable B :=
      (summable_geometric_of_lt_one hM.γ_nonneg hM.γ_lt_one).mul_right M.Rmax
    have hsum : Summable (fun k => ‖F k x‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hF hB
    change ‖∑' k, F k x‖ ≤ ∑' k, B k
    exact (norm_tsum_le_tsum_norm hsum).trans (hsum.tsum_le_tsum hF hB)

private theorem target_policy_domination {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [MeasurableSpace.CountablyGenerated A] (M : Model S A) (hM : M.Standing)
    (Cη : ℝ) (hη : ∀ᵐ x ∂(M.ν0b ⊗ₘ M.πb), M.η x.1 x.2 ≤ Cη) :
    M.ν0b ⊗ₘ M.πe ≤ ENNReal.ofReal Cη • (M.ν0b ⊗ₘ M.πb) := by
  letI : IsMarkovKernel M.πe := hM.markov_πe
  letI : IsMarkovKernel M.πb := hM.markov_πb
  letI : IsProbabilityMeasure M.ν0b := hM.prob_ν0b
  let d := Kernel.rnDeriv M.πe M.πb
  have hd : Measurable (fun p : S × A => d p.1 p.2) :=
    Kernel.measurable_rnDeriv M.πe M.πb
  have hdensity : M.πb.withDensity d = M.πe :=
    Kernel.ext (fun s => Kernel.withDensity_rnDeriv_eq (hM.policy_ac s))
  letI : IsMarkovKernel (M.πb.withDensity d) := hdensity ▸ hM.markov_πe
  have hne : ∀ᵐ x ∂(M.ν0b ⊗ₘ M.πb), d x.1 x.2 ≠ ∞ := by
    have hset : MeasurableSet {x : S × A | d x.1 x.2 ≠ ∞} :=
      (hd (measurableSet_singleton (∞ : ℝ≥0∞))).compl
    apply (Measure.ae_compProd_iff hset).2
    exact Eventually.of_forall fun s => Kernel.rnDeriv_ne_top M.πe M.πb (a := s)
  have hdom : ∀ᵐ x ∂(M.ν0b ⊗ₘ M.πb), d x.1 x.2 ≤ ENNReal.ofReal Cη := by
    filter_upwards [hne, hη] with x hx hbound
    rw [← ENNReal.ofReal_toReal hx]
    exact ENNReal.ofReal_le_ofReal hbound
  rw [← hdensity, Measure.compProd_withDensity hd, ← withDensity_const]
  exact withDensity_mono hdom

theorem accepted_jensen {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [MeasurableSpace.CountablyGenerated A] (M : Model S A) (hM : M.Standing)
    (CS' Cη : ℝ) (hCS' : 0 < CS') (hCη : 0 < Cη)
    (hS' : M.obsLaw.map (fun o => o.2.2.2) ≤ ENNReal.ofReal CS' • M.ν0b)
    (hη : ∀ᵐ x ∂(M.ν0b ⊗ₘ M.πb), M.η x.1 x.2 ≤ Cη)
    (qh : S × A → ℝ) (hqh : Measurable qh) (hqhb : ∃ C : ℝ, ∀ x, |qh x| ≤ C) :
    √(∫ o, (M.vOf' qh o.2.2.2 - M.v o.2.2.2) ^ 2 ∂M.obsLaw) ≤
      √(CS' * Cη) * M.normSA (fun x => qh x - M.q x) := by
  letI : IsMarkovKernel M.πe := hM.markov_πe
  letI : IsMarkovKernel M.πb := hM.markov_πb
  letI : IsProbabilityMeasure M.ν0b := hM.prob_ν0b
  let g (x : S × A) := qh x - M.q x
  let vdiff (s : S) := ∫ a, g (s, a) ∂M.πe s
  let next (o : S × A × ℝ × S) := o.2.2.2
  obtain ⟨hqm, B, hB⟩ := q_measurable_bounded M hM
  obtain ⟨C, hC⟩ := hqhb
  have hgm : Measurable g := hqh.sub hqm
  have hgn (x) : ‖g x‖ ≤ C + B := by
    exact (norm_sub_le _ _).trans (add_le_add (by simpa [Real.norm_eq_abs] using hC x) (hB x))
  have hsqn (x) : ‖g x ^ 2‖ ≤ (C + B) ^ 2 := by
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hgn x) _
  have hvd (s) : vdiff s = M.vOf' qh s - M.v s := by
    have hfirst : Integrable (fun a : A => qh (s,a)) (M.πe s) :=
      integ_bounded (hqh.comp measurable_prodMk_left)
        (fun a => by simpa [Real.norm_eq_abs] using hC (s,a))
    have hsecond : Integrable (fun a : A => M.q (s,a)) (M.πe s) :=
      integ_bounded (hqm.comp measurable_prodMk_left) (fun a => hB (s,a))
    exact integral_sub hfirst hsecond
  have hvdm : Measurable vdiff :=
    (hgm.stronglyMeasurable.integral_kernel_prod_right' (κ := M.πe)).measurable
  have hvdn (s) : ‖vdiff s‖ ≤ C + B :=
    norm_integ_bounded (Eventually.of_forall fun a => hgn (s,a))
  have hsvd : Integrable (fun s => vdiff s ^ 2) M.ν0b := by
    apply integ_bounded (hvdm.pow_const 2) (C := (C + B) ^ 2)
    intro s
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hvdn s) _
  have hse : Integrable (fun x => g x ^ 2) (M.ν0b ⊗ₘ M.πe) :=
    integ_bounded (hgm.pow_const 2) hsqn
  have hsb : Integrable (fun x => g x ^ 2) (M.ν0b ⊗ₘ M.πb) :=
    integ_bounded (hgm.pow_const 2) hsqn
  have hpoint (s) : vdiff s ^ 2 ≤ ∫ a, g (s,a) ^ 2 ∂M.πe s := by
    have hgs : Measurable (fun a => g (s,a)) := hgm.comp measurable_prodMk_left
    have hconv : ConvexOn ℝ Set.univ (fun x : ℝ => x ^ 2) :=
      (show Even (2 : ℕ) by decide).convexOn_pow
    exact hconv.map_integral_le (continuous_id.pow 2).continuousOn isClosed_univ
      (Eventually.of_forall fun _ => Set.mem_univ _)
      (integ_bounded hgs (fun a => hgn (s,a)))
      (integ_bounded (hgs.pow_const 2) (fun a => hsqn (s,a)))
  have hstep : (∫ s, vdiff s ^ 2 ∂M.ν0b) ≤ ∫ x, g x ^ 2 ∂(M.ν0b ⊗ₘ M.πe) := by
    rw [Measure.integral_compProd hse]
    exact integral_mono hsvd (hse.integral_compProd) hpoint
  have hηstep : (∫ x, g x ^ 2 ∂(M.ν0b ⊗ₘ M.πe)) ≤
      Cη * ∫ x, g x ^ 2 ∂(M.ν0b ⊗ₘ M.πb) := by
    have h := integral_mono_measure (target_policy_domination M hM Cη hη)
      (Eventually.of_forall fun x : S × A => sq_nonneg (g x))
      (hsb.smul_measure ENNReal.ofReal_ne_top)
    simpa [integral_smul_measure, ENNReal.toReal_ofReal hCη.le, smul_eq_mul] using h
  have hmnext : Measurable next := by fun_prop
  have hmap :
      (∫ o, vdiff (next o) ^ 2 ∂M.obsLaw) = ∫ s, vdiff s ^ 2 ∂(M.obsLaw.map next) :=
    (integral_map hmnext.aemeasurable (hvdm.pow_const 2).aestronglyMeasurable).symm
  have hCSstep : (∫ o, vdiff (next o) ^ 2 ∂M.obsLaw) ≤ CS' * ∫ s, vdiff s ^ 2 ∂M.ν0b := by
    rw [hmap]
    have h := integral_mono_measure hS'
      (Eventually.of_forall fun s => sq_nonneg (vdiff s))
      (hsvd.smul_measure ENNReal.ofReal_ne_top)
    simpa [integral_smul_measure, ENNReal.toReal_ofReal hCS'.le, smul_eq_mul] using h
  have hfin : (∫ o, vdiff (next o) ^ 2 ∂M.obsLaw) ≤
      (CS' * Cη) * ∫ x, g x ^ 2 ∂(M.ν0b ⊗ₘ M.πb) := by
    rw [mul_assoc]
    exact hCSstep.trans (mul_le_mul_of_nonneg_left (hstep.trans hηstep) hCS'.le)
  simp only [← hvd]
  change √(∫ o, vdiff (next o) ^ 2 ∂M.obsLaw) ≤
    √(CS' * Cη) * √(∫ x, g x ^ 2 ∂(M.ν0b ⊗ₘ M.πb))
  simpa only [Real.sqrt_mul (mul_nonneg hCS'.le hCη.le)] using Real.sqrt_le_sqrt hfin

private theorem q_interval {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : Model S A) (hM : M.Standing) (x : S × A) :
    0 ≤ M.q x ∧ M.q x ≤ M.Rmax / (1 - M.γ) := by
  let K (k : ℕ) := M.toMDP.stepKernelPow M.πe k
  let F (k : ℕ) := M.γ ^ k * ∫ y, M.toMDP.meanReward y ∂K k x
  let B (k : ℕ) := M.γ ^ k * M.Rmax
  have hmean (y : S × A) : 0 ≤ M.toMDP.meanReward y := by
    apply integral_nonneg_of_ae
    have hr : ∀ᵐ r ∂M.Rw y, r ∈ Set.Icc (0 : ℝ) M.Rmax := hM.bounded.reward_mem y
    exact hr.mono fun _ h => h.1
  have hF (k : ℕ) : ‖F k‖ ≤ B k := by
    letI : IsMarkovKernel (K k) := step_markov M hM k
    have hm : ‖∫ y, M.toMDP.meanReward y ∂K k x‖ ≤ M.Rmax :=
      norm_integ_bounded (Eventually.of_forall (mean_norm_le M hM))
    dsimp only [F, B]
    rw [norm_mul, Real.norm_of_nonneg (pow_nonneg hM.γ_nonneg _)]
    exact mul_le_mul_of_nonneg_left hm (pow_nonneg hM.γ_nonneg _)
  have hB : Summable B :=
    (summable_geometric_of_lt_one hM.γ_nonneg hM.γ_lt_one).mul_right M.Rmax
  have hsum : Summable (fun k => ‖F k‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hF hB
  have hlim : ∑' k, B k = M.Rmax / (1 - M.γ) := by
    dsimp only [B]
    rw [tsum_mul_right, tsum_geometric_of_lt_one hM.γ_nonneg hM.γ_lt_one, div_eq_mul_inv, mul_comm]
  change 0 ≤ (∑' k, F k) ∧ (∑' k, F k) ≤ _
  constructor
  · apply tsum_nonneg
    exact fun k => mul_nonneg (pow_nonneg hM.γ_nonneg _) (integral_nonneg hmean)
  · rw [← hlim]
    exact (le_abs_self _).trans <|
      (norm_tsum_le_tsum_norm hsum).trans (hsum.tsum_le_tsum hF hB)

private theorem eval_values {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : Model S A) (hM : M.Standing) (q' : S × A → ℝ) (hq' : Measurable q')
    {B : ℝ} (hB : ∀ x, 0 ≤ q' x ∧ q' x ≤ B) :
    Measurable (M.vOf' q') ∧ ∀ s, 0 ≤ M.vOf' q' s ∧ M.vOf' q' s ≤ B := by
  letI : IsMarkovKernel M.πe := hM.markov_πe
  refine ⟨(hq'.stronglyMeasurable.integral_kernel_prod_right' (κ := M.πe)).measurable, ?_⟩
  intro s
  change 0 ≤ (∫ a, q' (s,a) ∂M.πe s) ∧ (∫ a, q' (s,a) ∂M.πe s) ≤ B
  refine ⟨integral_nonneg (fun a => (hB (s,a)).1), ?_⟩
  have hnorm : ∀ a, ‖q' (s,a)‖ ≤ B := fun a =>
    by simpa [Real.norm_of_nonneg (hB (s,a)).1] using (hB (s,a)).2
  exact (le_abs_self _).trans (norm_integ_bounded (Eventually.of_forall hnorm))

private theorem obs_state_action {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : Model S A) (hM : M.Standing) :
    M.obsLaw.map (fun o => (o.1, o.2.1)) = M.ν0b ⊗ₘ M.πb := by
  letI : IsMarkovKernel M.πb := hM.markov_πb
  letI : IsMarkovKernel M.Rw := hM.bounded.markov_Rw
  letI : IsMarkovKernel M.P := hM.bounded.markov_P
  letI : IsProbabilityMeasure M.ν0b := hM.prob_ν0b
  unfold Model.obsLaw
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  exact Measure.fst_compProd (M.ν0b ⊗ₘ M.πb) (M.Rw ×ₖ M.P)

private theorem obs_state {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : Model S A) (hM : M.Standing) : M.obsLaw.map Prod.fst = M.ν0b := by
  letI : IsMarkovKernel M.πb := hM.markov_πb
  letI : IsProbabilityMeasure M.ν0b := hM.prob_ν0b
  calc
    M.obsLaw.map Prod.fst =
        (M.obsLaw.map (fun o => (o.1, o.2.1))).map Prod.fst := by
      rw [Measure.map_map (by fun_prop) (by fun_prop)]
      rfl
    _ = M.ν0b := by
      rw [obs_state_action M hM]
      exact Measure.fst_compProd M.ν0b M.πb

theorem obs_prob {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : Model S A) (hM : M.Standing) : IsProbabilityMeasure M.obsLaw := by
  letI : IsMarkovKernel M.πb := hM.markov_πb
  letI : IsMarkovKernel M.Rw := hM.bounded.markov_Rw
  letI : IsMarkovKernel M.P := hM.bounded.markov_P
  letI : IsProbabilityMeasure M.ν0b := hM.prob_ν0b
  unfold Model.obsLaw
  exact Measure.isProbabilityMeasure_map (by fun_prop)

theorem obs_reward {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : Model S A) (hM : M.Standing) :
    ∀ᵐ o ∂M.obsLaw, o.2.2.1 ∈ Set.Icc (0 : ℝ) M.Rmax := by
  letI : IsMarkovKernel M.πb := hM.markov_πb
  letI : IsMarkovKernel M.Rw := hM.bounded.markov_Rw
  letI : IsMarkovKernel M.P := hM.bounded.markov_P
  letI : IsProbabilityMeasure M.ν0b := hM.prob_ν0b
  let μ : Measure ((S × A) × ℝ × S) := (M.ν0b ⊗ₘ M.πb) ⊗ₘ (M.Rw ×ₖ M.P)
  let pack (p : (S × A) × ℝ × S) : S × A × ℝ × S := (p.1.1, p.1.2, p.2.1, p.2.2)
  have hp : Measurable pack := by dsimp only [pack]; fun_prop
  change ∀ᵐ o ∂μ.map pack, o.2.2.1 ∈ Set.Icc (0 : ℝ) M.Rmax
  apply (ae_map_iff hp.aemeasurable (measurableSet_Icc.preimage (by fun_prop))).2
  change ∀ᵐ p ∂(M.ν0b ⊗ₘ M.πb) ⊗ₘ (M.Rw ×ₖ M.P), p.2.1 ∈ Set.Icc (0 : ℝ) M.Rmax
  apply (Measure.ae_compProd_iff (measurableSet_Icc.preimage (by fun_prop))).2
  refine Eventually.of_forall fun x => ?_
  change ∀ᵐ b : ℝ × S ∂(M.Rw ×ₖ M.P) x, b.1 ∈ Set.Icc (0 : ℝ) M.Rmax
  apply (ae_map_iff measurable_fst.aemeasurable measurableSet_Icc).1
  change ∀ᵐ r ∂(M.Rw ×ₖ M.P).fst x, r ∈ Set.Icc (0 : ℝ) M.Rmax
  rw [Kernel.fst_prod]
  exact hM.bounded.reward_mem x

theorem square_add_integral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ x, (f x + g x) ^ 2 ∂μ) ≤
      (√(∫ x, f x ^ 2 ∂μ) + √(∫ x, g x ^ 2 ∂μ)) ^ 2 := by
  have hf₂ : Integrable (fun x => f x ^ 2) μ := hf.integrable_sq
  have hg₂ : Integrable (fun x => g x ^ 2) μ := hg.integrable_sq
  have hfg : Integrable (fun x => f x * g x) μ := hf.integrable_mul hg
  have hconj : Real.HolderConjugate (2 : ℝ) 2 := by
    rw [Real.holderConjugate_iff]
    norm_num
  have hholder := integral_mul_norm_le_Lp_mul_Lq hconj
    (show MemLp f (ENNReal.ofReal 2) μ by simpa using hf)
    (show MemLp g (ENNReal.ofReal 2) μ by simpa using hg)
  have hhalf : (1 / 2 : ℝ) = (2 : ℝ)⁻¹ := one_div _
  have hcross : (∫ x, f x * g x ∂μ) ≤
      √(∫ x, f x ^ 2 ∂μ) * √(∫ x, g x ^ 2 ∂μ) := by
    have hp : Integrable (fun x => ‖f x‖ * ‖g x‖) μ := hf.norm.integrable_mul hg.norm
    refine (integral_mono hfg hp
      (fun x => by rw [← norm_mul, Real.norm_eq_abs]; exact le_abs_self _)).trans ?_
    simpa [Real.sqrt_eq_rpow, hhalf, Real.rpow_two, Real.norm_eq_abs, sq_abs] using hholder
  have hf_nonneg : 0 ≤ ∫ x, f x ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
  have hg_nonneg : 0 ≤ ∫ x, g x ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
  have hex : (fun x => (f x + g x) ^ 2) = fun x => f x ^ 2 + 2 * (f x * g x) + g x ^ 2 := by
    funext x
    ring
  have hmul : Integrable (fun x => 2 * (f x * g x)) μ := hfg.const_mul 2
  have hpart : Integrable (fun x => f x ^ 2 + 2 * (f x * g x)) μ := hf₂.add hmul
  rw [hex, integral_add hpart hg₂, integral_add hf₂ hmul,
    integral_const_mul, add_sq, Real.sq_sqrt hf_nonneg, Real.sq_sqrt hg_nonneg]
  linarith

theorem square_domination {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℝ} (hf : Measurable f) (hg : Integrable (fun x => g x ^ 2) μ)
    {c : ℝ} (hc : 0 ≤ c) (hp : ∀ᵐ x ∂μ, ‖f x‖ ≤ c * ‖g x‖) :
    Integrable (fun x => f x ^ 2) μ ∧
      (∫ x, f x ^ 2 ∂μ) ≤ c ^ 2 * (∫ x, g x ^ 2 ∂μ) := by
  have hpow : ∀ᵐ x ∂μ, f x ^ 2 ≤ c ^ 2 * g x ^ 2 := by
    filter_upwards [hp] with x hx
    have hh := pow_le_pow_left₀ (norm_nonneg (f x)) hx 2
    simpa only [Real.norm_eq_abs, mul_pow, sq_abs] using hh
  have hright : Integrable (fun x => c ^ 2 * g x ^ 2) μ := hg.const_mul _
  have hleft : Integrable (fun x => f x ^ 2) μ := by
    refine hright.mono' (hf.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [hpow] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hx
  have hi := integral_mono_ae hleft hright hpow
  rw [integral_const_mul] at hi
  exact ⟨hleft, hi⟩

end OffPolicyDRL.CrossFit.MixedBiasSupport
end VarianceSupportPacket

section MixedBiasPacket
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace OffPolicyDRL.CrossFit.Occupancy

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
variable [MeasurableSpace.CountablyGenerated A]
variable (M : Model S A) (hM : M.Standing)

def stateActionOf (o : Observation S A) : S × A := (o.1, o.2.1)

theorem measurable_stateActionOf : Measurable (stateActionOf : Observation S A → S × A) := by
  unfold stateActionOf
  fun_prop

include hM in
theorem eta_obs_le (Cη : ℝ)
    (hη : ∀ᵐ x ∂(M.ν0b ⊗ₘ M.πb), M.η x.1 x.2 ≤ Cη) :
    ∀ᵐ o ∂M.obsLaw, M.η o.1 o.2.1 ≤ Cη := by
  have hs : (M.obsLaw.map stateActionOf) = M.ν0b ⊗ₘ M.πb := obs_state_action M hM
  exact ae_of_ae_map measurable_stateActionOf.aemeasurable (hs.symm ▸ hη)

theorem eta_obs_measurable :
    Measurable (fun o : Observation S A => M.η o.1 o.2.1) :=
  (Kernel.measurable_rnDeriv M.πe M.πb).ennreal_toReal.comp measurable_stateActionOf

include hM in
theorem score_integrable {w' : S → ℝ} {q' : S × A → ℝ} {C D Cη : ℝ}
    (hw : Measurable w') (hq : Measurable q') (hC : 0 ≤ C)
    (hwB : ∀ᵐ o : Observation S A ∂M.obsLaw, ‖w' o.1‖ ≤ C)
    (hqB : ∀ x, ‖q' x‖ ≤ D) (hη : ∀ᵐ o ∂M.obsLaw, M.η o.1 o.2.1 ≤ Cη) :
    Integrable (M.ψ w' q') M.obsLaw := by
  letI := MixedBiasSupport.obs_prob M hM
  obtain ⟨hv, hvB⟩ := eval_bounded M hM hq hqB
  let I := (1 - M.γ) * ∫ s, M.vOf' q' s ∂M.ν0e
  let T (o : Observation S A) := o.2.2.1 + M.γ * M.vOf' q' o.2.2.2 - q' (stateActionOf o)
  let F (o : Observation S A) := w' o.1 * M.η o.1 o.2.1 * T o
  have hR : Measurable (fun o : Observation S A => o.2.2.1) := by fun_prop
  have hn : Measurable (fun o : Observation S A => o.2.2.2) := by fun_prop
  have hTm : Measurable T :=
    (hR.add (measurable_const.mul (hv.comp hn))).sub (hq.comp measurable_stateActionOf)
  have hF : Measurable F := ((hw.comp measurable_fst).mul (eta_obs_measurable M)).mul hTm
  have hFi : Integrable F M.obsLaw := by
    refine (integrable_const (C * Cη * (M.Rmax + ‖M.γ‖ * D + D))).mono' hF.aestronglyMeasurable ?_
    filter_upwards [hη, hwB, MixedBiasSupport.obs_reward M hM] with o he hwO hr
    have hE : 0 ≤ M.η o.1 o.2.1 := ENNReal.toReal_nonneg
    have hvn : ‖M.γ * M.vOf' q' o.2.2.2‖ ≤ ‖M.γ‖ * D := by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hvB _) (norm_nonneg _)
    have hT : ‖T o‖ ≤ M.Rmax + ‖M.γ‖ * D + D := by
      unfold T
      refine (norm_sub_le _ _).trans (add_le_add ?_ (hqB _))
      refine (norm_add_le _ _).trans (add_le_add ?_ hvn)
      rw [Real.norm_of_nonneg hr.1]
      exact hr.2
    unfold F
    rw [norm_mul, norm_mul, Real.norm_of_nonneg hE]
    exact mul_le_mul (mul_le_mul hwO he hE hC) hT (norm_nonneg _)
      (mul_nonneg hC (hE.trans he))
  exact (integrable_const I).add hFi

theorem abs_integral_mul_le_L2 {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    |∫ x, f x * g x ∂μ| ≤ √(∫ x, f x ^ 2 ∂μ) * √(∫ x, g x ^ 2 ∂μ) := by
  have hconj : Real.HolderConjugate (2 : ℝ) 2 := by
    rw [Real.holderConjugate_iff]
    norm_num
  have hH := integral_mul_norm_le_Lp_mul_Lq hconj
    (show MemLp f (ENNReal.ofReal 2) μ by simpa using hf)
    (show MemLp g (ENNReal.ofReal 2) μ by simpa using hg)
  have hhalf : (1 / 2 : ℝ) = (2 : ℝ)⁻¹ := one_div _
  have hi : |∫ x, f x * g x ∂μ| ≤ ∫ x, ‖f x‖ * ‖g x‖ ∂μ := by
    simpa only [Real.norm_eq_abs, abs_mul] using
      (norm_integral_le_integral_norm (μ := μ) (f := fun x => f x * g x))
  exact hi.trans (by simpa [Real.sqrt_eq_rpow, hhalf, Real.rpow_two, Real.norm_eq_abs, sq_abs] using hH)

include hM in
theorem mixed_bias_bound
    (Cw CS' Cη : ℝ) (hCw : 0 < Cw) (hCS' : 0 < CS') (hCη : 0 < Cη)
    (hw : ∀ᵐ s ∂M.ν0b, M.w s ≤ Cw)
    (hS' : M.obsLaw.map (fun o => o.2.2.2) ≤ ENNReal.ofReal CS' • M.ν0b)
    (hη : ∀ᵐ x ∂(M.ν0b ⊗ₘ M.πb), M.η x.1 x.2 ≤ Cη)
    (wh : S → ℝ) (hwh : Measurable wh) (hwhb : ∀ s, 0 ≤ wh s ∧ wh s ≤ Cw)
    (qh : S × A → ℝ) (hqh : Measurable qh)
    (hqhb : ∀ x, 0 ≤ qh x ∧ qh x ≤ M.Rmax / (1 - M.γ)) :
    |∫ o, M.ψ wh qh o ∂M.obsLaw - M.ρ| ≤
      (Cη + M.γ * Cη * √(CS' * Cη)) * M.normS (fun s => wh s - M.w s) *
        M.normSA (fun x => qh x - M.q x) := by
  letI := MixedBiasSupport.obs_prob M hM
  let O := Observation S A
  let B := M.Rmax / (1 - M.γ)
  let dw (s : S) := wh s - M.w s
  let dq (x : S × A) := qh x - M.q x
  let W (o : O) := dw o.1
  let U (o : O) := W o * M.η o.1 o.2.1
  let Q (o : O) := -(dq (stateActionOf o))
  let V (o : O) := M.vOf' qh o.2.2.2 - M.v o.2.2.2
  let Z (o : O) := Q o + M.γ * V o
  let sqInt (f : O → ℝ) := ∫ o, f o ^ 2 ∂M.obsLaw
  have hwm : Measurable M.w := (Measure.measurable_rnDeriv M.occ M.ν0b).ennreal_toReal
  have hwo : ∀ᵐ o : O ∂M.obsLaw, M.w o.1 ≤ Cw :=
    ae_of_ae_map measurable_fst.aemeasurable ((obs_state M hM).symm ▸ hw)
  have he : ∀ᵐ o ∂M.obsLaw, M.η o.1 o.2.1 ≤ Cη := eta_obs_le M hM Cη hη
  have hwb : ∀ᵐ o : O ∂M.obsLaw, ‖M.w o.1‖ ≤ Cw := by
    filter_upwards [hwo] with o ho
    have hwpos : 0 ≤ M.w o.1 := ENNReal.toReal_nonneg
    rw [Real.norm_of_nonneg hwpos]
    exact ho
  have hwhN : ∀ s, ‖wh s‖ ≤ Cw := fun s => by
    rw [Real.norm_of_nonneg (hwhb s).1]; exact (hwhb s).2
  have hqhN : ∀ x, ‖qh x‖ ≤ B := fun x => by
    rw [Real.norm_of_nonneg (hqhb x).1]; exact (hqhb x).2
  have hqB := q_bounds M hM
  have hqabs : ∃ C : ℝ, ∀ x, |M.q x| ≤ C :=
    ⟨returnBound M, fun x => by simpa [Real.norm_eq_abs] using hqB.2 x⟩
  have hqhabs : ∃ C : ℝ, ∀ x, |qh x| ≤ C :=
    ⟨B, fun x => by simpa [Real.norm_eq_abs] using hqhN x⟩
  have hwhabs : ∃ C : ℝ, ∀ s, |wh s| ≤ C :=
    ⟨Cw, fun s => by simpa [Real.norm_eq_abs] using hwhN s⟩
  have i1 : Integrable (M.ψ wh qh) M.obsLaw :=
    score_integrable M hM hwh hqh hCw.le (Eventually.of_forall fun o => hwhN o.1) hqhN he
  have i2 : Integrable (M.ψ M.w qh) M.obsLaw :=
    score_integrable M hM hwm hqh hCw.le hwb hqhN he
  have i3 : Integrable (M.ψ wh M.q) M.obsLaw :=
    score_integrable M hM hwh hqB.1 hCw.le (Eventually.of_forall fun o => hwhN o.1) hqB.2 he
  have i4 : Integrable (M.ψ M.w M.q) M.obsLaw :=
    score_integrable M hM hwm hqB.1 hCw.le hwb hqB.2 he
  have hWQ := right_weight_score M hM qh hqh hqhabs
  have hWtrue := right_weight_score M hM M.q hqB.1 hqabs
  have hQtrue := (true_q_score M hM wh hwh hwhabs).trans (initial_value_formula M hM)
  have ip12 : Integrable (fun o => M.ψ wh qh o - M.ψ M.w qh o) M.obsLaw := i1.sub i2
  have ip34 : Integrable (fun o => M.ψ wh M.q o - M.ψ M.w M.q o) M.obsLaw := i3.sub i4
  have hbias : (∫ o, U o * Z o ∂M.obsLaw) = (∫ o, M.ψ wh qh o ∂M.obsLaw) - M.ρ := by
    calc
      _ = ∫ o, (M.ψ wh qh o - M.ψ M.w qh o) -
          (M.ψ wh M.q o - M.ψ M.w M.q o) ∂M.obsLaw := by
        refine integral_congr_ae (Eventually.of_forall fun o => ?_)
        unfold U W Z Q V dw dq stateActionOf Model.ψ
        rw [show M.vOf' M.q = M.v by rfl]
        ring
      _ = _ := by
        rw [integral_sub ip12 ip34, integral_sub i1 i2, integral_sub i3 i4, hWQ, hQtrue, hWtrue]
        ring
  have hdm : Measurable dw := hwh.sub hwm
  have hqm : Measurable dq := hqh.sub hqB.1
  have hWm : Measurable W := hdm.comp measurable_fst
  have hQm : Measurable Q := (hqm.comp measurable_stateActionOf).neg
  have hUm : Measurable U := hWm.mul (eta_obs_measurable M)
  obtain ⟨hvqm, hvqb⟩ := eval_bounded M hM hqh hqhN
  obtain ⟨hvM, hvB⟩ := v_bounds M hM
  have hn : Measurable (fun o : O => o.2.2.2) := by fun_prop
  have hVm : Measurable V := (hvqm.sub hvM).comp hn
  have hWN : ∀ᵐ o ∂M.obsLaw, ‖W o‖ ≤ Cw := by
    filter_upwards [hwo] with o ho
    change |wh o.1 - M.w o.1| ≤ Cw
    have hwpos : 0 ≤ M.w o.1 := ENNReal.toReal_nonneg
    exact abs_le.mpr ⟨by linarith [(hwhb o.1).1], by linarith [(hwhb o.1).2]⟩
  have hUN : ∀ᵐ o ∂M.obsLaw, ‖U o‖ ≤ Cη * ‖W o‖ := by
    filter_upwards [he] with o ho
    unfold U
    have hpos : 0 ≤ M.η o.1 o.2.1 := ENNReal.toReal_nonneg
    rw [norm_mul, Real.norm_of_nonneg hpos, mul_comm Cη]
    exact mul_le_mul_of_nonneg_left ho (norm_nonneg _)
  have hW : MemLp W 2 M.obsLaw := MemLp.of_bound hWm.aestronglyMeasurable Cw hWN
  have hU : MemLp U 2 M.obsLaw := MemLp.of_bound hUm.aestronglyMeasurable (Cη * Cw) (by
    filter_upwards [hUN, hWN] with o hu hw
    exact hu.trans (mul_le_mul_of_nonneg_left hw hCη.le))
  have hQ : MemLp Q 2 M.obsLaw := MemLp.of_bound hQm.aestronglyMeasurable (B + returnBound M) (by
    refine Eventually.of_forall fun o => ?_
    unfold Q dq
    rw [norm_neg]
    exact (norm_sub_le _ _).trans (add_le_add (hqhN _) (hqB.2 _)))
  have hV : MemLp V 2 M.obsLaw := MemLp.of_bound hVm.aestronglyMeasurable (B + returnBound M) (by
    exact Eventually.of_forall fun o => (norm_sub_le _ _).trans (add_le_add (hvqb _) (hvB _)))
  have hZ : MemLp Z 2 M.obsLaw := hQ.add (hV.const_mul M.γ)
  have hWroot : √(sqInt W) = M.normS dw := by
    change √(∫ o : O, dw o.1 ^ 2 ∂M.obsLaw) = _
    rw [← integral_map measurable_fst.aemeasurable (hdm.pow_const 2).aestronglyMeasurable, obs_state M hM]
    rfl
  have hUroot : √(sqInt U) ≤ Cη * M.normS dw := by
    have hs := (MixedBiasSupport.square_domination hUm hW.integrable_sq hCη.le hUN).2
    change sqInt U ≤ Cη ^ 2 * sqInt W at hs
    have hr := Real.sqrt_le_sqrt hs
    rwa [Real.sqrt_mul (sq_nonneg Cη), Real.sqrt_sq hCη.le, hWroot] at hr
  have hQroot : √(sqInt Q) = M.normSA dq := by
    change √(∫ o : O, (-(dq (stateActionOf o))) ^ 2 ∂M.obsLaw) = _
    simp only [neg_sq]
    rw [← integral_map measurable_stateActionOf.aemeasurable (hqm.pow_const 2).aestronglyMeasurable]
    rw [show M.obsLaw.map stateActionOf = M.ν0b ⊗ₘ M.πb from obs_state_action M hM]
    rfl
  have hVroot : √(sqInt V) ≤ √(CS' * Cη) * M.normSA dq :=
    MixedBiasSupport.accepted_jensen M hM CS' Cη hCS' hCη hS' hη qh hqh hqhabs
  have hVscaled : √(sqInt (fun o => M.γ * V o)) = M.γ * √(sqInt V) := by
    simp only [sqInt, mul_pow, integral_const_mul, Real.sqrt_mul (sq_nonneg M.γ),
      Real.sqrt_sq hM.γ_nonneg]
  have hsum : √(sqInt Z) ≤ √(sqInt Q) + √(sqInt (fun o => M.γ * V o)) := by
    have hs := Real.sqrt_le_sqrt (MixedBiasSupport.square_add_integral hQ (hV.const_mul M.γ))
    exact (hs.trans_eq (Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))))
  have hZroot : √(sqInt Z) ≤ (1 + M.γ * √(CS' * Cη)) * M.normSA dq := by
    rw [hQroot, hVscaled] at hsum
    calc
      _ ≤ M.normSA dq + M.γ * √(sqInt V) := hsum
      _ ≤ M.normSA dq + M.γ * (√(CS' * Cη) * M.normSA dq) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hVroot hM.γ_nonneg)
      _ = _ := by ring
  rw [← hbias]
  calc
    _ ≤ √(sqInt U) * √(sqInt Z) := abs_integral_mul_le_L2 hU hZ
    _ ≤ (Cη * M.normS dw) * ((1 + M.γ * √(CS' * Cη)) * M.normSA dq) :=
      mul_le_mul hUroot hZroot (Real.sqrt_nonneg _) (mul_nonneg hCη.le (Real.sqrt_nonneg _))
    _ = _ := by ring

end OffPolicyDRL.CrossFit.Occupancy
end MixedBiasPacket

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
open OffPolicyDRL.CrossFit

theorem accepted_mixed_bias {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [MeasurableSpace.CountablyGenerated A] (M : Model S A) (hM : M.Standing)
    (Cw CS' Cη : ℝ) (hCw : 0 < Cw) (hCS' : 0 < CS') (hCη : 0 < Cη)
    (hw : ∀ᵐ s ∂M.ν0b, M.w s ≤ Cw)
    (hS' : M.obsLaw.map (fun o => o.2.2.2) ≤ ENNReal.ofReal CS' • M.ν0b)
    (hη : ∀ᵐ x ∂(M.ν0b ⊗ₘ M.πb), M.η x.1 x.2 ≤ Cη)
    (wh : S → ℝ) (hwh : Measurable wh) (hwhb : ∀ s, 0 ≤ wh s ∧ wh s ≤ Cw)
    (qh : S × A → ℝ) (hqh : Measurable qh)
    (hqhb : ∀ x, 0 ≤ qh x ∧ qh x ≤ M.Rmax / (1 - M.γ)) :
    |∫ o, M.ψ wh qh o ∂M.obsLaw - M.ρ| ≤
      (Cη + M.γ * Cη * √(CS' * Cη)) * M.normS (fun s => wh s - M.w s) *
        M.normSA (fun x => qh x - M.q x) :=
  Occupancy.mixed_bias_bound M hM Cw CS' Cη hCw hCS' hCη hw hS' hη wh hwh hwhb qh hqh hqhb

end MixedReplayScope

section ScoreReplayScope
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace OffPolicyDRL.CrossFit

private theorem score_bounded_integral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {f : X → ℝ} {C : ℝ}
    (hf : Measurable f) (hC : ∀ x, ‖f x‖ ≤ C) : Integrable f μ :=
  (integrable_const C).mono' hf.aestronglyMeasurable (Eventually.of_forall hC)

private theorem score_integral_norm_bound {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {f : X → ℝ} {C : ℝ}
    (hC : ∀ᵐ x ∂μ, ‖f x‖ ≤ C) : ‖∫ x, f x ∂μ‖ ≤ C := by
  simpa [Measure.real] using norm_integral_le_of_norm_le_const hC

private theorem score_markov_steps {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : Model S A) (hM : M.Standing) (k : ℕ) :
    IsMarkovKernel (M.toMDP.stepKernelPow M.πe k) := by
  letI : IsMarkovKernel M.πe := hM.markov_πe
  letI : IsMarkovKernel M.P := hM.bounded.markov_P
  induction k with
  | zero =>
    rw [MDP.stepKernelPow]
    infer_instance
  | succ k ih =>
    letI := ih
    rw [MDP.stepKernelPow, MDP.stepKernel]
    infer_instance

private theorem score_measurable_mean {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : Model S A) (hM : M.Standing) : Measurable M.toMDP.meanReward := by
  letI : IsMarkovKernel M.Rw := hM.bounded.markov_Rw
  exact (stronglyMeasurable_id.integral_kernel (κ := M.Rw)).measurable

private theorem score_mean_norm_bound {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : Model S A) (hM : M.Standing) (x : S × A) :
    ‖M.toMDP.meanReward x‖ ≤ M.Rmax := by
  letI : IsMarkovKernel M.Rw := hM.bounded.markov_Rw
  apply score_integral_norm_bound (μ := M.Rw x)
  have hm : ∀ᵐ r ∂M.Rw x, r ∈ Set.Icc (0 : ℝ) M.Rmax := hM.bounded.reward_mem x
  filter_upwards [hm] with r hr
  rw [Real.norm_eq_abs, abs_of_nonneg hr.1]
  exact hr.2

private theorem value_normalization {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : Model S A) (hM : M.Standing) :
    (1 - M.γ) * (∫ s, M.v s ∂M.ν0e) = M.ρ := by
  letI : IsMarkovKernel M.πe := hM.markov_πe
  letI : IsProbabilityMeasure M.ν0e := hM.prob_ν0e
  let μ := M.ν0e ⊗ₘ M.πe
  let K (k : ℕ) := M.toMDP.stepKernelPow M.πe k
  let f := M.toMDP.meanReward
  let F (k : ℕ) (x : S × A) := M.γ ^ k * ∫ y, f y ∂K k x
  let B (k : ℕ) := M.γ ^ k * M.Rmax
  have hK (k : ℕ) : IsMarkovKernel (K k) := score_markov_steps M hM k
  have hf : Measurable f := score_measurable_mean M hM
  have hfn (x : S × A) : ‖f x‖ ≤ M.Rmax := score_mean_norm_bound M hM x
  have hFm (k : ℕ) : Measurable (F k) := by
    letI := hK k
    exact measurable_const.mul (hf.stronglyMeasurable.integral_kernel (κ := K k)).measurable
  have hF (k : ℕ) (x : S × A) : ‖F k x‖ ≤ B k := by
    letI := hK k
    have hmean : ‖∫ y, f y ∂K k x‖ ≤ M.Rmax :=
      score_integral_norm_bound (Eventually.of_forall hfn)
    dsimp only [F, B]
    rw [norm_mul, Real.norm_of_nonneg (pow_nonneg hM.γ_nonneg _)]
    exact mul_le_mul_of_nonneg_left hmean (pow_nonneg hM.γ_nonneg _)
  have hγ := summable_geometric_of_lt_one hM.γ_nonneg hM.γ_lt_one
  have hB : Summable B := hγ.mul_right M.Rmax
  letI : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
  have hFi (k : ℕ) : Integrable (F k) μ := score_bounded_integral (hFm k) (hF k)
  have hFn : Summable (fun k => ∫ x, ‖F k x‖ ∂μ) := by
    refine Summable.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _)) ?_ hB
    intro k
    have hb := score_integral_norm_bound (μ := μ) (f := fun x => ‖F k x‖)
      (Eventually.of_forall fun x => by simpa [norm_norm] using hF k x)
    exact (le_abs_self _).trans hb
  have hq : Measurable M.q := by
    change Measurable (fun x => ∑' k, F k x)
    exact Measurable.tsum hFm
  have hqn (x : S × A) : ‖M.q x‖ ≤ ∑' k, B k := by
    change ‖∑' k, F k x‖ ≤ ∑' k, B k
    have hs : Summable (fun k => ‖F k x‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => hF k x) hB
    exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum (fun k => hF k x) hB)
  have hq_integral : (∫ s, M.v s ∂M.ν0e) = ∑' k, ∫ x, F k x ∂μ := by
    have hqi : Integrable M.q μ := score_bounded_integral hq hqn
    have hv : (∫ x, M.q x ∂μ) = ∫ s, M.v s ∂M.ν0e :=
      Measure.integral_compProd hqi
    rw [← hv]
    exact (integral_tsum_of_summable_integral_norm hFi hFn).symm
  have hcoef (k : ℕ) : (∫ x, F k x ∂μ) =
      M.γ ^ k * ∫ y, f y ∂(M.toMDP.margSA M.ν0e M.πe k) := by
    letI := hK k
    have hInt : Integrable f ((K k) ∘ₘ μ) := score_bounded_integral hf hfn
    have hcomp : (∫ y, f y ∂((K k) ∘ₘ μ)) = ∫ x, ∫ y, f y ∂K k x ∂μ := by
      rw [Measure.comp_eq_comp_const_apply] at hInt ⊢
      simpa [Kernel.const_apply] using Kernel.integral_comp hInt
    dsimp only [F]
    rw [integral_const_mul, ← hcomp]
    rfl
  have hNum : Summable (fun k => ∫ x, F k x ∂μ) := by
    refine hFn.of_norm_bounded ?_
    exact fun k => norm_integral_le_integral_norm _
  have hGeo : Tendsto (fun T : ℕ => ∑ k ∈ Finset.range (T+1), M.γ ^ k)
      atTop (𝓝 (1 - M.γ)⁻¹) := by
    rw [← tsum_geometric_of_lt_one hM.γ_nonneg hM.γ_lt_one]
    exact hγ.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hNumLim : Tendsto (fun T : ℕ => ∑ k ∈ Finset.range (T+1),
      M.γ ^ k * ∫ y, f y ∂(M.toMDP.margSA M.ν0e M.πe k))
      atTop (𝓝 (∑' k, ∫ x, F k x ∂μ)) := by
    simp_rw [← hcoef]
    exact hNum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hlim := (hGeo.inv₀ (inv_ne_zero (sub_ne_zero.mpr (ne_of_gt hM.γ_lt_one)))).mul hNumLim
  have hp : Tendsto (M.toMDP.policyValueT M.γ M.ν0e M.πe) atTop
      (𝓝 ((1 - M.γ) * ∑' k, ∫ x, F k x ∂μ)) := by
    change Tendsto (fun T : ℕ =>
      (∑ k ∈ Finset.range (T+1), M.γ ^ k)⁻¹ *
        ∑ k ∈ Finset.range (T+1), M.γ ^ k * ∫ y, f y ∂(M.toMDP.margSA M.ν0e M.πe k))
      atTop (𝓝 ((1 - M.γ) * ∑' k, ∫ x, F k x ∂μ))
    simpa only [inv_inv] using hlim
  rw [hq_integral]
  exact hp.limUnder_eq.symm

theorem psi_identity {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [MeasurableSpace.CountablyGenerated A] (M : Model S A) (hM : M.Standing)
    (o : S × A × ℝ × S) :
    M.ψ M.w M.q o = M.ρ + M.φeff o := by
  change ((1 - M.γ) * ∫ s, M.v s ∂M.ν0e) + M.φeff o = M.ρ + M.φeff o
  rw [value_normalization M hM]

end OffPolicyDRL.CrossFit

open OffPolicyDRL.CrossFit


theorem accepted_score_identity {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [MeasurableSpace.CountablyGenerated A] (M : Model S A) (hM : M.Standing)
    (o : S × A × ℝ × S) :
    M.ψ M.w M.q o = M.ρ + M.φeff o :=
  OffPolicyDRL.CrossFit.psi_identity M hM o


end ScoreReplayScope

section OffPolicyDRL_CrossFit_term_28_op1Scope
set_option autoImplicit false

section FrozenScorePacket
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace OffPolicyDRL.CrossFit

private theorem integ_bounded {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {f : X → ℝ} {C : ℝ}
    (hf : Measurable f) (hC : ∀ x, ‖f x‖ ≤ C) : Integrable f μ :=
  (integrable_const C).mono' hf.aestronglyMeasurable (Eventually.of_forall hC)

private theorem norm_integ_bounded {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {f : X → ℝ} {C : ℝ}
    (hC : ∀ᵐ x ∂μ, ‖f x‖ ≤ C) : ‖∫ x, f x ∂μ‖ ≤ C := by
  simpa [Measure.real] using norm_integral_le_of_norm_le_const hC

private theorem step_markov {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : Model S A) (hM : M.Standing) (k : ℕ) :
    IsMarkovKernel (M.toMDP.stepKernelPow M.πe k) := by
  letI : IsMarkovKernel M.πe := hM.markov_πe
  letI : IsMarkovKernel M.P := hM.bounded.markov_P
  induction k with
  | zero =>
    rw [MDP.stepKernelPow]
    infer_instance
  | succ k ih =>
    letI := ih
    rw [MDP.stepKernelPow, MDP.stepKernel]
    infer_instance

private theorem mean_measurable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : Model S A) (hM : M.Standing) : Measurable M.toMDP.meanReward := by
  letI : IsMarkovKernel M.Rw := hM.bounded.markov_Rw
  exact (stronglyMeasurable_id.integral_kernel (κ := M.Rw)).measurable

private theorem mean_norm_le {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : Model S A) (hM : M.Standing) (x : S × A) :
    ‖M.toMDP.meanReward x‖ ≤ M.Rmax := by
  letI : IsMarkovKernel M.Rw := hM.bounded.markov_Rw
  apply norm_integ_bounded (μ := M.Rw x)
  have hm : ∀ᵐ r ∂M.Rw x, r ∈ Set.Icc (0 : ℝ) M.Rmax := hM.bounded.reward_mem x
  filter_upwards [hm] with r hr
  rw [Real.norm_eq_abs, abs_of_nonneg hr.1]
  exact hr.2

private theorem q_measurable_bounded {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : Model S A) (hM : M.Standing) :
    Measurable M.q ∧ ∃ B : ℝ, ∀ x, ‖M.q x‖ ≤ B := by
  let K (k : ℕ) := M.toMDP.stepKernelPow M.πe k
  let F (k : ℕ) (x : S × A) := M.γ ^ k * ∫ y, M.toMDP.meanReward y ∂K k x
  let B (k : ℕ) := M.γ ^ k * M.Rmax
  have hFm (k : ℕ) : Measurable (F k) := by
    letI : IsMarkovKernel (K k) := step_markov M hM k
    exact measurable_const.mul
      ((mean_measurable M hM).stronglyMeasurable.integral_kernel (κ := K k)).measurable
  constructor
  · change Measurable (fun x => ∑' k, F k x)
    exact Measurable.tsum hFm
  · refine ⟨∑' k, B k, ?_⟩
    intro x
    have hF (k : ℕ) : ‖F k x‖ ≤ B k := by
      letI : IsMarkovKernel (K k) := step_markov M hM k
      have hm : ‖∫ y, M.toMDP.meanReward y ∂K k x‖ ≤ M.Rmax :=
        norm_integ_bounded (Eventually.of_forall (mean_norm_le M hM))
      dsimp only [F, B]
      rw [norm_mul, Real.norm_of_nonneg (pow_nonneg hM.γ_nonneg _)]
      exact mul_le_mul_of_nonneg_left hm (pow_nonneg hM.γ_nonneg _)
    have hB : Summable B :=
      (summable_geometric_of_lt_one hM.γ_nonneg hM.γ_lt_one).mul_right M.Rmax
    have hsum : Summable (fun k => ‖F k x‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hF hB
    change ‖∑' k, F k x‖ ≤ ∑' k, B k
    exact (norm_tsum_le_tsum_norm hsum).trans (hsum.tsum_le_tsum hF hB)

private theorem target_policy_domination {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [MeasurableSpace.CountablyGenerated A] (M : Model S A) (hM : M.Standing)
    (Cη : ℝ) (hη : ∀ᵐ x ∂(M.ν0b ⊗ₘ M.πb), M.η x.1 x.2 ≤ Cη) :
    M.ν0b ⊗ₘ M.πe ≤ ENNReal.ofReal Cη • (M.ν0b ⊗ₘ M.πb) := by
  letI : IsMarkovKernel M.πe := hM.markov_πe
  letI : IsMarkovKernel M.πb := hM.markov_πb
  letI : IsProbabilityMeasure M.ν0b := hM.prob_ν0b
  let d := Kernel.rnDeriv M.πe M.πb
  have hd : Measurable (fun p : S × A => d p.1 p.2) :=
    Kernel.measurable_rnDeriv M.πe M.πb
  have hdensity : M.πb.withDensity d = M.πe :=
    Kernel.ext (fun s => Kernel.withDensity_rnDeriv_eq (hM.policy_ac s))
  letI : IsMarkovKernel (M.πb.withDensity d) := hdensity ▸ hM.markov_πe
  have hne : ∀ᵐ x ∂(M.ν0b ⊗ₘ M.πb), d x.1 x.2 ≠ ∞ := by
    have hset : MeasurableSet {x : S × A | d x.1 x.2 ≠ ∞} :=
      (hd (measurableSet_singleton (∞ : ℝ≥0∞))).compl
    apply (Measure.ae_compProd_iff hset).2
    exact Eventually.of_forall fun s => Kernel.rnDeriv_ne_top M.πe M.πb (a := s)
  have hdom : ∀ᵐ x ∂(M.ν0b ⊗ₘ M.πb), d x.1 x.2 ≤ ENNReal.ofReal Cη := by
    filter_upwards [hne, hη] with x hx hbound
    rw [← ENNReal.ofReal_toReal hx]
    exact ENNReal.ofReal_le_ofReal hbound
  rw [← hdensity, Measure.compProd_withDensity hd, ← withDensity_const]
  exact withDensity_mono hdom

private theorem accepted_jensen {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [MeasurableSpace.CountablyGenerated A] (M : Model S A) (hM : M.Standing)
    (CS' Cη : ℝ) (hCS' : 0 < CS') (hCη : 0 < Cη)
    (hS' : M.obsLaw.map (fun o => o.2.2.2) ≤ ENNReal.ofReal CS' • M.ν0b)
    (hη : ∀ᵐ x ∂(M.ν0b ⊗ₘ M.πb), M.η x.1 x.2 ≤ Cη)
    (qh : S × A → ℝ) (hqh : Measurable qh) (hqhb : ∃ C : ℝ, ∀ x, |qh x| ≤ C) :
    √(∫ o, (M.vOf' qh o.2.2.2 - M.v o.2.2.2) ^ 2 ∂M.obsLaw) ≤
      √(CS' * Cη) * M.normSA (fun x => qh x - M.q x) := by
  letI : IsMarkovKernel M.πe := hM.markov_πe
  letI : IsMarkovKernel M.πb := hM.markov_πb
  letI : IsProbabilityMeasure M.ν0b := hM.prob_ν0b
  let g (x : S × A) := qh x - M.q x
  let vdiff (s : S) := ∫ a, g (s, a) ∂M.πe s
  let next (o : S × A × ℝ × S) := o.2.2.2
  obtain ⟨hqm, B, hB⟩ := q_measurable_bounded M hM
  obtain ⟨C, hC⟩ := hqhb
  have hgm : Measurable g := hqh.sub hqm
  have hgn (x) : ‖g x‖ ≤ C + B := by
    exact (norm_sub_le _ _).trans (add_le_add (by simpa [Real.norm_eq_abs] using hC x) (hB x))
  have hsqn (x) : ‖g x ^ 2‖ ≤ (C + B) ^ 2 := by
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hgn x) _
  have hvd (s) : vdiff s = M.vOf' qh s - M.v s := by
    have hfirst : Integrable (fun a : A => qh (s,a)) (M.πe s) :=
      integ_bounded (hqh.comp measurable_prodMk_left)
        (fun a => by simpa [Real.norm_eq_abs] using hC (s,a))
    have hsecond : Integrable (fun a : A => M.q (s,a)) (M.πe s) :=
      integ_bounded (hqm.comp measurable_prodMk_left) (fun a => hB (s,a))
    exact integral_sub hfirst hsecond
  have hvdm : Measurable vdiff :=
    (hgm.stronglyMeasurable.integral_kernel_prod_right' (κ := M.πe)).measurable
  have hvdn (s) : ‖vdiff s‖ ≤ C + B :=
    norm_integ_bounded (Eventually.of_forall fun a => hgn (s,a))
  have hsvd : Integrable (fun s => vdiff s ^ 2) M.ν0b := by
    apply integ_bounded (hvdm.pow_const 2) (C := (C + B) ^ 2)
    intro s
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hvdn s) _
  have hse : Integrable (fun x => g x ^ 2) (M.ν0b ⊗ₘ M.πe) :=
    integ_bounded (hgm.pow_const 2) hsqn
  have hsb : Integrable (fun x => g x ^ 2) (M.ν0b ⊗ₘ M.πb) :=
    integ_bounded (hgm.pow_const 2) hsqn
  have hpoint (s) : vdiff s ^ 2 ≤ ∫ a, g (s,a) ^ 2 ∂M.πe s := by
    have hgs : Measurable (fun a => g (s,a)) := hgm.comp measurable_prodMk_left
    have hconv : ConvexOn ℝ Set.univ (fun x : ℝ => x ^ 2) :=
      (show Even (2 : ℕ) by decide).convexOn_pow
    exact hconv.map_integral_le (continuous_id.pow 2).continuousOn isClosed_univ
      (Eventually.of_forall fun _ => Set.mem_univ _)
      (integ_bounded hgs (fun a => hgn (s,a)))
      (integ_bounded (hgs.pow_const 2) (fun a => hsqn (s,a)))
  have hstep : (∫ s, vdiff s ^ 2 ∂M.ν0b) ≤ ∫ x, g x ^ 2 ∂(M.ν0b ⊗ₘ M.πe) := by
    rw [Measure.integral_compProd hse]
    exact integral_mono hsvd (hse.integral_compProd) hpoint
  have hηstep : (∫ x, g x ^ 2 ∂(M.ν0b ⊗ₘ M.πe)) ≤
      Cη * ∫ x, g x ^ 2 ∂(M.ν0b ⊗ₘ M.πb) := by
    have h := integral_mono_measure (target_policy_domination M hM Cη hη)
      (Eventually.of_forall fun x : S × A => sq_nonneg (g x))
      (hsb.smul_measure ENNReal.ofReal_ne_top)
    simpa [integral_smul_measure, ENNReal.toReal_ofReal hCη.le, smul_eq_mul] using h
  have hmnext : Measurable next := by fun_prop
  have hmap :
      (∫ o, vdiff (next o) ^ 2 ∂M.obsLaw) = ∫ s, vdiff s ^ 2 ∂(M.obsLaw.map next) :=
    (integral_map hmnext.aemeasurable (hvdm.pow_const 2).aestronglyMeasurable).symm
  have hCSstep : (∫ o, vdiff (next o) ^ 2 ∂M.obsLaw) ≤ CS' * ∫ s, vdiff s ^ 2 ∂M.ν0b := by
    rw [hmap]
    have h := integral_mono_measure hS'
      (Eventually.of_forall fun s => sq_nonneg (vdiff s))
      (hsvd.smul_measure ENNReal.ofReal_ne_top)
    simpa [integral_smul_measure, ENNReal.toReal_ofReal hCS'.le, smul_eq_mul] using h
  have hfin : (∫ o, vdiff (next o) ^ 2 ∂M.obsLaw) ≤
      (CS' * Cη) * ∫ x, g x ^ 2 ∂(M.ν0b ⊗ₘ M.πb) := by
    rw [mul_assoc]
    exact hCSstep.trans (mul_le_mul_of_nonneg_left (hstep.trans hηstep) hCS'.le)
  simp only [← hvd]
  change √(∫ o, vdiff (next o) ^ 2 ∂M.obsLaw) ≤
    √(CS' * Cη) * √(∫ x, g x ^ 2 ∂(M.ν0b ⊗ₘ M.πb))
  simpa only [Real.sqrt_mul (mul_nonneg hCS'.le hCη.le)] using Real.sqrt_le_sqrt hfin

private theorem q_interval {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : Model S A) (hM : M.Standing) (x : S × A) :
    0 ≤ M.q x ∧ M.q x ≤ M.Rmax / (1 - M.γ) := by
  let K (k : ℕ) := M.toMDP.stepKernelPow M.πe k
  let F (k : ℕ) := M.γ ^ k * ∫ y, M.toMDP.meanReward y ∂K k x
  let B (k : ℕ) := M.γ ^ k * M.Rmax
  have hmean (y : S × A) : 0 ≤ M.toMDP.meanReward y := by
    apply integral_nonneg_of_ae
    have hr : ∀ᵐ r ∂M.Rw y, r ∈ Set.Icc (0 : ℝ) M.Rmax := hM.bounded.reward_mem y
    exact hr.mono fun _ h => h.1
  have hF (k : ℕ) : ‖F k‖ ≤ B k := by
    letI : IsMarkovKernel (K k) := step_markov M hM k
    have hm : ‖∫ y, M.toMDP.meanReward y ∂K k x‖ ≤ M.Rmax :=
      norm_integ_bounded (Eventually.of_forall (mean_norm_le M hM))
    dsimp only [F, B]
    rw [norm_mul, Real.norm_of_nonneg (pow_nonneg hM.γ_nonneg _)]
    exact mul_le_mul_of_nonneg_left hm (pow_nonneg hM.γ_nonneg _)
  have hB : Summable B :=
    (summable_geometric_of_lt_one hM.γ_nonneg hM.γ_lt_one).mul_right M.Rmax
  have hsum : Summable (fun k => ‖F k‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hF hB
  have hlim : ∑' k, B k = M.Rmax / (1 - M.γ) := by
    dsimp only [B]
    rw [tsum_mul_right, tsum_geometric_of_lt_one hM.γ_nonneg hM.γ_lt_one, div_eq_mul_inv, mul_comm]
  change 0 ≤ (∑' k, F k) ∧ (∑' k, F k) ≤ _
  constructor
  · apply tsum_nonneg
    exact fun k => mul_nonneg (pow_nonneg hM.γ_nonneg _) (integral_nonneg hmean)
  · rw [← hlim]
    exact (le_abs_self _).trans <|
      (norm_tsum_le_tsum_norm hsum).trans (hsum.tsum_le_tsum hF hB)

private theorem eval_values {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : Model S A) (hM : M.Standing) (q' : S × A → ℝ) (hq' : Measurable q')
    {B : ℝ} (hB : ∀ x, 0 ≤ q' x ∧ q' x ≤ B) :
    Measurable (M.vOf' q') ∧ ∀ s, 0 ≤ M.vOf' q' s ∧ M.vOf' q' s ≤ B := by
  letI : IsMarkovKernel M.πe := hM.markov_πe
  refine ⟨(hq'.stronglyMeasurable.integral_kernel_prod_right' (κ := M.πe)).measurable, ?_⟩
  intro s
  change 0 ≤ (∫ a, q' (s,a) ∂M.πe s) ∧ (∫ a, q' (s,a) ∂M.πe s) ≤ B
  refine ⟨integral_nonneg (fun a => (hB (s,a)).1), ?_⟩
  have hnorm : ∀ a, ‖q' (s,a)‖ ≤ B := fun a =>
    by simpa [Real.norm_of_nonneg (hB (s,a)).1] using (hB (s,a)).2
  exact (le_abs_self _).trans (norm_integ_bounded (Eventually.of_forall hnorm))

private theorem obs_state_action {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : Model S A) (hM : M.Standing) :
    M.obsLaw.map (fun o => (o.1, o.2.1)) = M.ν0b ⊗ₘ M.πb := by
  letI : IsMarkovKernel M.πb := hM.markov_πb
  letI : IsMarkovKernel M.Rw := hM.bounded.markov_Rw
  letI : IsMarkovKernel M.P := hM.bounded.markov_P
  letI : IsProbabilityMeasure M.ν0b := hM.prob_ν0b
  unfold Model.obsLaw
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  exact Measure.fst_compProd (M.ν0b ⊗ₘ M.πb) (M.Rw ×ₖ M.P)

private theorem obs_state {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : Model S A) (hM : M.Standing) : M.obsLaw.map Prod.fst = M.ν0b := by
  letI : IsMarkovKernel M.πb := hM.markov_πb
  letI : IsProbabilityMeasure M.ν0b := hM.prob_ν0b
  calc
    M.obsLaw.map Prod.fst =
        (M.obsLaw.map (fun o => (o.1, o.2.1))).map Prod.fst := by
      rw [Measure.map_map (by fun_prop) (by fun_prop)]
      rfl
    _ = M.ν0b := by
      rw [obs_state_action M hM]
      exact Measure.fst_compProd M.ν0b M.πb

private theorem obs_prob {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : Model S A) (hM : M.Standing) : IsProbabilityMeasure M.obsLaw := by
  letI : IsMarkovKernel M.πb := hM.markov_πb
  letI : IsMarkovKernel M.Rw := hM.bounded.markov_Rw
  letI : IsMarkovKernel M.P := hM.bounded.markov_P
  letI : IsProbabilityMeasure M.ν0b := hM.prob_ν0b
  unfold Model.obsLaw
  exact Measure.isProbabilityMeasure_map (by fun_prop)

private theorem obs_reward {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : Model S A) (hM : M.Standing) :
    ∀ᵐ o ∂M.obsLaw, o.2.2.1 ∈ Set.Icc (0 : ℝ) M.Rmax := by
  letI : IsMarkovKernel M.πb := hM.markov_πb
  letI : IsMarkovKernel M.Rw := hM.bounded.markov_Rw
  letI : IsMarkovKernel M.P := hM.bounded.markov_P
  letI : IsProbabilityMeasure M.ν0b := hM.prob_ν0b
  let μ : Measure ((S × A) × ℝ × S) := (M.ν0b ⊗ₘ M.πb) ⊗ₘ (M.Rw ×ₖ M.P)
  let pack (p : (S × A) × ℝ × S) : S × A × ℝ × S := (p.1.1, p.1.2, p.2.1, p.2.2)
  have hp : Measurable pack := by dsimp only [pack]; fun_prop
  change ∀ᵐ o ∂μ.map pack, o.2.2.1 ∈ Set.Icc (0 : ℝ) M.Rmax
  apply (ae_map_iff hp.aemeasurable (measurableSet_Icc.preimage (by fun_prop))).2
  change ∀ᵐ p ∂(M.ν0b ⊗ₘ M.πb) ⊗ₘ (M.Rw ×ₖ M.P), p.2.1 ∈ Set.Icc (0 : ℝ) M.Rmax
  apply (Measure.ae_compProd_iff (measurableSet_Icc.preimage (by fun_prop))).2
  refine Eventually.of_forall fun x => ?_
  change ∀ᵐ b : ℝ × S ∂(M.Rw ×ₖ M.P) x, b.1 ∈ Set.Icc (0 : ℝ) M.Rmax
  apply (ae_map_iff measurable_fst.aemeasurable measurableSet_Icc).1
  change ∀ᵐ r ∂(M.Rw ×ₖ M.P).fst x, r ∈ Set.Icc (0 : ℝ) M.Rmax
  rw [Kernel.fst_prod]
  exact hM.bounded.reward_mem x

private theorem square_add_integral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ x, (f x + g x) ^ 2 ∂μ) ≤
      (√(∫ x, f x ^ 2 ∂μ) + √(∫ x, g x ^ 2 ∂μ)) ^ 2 := by
  have hf₂ : Integrable (fun x => f x ^ 2) μ := hf.integrable_sq
  have hg₂ : Integrable (fun x => g x ^ 2) μ := hg.integrable_sq
  have hfg : Integrable (fun x => f x * g x) μ := hf.integrable_mul hg
  have hconj : Real.HolderConjugate (2 : ℝ) 2 := by
    rw [Real.holderConjugate_iff]
    norm_num
  have hholder := integral_mul_norm_le_Lp_mul_Lq hconj
    (show MemLp f (ENNReal.ofReal 2) μ by simpa using hf)
    (show MemLp g (ENNReal.ofReal 2) μ by simpa using hg)
  have hhalf : (1 / 2 : ℝ) = (2 : ℝ)⁻¹ := one_div _
  have hcross : (∫ x, f x * g x ∂μ) ≤
      √(∫ x, f x ^ 2 ∂μ) * √(∫ x, g x ^ 2 ∂μ) := by
    have hp : Integrable (fun x => ‖f x‖ * ‖g x‖) μ := hf.norm.integrable_mul hg.norm
    refine (integral_mono hfg hp
      (fun x => by rw [← norm_mul, Real.norm_eq_abs]; exact le_abs_self _)).trans ?_
    simpa [Real.sqrt_eq_rpow, hhalf, Real.rpow_two, Real.norm_eq_abs, sq_abs] using hholder
  have hf_nonneg : 0 ≤ ∫ x, f x ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
  have hg_nonneg : 0 ≤ ∫ x, g x ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
  have hex : (fun x => (f x + g x) ^ 2) = fun x => f x ^ 2 + 2 * (f x * g x) + g x ^ 2 := by
    funext x
    ring
  have hmul : Integrable (fun x => 2 * (f x * g x)) μ := hfg.const_mul 2
  have hpart : Integrable (fun x => f x ^ 2 + 2 * (f x * g x)) μ := hf₂.add hmul
  rw [hex, integral_add hpart hg₂, integral_add hf₂ hmul,
    integral_const_mul, add_sq, Real.sq_sqrt hf_nonneg, Real.sq_sqrt hg_nonneg]
  linarith

private theorem square_domination {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℝ} (hf : Measurable f) (hg : Integrable (fun x => g x ^ 2) μ)
    {c : ℝ} (hc : 0 ≤ c) (hp : ∀ᵐ x ∂μ, ‖f x‖ ≤ c * ‖g x‖) :
    Integrable (fun x => f x ^ 2) μ ∧
      (∫ x, f x ^ 2 ∂μ) ≤ c ^ 2 * (∫ x, g x ^ 2 ∂μ) := by
  have hpow : ∀ᵐ x ∂μ, f x ^ 2 ≤ c ^ 2 * g x ^ 2 := by
    filter_upwards [hp] with x hx
    have hh := pow_le_pow_left₀ (norm_nonneg (f x)) hx 2
    simpa only [Real.norm_eq_abs, mul_pow, sq_abs] using hh
  have hright : Integrable (fun x => c ^ 2 * g x ^ 2) μ := hg.const_mul _
  have hleft : Integrable (fun x => f x ^ 2) μ := by
    refine hright.mono' (hf.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [hpow] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hx
  have hi := integral_mono_ae hleft hright hpow
  rw [integral_const_mul] at hi
  exact ⟨hleft, hi⟩

theorem replayedTerm28Variance {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [MeasurableSpace.CountablyGenerated A] (M : Model S A) (hM : M.Standing)
    (Cw CS' Cη : ℝ) (hCw : 0 < Cw) (hCS' : 0 < CS') (hCη : 0 < Cη)
    (hw : ∀ᵐ s ∂M.ν0b, M.w s ≤ Cw)
    (hS' : M.obsLaw.map (fun o => o.2.2.2) ≤ ENNReal.ofReal CS' • M.ν0b)
    (hη : ∀ᵐ x ∂(M.ν0b ⊗ₘ M.πb), M.η x.1 x.2 ≤ Cη)
    (wh : S → ℝ) (hwh : Measurable wh) (hwhb : ∀ s, 0 ≤ wh s ∧ wh s ≤ Cw)
    (qh : S × A → ℝ) (hqh : Measurable qh)
    (hqhb : ∀ x, 0 ≤ qh x ∧ qh x ≤ M.Rmax / (1 - M.γ)) :
    variance (fun o => M.ψ wh qh o - M.ψ M.w M.q o) M.obsLaw ≤
      2 * (Cη * M.Rmax / (1 - M.γ)) ^ 2 * M.normS (fun s => wh s - M.w s) ^ 2 +
        2 * (Cw * Cη * (1 + M.γ * √(CS' * Cη))) ^ 2 *
          M.normSA (fun x => qh x - M.q x) ^ 2 := by
  letI : IsProbabilityMeasure M.obsLaw := obs_prob M hM
  letI : IsMarkovKernel M.πe := hM.markov_πe
  letI : IsMarkovKernel M.πb := hM.markov_πb
  let O := S × A × ℝ × S
  let B := M.Rmax / (1 - M.γ)
  have hB : 0 ≤ B := div_nonneg hM.bounded.rmax_nonneg (sub_nonneg.mpr hM.γ_lt_one.le)
  have hBR : B * (1 - M.γ) = M.Rmax :=
    div_mul_cancel₀ _ (sub_ne_zero.mpr hM.γ_lt_one.ne')
  let sa (o : O) : S × A := (o.1, o.2.1)
  let sr (o : O) : ℝ := o.2.2.1
  let sn (o : O) : S := o.2.2.2
  let η (o : O) : ℝ := M.η (sa o).1 (sa o).2
  let ew (s : S) := wh s - M.w s
  let eq (x : S × A) := qh x - M.q x
  let ev (s : S) := M.vOf' qh s - M.v s
  let W (o : O) := ew o.1
  let Q (o : O) := -(eq (sa o))
  let V (o : O) := ev (sn o)
  let T (o : O) := sr o + M.γ * M.v (sn o) - M.q (sa o)
  let D₁ (o : O) := W o * η o * T o
  let D₂ (o : O) := wh o.1 * η o * (Q o + M.γ * V o)
  let sqInt (f : O → ℝ) : ℝ := ∫ o, f o ^ 2 ∂M.obsLaw
  obtain ⟨hqm, _, _⟩ := q_measurable_bounded M hM
  have hv : Measurable M.v ∧ ∀ s, 0 ≤ M.v s ∧ M.v s ≤ B :=
    eval_values M hM M.q hqm (q_interval M hM)
  obtain ⟨hvm, hvb⟩ := hv
  obtain ⟨hvhm, hvhb⟩ := eval_values M hM qh hqh hqhb
  have hwmeas : Measurable M.w :=
    (Measure.measurable_rnDeriv M.occ M.ν0b).ennreal_toReal
  have hewm : Measurable ew := hwh.sub hwmeas
  have heqm : Measurable eq := hqh.sub hqm
  have hsa : Measurable sa := by dsimp only [sa]; fun_prop
  have hsr : Measurable sr := by dsimp only [sr]; fun_prop
  have hsn : Measurable sn := by dsimp only [sn]; fun_prop
  have hEm : Measurable η :=
    (Kernel.measurable_rnDeriv M.πe M.πb).ennreal_toReal.comp hsa
  have hηO : ∀ᵐ o ∂M.obsLaw, η o ≤ Cη := by
    have hh : ∀ᵐ x ∂M.obsLaw.map sa, M.η x.1 x.2 ≤ Cη := by
      rw [obs_state_action M hM]
      exact hη
    exact ae_of_ae_map hsa.aemeasurable hh
  have hwO : ∀ᵐ o : O ∂M.obsLaw, M.w o.1 ≤ Cw := by
    have hh : ∀ᵐ s ∂M.obsLaw.map Prod.fst, M.w s ≤ Cw := by
      rw [obs_state M hM]
      exact hw
    exact ae_of_ae_map measurable_fst.aemeasurable hh
  have hWm : Measurable W := hewm.comp measurable_fst
  have hQm : Measurable Q := (heqm.comp hsa).neg
  have hVm : Measurable V := (hvhm.sub hvm).comp hsn
  have hTm : Measurable T := (hsr.add (measurable_const.mul (hvm.comp hsn))).sub (hqm.comp hsa)
  have hD₁m : Measurable D₁ := (hWm.mul hEm).mul hTm
  have hD₂m : Measurable D₂ :=
    ((hwh.comp measurable_fst).mul hEm).mul (hQm.add (measurable_const.mul hVm))
  have hW : MemLp W 2 M.obsLaw := MemLp.of_bound hWm.aestronglyMeasurable Cw (by
    filter_upwards [hwO] with o ho
    change ‖wh o.1 - M.w o.1‖ ≤ Cw
    rw [Real.norm_eq_abs]
    have hwpos : 0 ≤ M.w o.1 := ENNReal.toReal_nonneg
    exact abs_le.mpr ⟨by linarith [(hwhb o.1).1], by linarith [(hwhb o.1).2]⟩)
  have hQ : MemLp Q 2 M.obsLaw := MemLp.of_bound hQm.aestronglyMeasurable B (by
    refine Eventually.of_forall fun o => ?_
    change ‖-(qh (sa o) - M.q (sa o))‖ ≤ B
    rw [norm_neg, Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [(hqhb (sa o)).1, (q_interval M hM (sa o)).2],
      by linarith [(hqhb (sa o)).2, (q_interval M hM (sa o)).1]⟩)
  have hV : MemLp V 2 M.obsLaw := MemLp.of_bound hVm.aestronglyMeasurable B (by
    refine Eventually.of_forall fun o => ?_
    change ‖M.vOf' qh (sn o) - M.v (sn o)‖ ≤ B
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [(hvhb (sn o)).1, (hvb (sn o)).2],
      by linarith [(hvhb (sn o)).2, (hvb (sn o)).1]⟩)
  have hTD : ∀ᵐ o ∂M.obsLaw, ‖T o‖ ≤ B := by
    filter_upwards [obs_reward M hM] with o hr
    have hmul := mul_le_mul_of_nonneg_left (hvb (sn o)).2 hM.γ_nonneg
    have hmul0 := mul_nonneg hM.γ_nonneg (hvb (sn o)).1
    change sr o ∈ Set.Icc (0 : ℝ) M.Rmax at hr
    change ‖sr o + M.γ * M.v (sn o) - M.q (sa o)‖ ≤ B
    rw [Real.norm_eq_abs]
    refine abs_le.mpr ⟨by linarith [hr.1, (q_interval M hM (sa o)).2], ?_⟩
    nlinarith [hr.2, (q_interval M hM (sa o)).1]
  have hηpos (o : O) : 0 ≤ η o := ENNReal.toReal_nonneg
  have h₁pt : ∀ᵐ o ∂M.obsLaw, ‖D₁ o‖ ≤ (Cη * B) * ‖W o‖ := by
    filter_upwards [hηO, hTD] with o he ht
    dsimp only [D₁]
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (hηpos o)]
    calc
      _ = (η o * ‖T o‖) * ‖W o‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul he ht (norm_nonneg _) hCη.le) (norm_nonneg _)
  let Z (o : O) := Q o + M.γ * V o
  have hZ : MemLp Z 2 M.obsLaw := hQ.add (hV.const_mul M.γ)
  have h₂pt : ∀ᵐ o ∂M.obsLaw, ‖D₂ o‖ ≤ (Cw * Cη) * ‖Z o‖ := by
    filter_upwards [hηO] with o ho
    change ‖(wh o.1 * η o) * Z o‖ ≤ _
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (hwhb o.1).1, Real.norm_of_nonneg (hηpos o)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (hwhb o.1).2 ho (hηpos o) hCw.le) (norm_nonneg _)
  obtain ⟨hD₁i, h₁⟩ := square_domination hD₁m hW.integrable_sq (mul_nonneg hCη.le hB) h₁pt
  obtain ⟨hD₂i, h₂⟩ := square_domination hD₂m hZ.integrable_sq (mul_nonneg hCw.le hCη.le) h₂pt
  have heW : sqInt W = M.normS ew ^ 2 := by
    change (∫ o : O, ew o.1 ^ 2 ∂M.obsLaw) = _
    rw [← integral_map measurable_fst.aemeasurable (hewm.pow_const 2).aestronglyMeasurable,
      obs_state M hM, Model.normS, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
  have hQroot : √(sqInt Q) = M.normSA eq := by
    change √(∫ o, (-(eq (sa o))) ^ 2 ∂M.obsLaw) = _
    simp only [neg_sq]
    rw [← integral_map hsa.aemeasurable (heqm.pow_const 2).aestronglyMeasurable,
      obs_state_action M hM]
    rfl
  have hVroot : √(sqInt V) ≤ √(CS' * Cη) * M.normSA eq :=
    accepted_jensen M hM CS' Cη hCS' hCη hS' hη qh hqh
      ⟨B, fun x => by rw [abs_of_nonneg (hqhb x).1]; exact (hqhb x).2⟩
  have hVscaled : √(sqInt (fun o => M.γ * V o)) = M.γ * √(sqInt V) := by
    simp only [sqInt, mul_pow, integral_const_mul, Real.sqrt_mul (sq_nonneg M.γ),
      Real.sqrt_sq hM.γ_nonneg]
  have hqnorm : 0 ≤ M.normSA eq := Real.sqrt_nonneg _
  have hZbound : sqInt Z ≤ ((1 + M.γ * √(CS' * Cη)) * M.normSA eq) ^ 2 := by
    refine (square_add_integral hQ (hV.const_mul M.γ)).trans ?_
    change (√(sqInt Q) + √(sqInt (fun o => M.γ * V o))) ^ 2 ≤ _
    rw [hQroot, hVscaled]
    apply pow_le_pow_left₀ (add_nonneg hqnorm (mul_nonneg hM.γ_nonneg (Real.sqrt_nonneg _)))
    calc
      _ ≤ M.normSA eq + M.γ * (√(CS' * Cη) * M.normSA eq) :=
        add_le_add_right (mul_le_mul_of_nonneg_left hVroot hM.γ_nonneg) _
      _ = _ := by ring
  let shift := (1 - M.γ) * ((∫ s, M.vOf' qh s ∂M.ν0e) - ∫ s, M.v s ∂M.ν0e)
  have he :
      (fun o => M.ψ wh qh o - M.ψ M.w M.q o) = fun o => (D₁ o + D₂ o) + shift := by
    funext o
    unfold Model.ψ
    dsimp only [D₁, D₂, W, Q, V, T, η, ew, eq, ev, shift, sa, sr, sn]
    have hval : M.vOf' M.q = M.v := rfl
    rw [hval]
    ring
  have hsumMeas : AEStronglyMeasurable (fun o => D₁ o + D₂ o) M.obsLaw :=
    (hD₁m.add hD₂m).aestronglyMeasurable
  rw [he, variance_add_const hsumMeas shift]
  have hpoint (o : O) : (D₁ o + D₂ o) ^ 2 ≤ 2 * D₁ o ^ 2 + 2 * D₂ o ^ 2 := by
    nlinarith [sq_nonneg (D₁ o - D₂ o)]
  have hmajor : Integrable (fun o => 2 * D₁ o ^ 2 + 2 * D₂ o ^ 2) M.obsLaw :=
    (hD₁i.const_mul 2).add (hD₂i.const_mul 2)
  have hminor : Integrable (fun o => (D₁ o + D₂ o) ^ 2) M.obsLaw :=
    hmajor.mono' ((hD₁m.add hD₂m).pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun o => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpoint o)
  have hsum := integral_mono hminor hmajor hpoint
  have hleft : Integrable (fun o => 2 * D₁ o ^ 2) M.obsLaw := hD₁i.const_mul 2
  have hright : Integrable (fun o => 2 * D₂ o ^ 2) M.obsLaw := hD₂i.const_mul 2
  rw [integral_add hleft hright, integral_const_mul, integral_const_mul] at hsum
  refine (variance_le_expectation_sq hsumMeas).trans (hsum.trans ?_)
  have h₁' : sqInt D₁ ≤ (Cη * B) ^ 2 * sqInt W := h₁
  have h₂' : sqInt D₂ ≤ (Cw * Cη) ^ 2 * sqInt Z := h₂
  change 2 * sqInt D₁ + 2 * sqInt D₂ ≤ _
  rw [heW] at h₁'
  calc
    _ ≤ 2 * ((Cη * B) ^ 2 * M.normS ew ^ 2) +
        2 * ((Cw * Cη) ^ 2 * (((1 + M.γ * √(CS' * Cη)) * M.normSA eq) ^ 2)) :=
      add_le_add (mul_le_mul_of_nonneg_left h₁' (by norm_num)) (mul_le_mul_of_nonneg_left
        (h₂'.trans (mul_le_mul_of_nonneg_left hZbound (sq_nonneg _))) (by norm_num))
    _ = _ := by simp only [B, ew, eq, mul_div_assoc, mul_pow]; ring

end OffPolicyDRL.CrossFit


namespace OffPolicyDRL.CrossFit

/-- A jointly measurable family of fitted nuisances gives a jointly measurable score. -/
theorem frozenScore_jointMeasurable {S A T : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [MeasurableSpace T] [MeasurableSpace.CountablyGenerated A] (M : Model S A) (hM : M.Standing)
    (W : T → S → ℝ) (Q : T → S × A → ℝ)
    (hW : Measurable (Function.uncurry W)) (hQ : Measurable (Function.uncurry Q)) :
    Measurable (fun p : T × (S × A × ℝ × S) => M.ψ (W p.1) (Q p.1) p.2) := by
  letI : IsMarkovKernel M.πe := hM.markov_πe
  letI : IsMarkovKernel M.πb := hM.markov_πb
  letI : IsProbabilityMeasure M.ν0e := hM.prob_ν0e
  let κ : Kernel (T × S) A := M.πe.comap Prod.snd measurable_snd
  have hQ' : Measurable (fun p : (T × S) × A => Q p.1.1 (p.1.2, p.2)) :=
    hQ.comp (by fun_prop : Measurable (fun p : (T × S) × A => (p.1.1, (p.1.2, p.2))))
  have hV : Measurable (fun p : T × S => M.vOf' (Q p.1) p.2) := by
    simpa only [κ, Model.vOf', MDP.vOf, Kernel.comap_apply] using
      (hQ'.stronglyMeasurable.integral_kernel_prod_right' (κ := κ)).measurable
  have anchor : Measurable (fun t => ∫ s, M.vOf' (Q t) s ∂M.ν0e) :=
    (hV.stronglyMeasurable.integral_prod_right' (ν := M.ν0e)).measurable
  have wm : Measurable (fun p : T × (S × A × ℝ × S) => W p.1 p.2.1) :=
    hW.comp (by fun_prop : Measurable (fun p : T × (S × A × ℝ × S) => (p.1, p.2.1)))
  have qm : Measurable (fun p : T × (S × A × ℝ × S) => Q p.1 (p.2.1, p.2.2.1)) :=
    hQ.comp (by fun_prop : Measurable (fun p : T × (S × A × ℝ × S) => (p.1, (p.2.1, p.2.2.1))))
  have vm : Measurable (fun p : T × (S × A × ℝ × S) => M.vOf' (Q p.1) p.2.2.2.2) :=
    hV.comp (by fun_prop : Measurable (fun p : T × (S × A × ℝ × S) => (p.1, p.2.2.2.2)))
  have em : Measurable (fun p : T × (S × A × ℝ × S) => M.η p.2.1 p.2.2.1) :=
    (Kernel.measurable_rnDeriv M.πe M.πb).ennreal_toReal.comp
      (by fun_prop : Measurable (fun p : T × (S × A × ℝ × S) => (p.2.1, p.2.2.1)))
  have rm : Measurable (fun p : T × (S × A × ℝ × S) => p.2.2.2.1) := by fun_prop
  exact (measurable_const.mul (anchor.comp measurable_fst)).add
    ((wm.mul em).mul ((rm.add (measurable_const.mul vm)).sub qm))

/-- A frozen score is square integrable under the exact observation law. The
anchor is a fixed real number at each frozen training tuple. -/
theorem frozenScore_memLp {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [MeasurableSpace.CountablyGenerated A] (M : Model S A) (hM : M.Standing)
    (Cw Cη : ℝ) (hCw : 0 ≤ Cw) (hCη : 0 ≤ Cη)
    (hη : ∀ᵐ x ∂(M.ν0b ⊗ₘ M.πb), M.η x.1 x.2 ≤ Cη)
    (W : S → ℝ) (Q : S × A → ℝ) (hW : Measurable W) (hQ : Measurable Q)
    (hWb : ∀ᵐ s ∂M.ν0b, 0 ≤ W s ∧ W s ≤ Cw)
    (hQb : ∀ x, 0 ≤ Q x ∧ Q x ≤ M.Rmax / (1 - M.γ)) : MemLp (M.ψ W Q) 2 M.obsLaw := by
  letI : IsProbabilityMeasure M.obsLaw := obs_prob M hM
  let X := S × A × ℝ × S
  let sa (o : X) : S × A := (o.1, o.2.1)
  have hsa : Measurable sa := by dsimp [sa]; fun_prop
  let B := M.Rmax / (1 - M.γ)
  have hB : 0 ≤ B := div_nonneg hM.bounded.rmax_nonneg (sub_nonneg.mpr hM.γ_lt_one.le)
  have hv := (eval_values M hM Q hQ hQb).2
  have hψ : Measurable (M.ψ W Q) := by
    have h := frozenScore_jointMeasurable M hM (fun _ : Unit => W) (fun _ : Unit => Q)
      (hW.comp measurable_snd) (hQ.comp measurable_snd)
    exact h.comp (measurable_const.prodMk measurable_id : Measurable (fun o : X => ((), o)))
  have hw : ∀ᵐ o : X ∂M.obsLaw, 0 ≤ W o.1 ∧ W o.1 ≤ Cw := by
    have h : ∀ᵐ s ∂M.obsLaw.map Prod.fst, 0 ≤ W s ∧ W s ≤ Cw := by
      rwa [obs_state M hM]
    exact ae_of_ae_map measurable_fst.aemeasurable h
  have he : ∀ᵐ o : X ∂M.obsLaw, M.η (sa o).1 (sa o).2 ≤ Cη := by
    have h : ∀ᵐ x ∂M.obsLaw.map sa, M.η x.1 x.2 ≤ Cη := by
      change ∀ᵐ x ∂M.obsLaw.map (fun o => (o.1, o.2.1)), M.η x.1 x.2 ≤ Cη
      rwa [obs_state_action M hM]
    exact ae_of_ae_map hsa.aemeasurable h
  let C := (1 - M.γ) * ∫ s, M.vOf' Q s ∂M.ν0e
  let D := M.Rmax + M.γ * B + B
  refine MemLp.of_bound hψ.aestronglyMeasurable (‖C‖ + (Cw * Cη) * D) ?_
  filter_upwards [hw, he, obs_reward M hM] with o how hoe hor
  let v := M.vOf' Q o.2.2.2
  let r := o.2.2.1
  let z := r + M.γ * v - Q (sa o)
  have hη0 : 0 ≤ M.η (sa o).1 (sa o).2 := ENNReal.toReal_nonneg
  have hγv : M.γ * v ≤ M.γ * B :=
    mul_le_mul_of_nonneg_left (hv o.2.2.2).2 hM.γ_nonneg
  have hγv0 : 0 ≤ M.γ * v := mul_nonneg hM.γ_nonneg (hv o.2.2.2).1
  have hz : ‖z‖ ≤ D := by
    rw [Real.norm_eq_abs, abs_le]
    have hq0 := (hQb (sa o)).1
    have hqB : Q (sa o) ≤ B := (hQb (sa o)).2
    change r ∈ Set.Icc (0 : ℝ) M.Rmax at hor
    dsimp [z, D]
    constructor <;> linarith [hor.1, hor.2, hM.bounded.rmax_nonneg, hB,
      mul_nonneg hM.γ_nonneg hB]
  change ‖C + (W o.1 * M.η (sa o).1 (sa o).2) * z‖ ≤ _
  refine (norm_add_le _ _).trans (add_le_add (le_refl _) ?_)
  rw [norm_mul, norm_mul, Real.norm_of_nonneg how.1, Real.norm_of_nonneg hη0]
  exact mul_le_mul (mul_le_mul how.2 hoe hη0 hCw) hz (norm_nonneg _) (mul_nonneg hCw hCη)

theorem frozen_true_q_measurable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : Model S A) (hM : M.Standing) : Measurable M.q :=
  (q_measurable_bounded M hM).1

theorem frozen_true_q_bounds {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : Model S A) (hM : M.Standing) (x : S × A) :
    0 ≤ M.q x ∧ M.q x ≤ M.Rmax / (1 - M.γ) := q_interval M hM x

theorem frozen_obs_probability {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : Model S A) (hM : M.Standing) : IsProbabilityMeasure M.obsLaw := obs_prob M hM

end OffPolicyDRL.CrossFit
end FrozenScorePacket

section FoldProductPacket
set_option autoImplicit false
open MeasureTheory ProbabilityTheory

namespace OffPolicyDRL.CrossFit

theorem foldIdx_injective (j : Fin 2) (n : ℕ) : Function.Injective (foldIdx j n) := by
  intro a b hab
  apply Fin.ext
  exact Nat.add_left_cancel hab

theorem foldIdx_ne_other (j : Fin 2) (n : ℕ)
    (k : Fin (foldSize j n)) (l : Fin (foldSize (1 - j) n)) :
    foldIdx j n k ≠ foldIdx (1 - j) n l := by
  fin_cases j
  · intro h
    change foldIdx 0 n k = foldIdx 1 n l at h
    have hk := k.isLt
    simp [foldIdx, foldSize] at h hk
    omega
  · intro h
    change foldIdx 1 n k = foldIdx 0 n l at h
    have hl := l.isLt
    change l.val < foldSize 0 n at hl
    simp [foldIdx, foldSize] at h hl
    omega

theorem indep_finite_blocks {Ω X I J : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [Fintype I] [Fintype J] {μ : Measure Ω}
    (W : ℕ → Ω → X) (hW : ∀ n, Measurable (W n)) (hInd : iIndepFun W μ)
    (a : I → ℕ) (b : J → ℕ) (hdisj : ∀ i j, a i ≠ b j) :
    IndepFun (fun ω i => W (a i) ω) (fun ω j => W (b j) ω) μ := by
  let left := Finset.univ.image a
  let right := Finset.univ.image b
  have hl (i : I) : a i ∈ left := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  have hr (i : J) : b i ∈ right := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  have hd : Disjoint left right := Finset.disjoint_left.mpr (by
    intro x hx hy
    obtain ⟨i, _, ex⟩ := Finset.mem_image.mp hx
    obtain ⟨j, _, ey⟩ := Finset.mem_image.mp hy
    exact hdisj i j (ex.trans ey.symm))
  let fa (z : (i : left) → X) (i : I) := z ⟨a i, hl i⟩
  let fb (z : (i : right) → X) (i : J) := z ⟨b i, hr i⟩
  have hfa : Measurable fa := measurable_pi_lambda _ (fun _ => measurable_pi_apply _)
  have hfb : Measurable fb := measurable_pi_lambda _ (fun _ => measurable_pi_apply _)
  have h := iIndepFun.indepFun_finset left right hd hInd hW
  exact h.comp hfa hfb

theorem heldOut_product_law {S A Ω : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (O : ℕ → Ω → S × A × ℝ × S) (hO : ∀ i, Measurable (O i)) (hind : iIndepFun O μ)
    (ν : Measure (S × A × ℝ × S)) (hlaw : ∀ i, HasLaw (O i) ν μ) (j : Fin 2) (n : ℕ) :
    μ.map (fun ω => (foldData O j n ω, foldData O (1 - j) n ω)) =
      (μ.map (foldData O j n)).prod
        (Measure.pi fun _ : Fin (foldSize (1 - j) n) => ν) := by
  have ha : Measurable (foldData O j n) :=
    measurable_pi_lambda _ (fun i => hO (foldIdx j n i))
  have hb : Measurable (foldData O (1 - j) n) :=
    measurable_pi_lambda _ (fun i => hO (foldIdx (1 - j) n i))
  have hd : IndepFun (foldData O j n) (foldData O (1 - j) n) μ :=
    indep_finite_blocks O hO hind (foldIdx j n) (foldIdx (1 - j) n) (foldIdx_ne_other j n)
  have hi := hind.precomp (foldIdx_injective (1 - j) n)
  have hm := (iIndepFun_iff_map_fun_eq_pi_map
    (fun i : Fin (foldSize (1 - j) n) => (hO (foldIdx (1 - j) n i)).aemeasurable)).mp hi
  change μ.map (foldData O (1 - j) n) =
    Measure.pi (fun i : Fin (foldSize (1 - j) n) => μ.map (O (foldIdx (1 - j) n i))) at hm
  rw [hd.map_prod_eq_prod_map_map ha.aemeasurable hb.aemeasurable, hm]
  congr 1
  congr 1
  funext i
  exact (hlaw (foldIdx (1 - j) n i)).map_eq

example : foldSize (0 : Fin 2) 1 = 0 ∧
    ((List.ofFn (foldIdx (1 : Fin 2) 5)) : List ℕ) = [2, 3, 4] := by decide

end OffPolicyDRL.CrossFit
end FoldProductPacket

section FoldMomentPacket
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace OffPolicyDRL.CrossFit

noncomputable def centeredFold {X : Type*} [MeasurableSpace X] (ν : Measure X)
    (n : ℕ) (f : X → ℝ) (z : Fin n → X) : ℝ :=
  (√(n : ℝ))⁻¹ * ∑ k, (f (z k) - ∫ x, f x ∂ν)

theorem centeredFold_measurable {X : Type*} [MeasurableSpace X] (ν : Measure X)
    (n : ℕ) {f : X → ℝ} (hf : Measurable f) : Measurable (centeredFold ν n f) := by
  unfold centeredFold
  fun_prop

theorem centeredFold_L2 {X : Type*} [MeasurableSpace X] (ν : Measure X) [IsProbabilityMeasure ν]
    (n : ℕ) {f : X → ℝ} (hf : MemLp f 2 ν) :
    MemLp (centeredFold ν n f) 2 (Measure.pi (fun _ : Fin n => ν)) := by
  let C := ∫ x, f x ∂ν
  let g (k : Fin n) (z : Fin n → X) := f (z k) - C
  have hg : ∀ k, MemLp (g k) 2 (Measure.pi (fun _ : Fin n => ν)) := fun k =>
    (hf.sub (memLp_const C)).comp_measurePreserving
      (measurePreserving_eval (fun _ : Fin n => ν) k)
  have hs := memLp_finsetSum' (univ : Finset (Fin n)) (fun k _ => hg k)
  have hs' := hs.const_mul ((√(n : ℝ))⁻¹)
  have e : (∑ k : Fin n, g k) = (fun z : Fin n → X => ∑ k, g k z) :=
    funext (fun z => Finset.sum_apply z Finset.univ g)
  rw [e] at hs'
  exact hs' 

theorem centeredFold_mean {X : Type*} [MeasurableSpace X] (ν : Measure X) [IsProbabilityMeasure ν]
    (n : ℕ) {f : X → ℝ} (hf : MemLp f 2 ν) :
    ∫ z, centeredFold ν n f z ∂Measure.pi (fun _ : Fin n => ν) = 0 := by
  let C := ∫ x, f x ∂ν
  let g (x : X) := f x - C
  have hfg : MemLp g 2 ν := hf.sub (memLp_const C)
  have hI : Integrable g ν := hfg.integrable (by norm_num)
  have hg : ∫ x, g x ∂ν = 0 := by
    unfold g
    rw [integral_sub (hf.integrable (by norm_num)) (integrable_const C)]
    simp [C, measureReal_def]
  change (∫ z : Fin n → X, (√(n : ℝ))⁻¹ * ∑ k, g (z k) ∂Measure.pi (fun _ => ν)) = 0
  rw [integral_const_mul, integral_finsetSum _]
  · simp only [integral_comp_eval (μ := fun _ : Fin n => ν) hfg.aestronglyMeasurable, hg,
      sum_const_zero, mul_zero]
  · intro i _
    exact integrable_comp_eval (μ := fun _ : Fin n => ν) (i := i) hI

theorem centeredFold_variance {X : Type*} [MeasurableSpace X] (ν : Measure X) [IsProbabilityMeasure ν]
    (n : ℕ) (hn : 0 < n) {f : X → ℝ} (hf : MemLp f 2 ν) :
    variance (centeredFold ν n f) (Measure.pi (fun _ : Fin n => ν)) = variance f ν := by
  let C := ∫ x, f x ∂ν
  let g (x : X) := f x - C
  have hfg : MemLp g 2 ν := hf.sub (memLp_const C)
  have hs : variance (fun z : Fin n → X => ∑ k, g (z k)) (Measure.pi (fun _ => ν)) =
      ∑ _ : Fin n, variance g ν := by
    have e : (∑ i : Fin n, fun z : Fin n → X => g (z i)) = (fun z => ∑ i, g (z i)) := by
      funext z
      exact Finset.sum_apply z Finset.univ (fun i : Fin n => fun w : Fin n → X => g (w i))
    rw [← e]
    exact variance_sum_pi (μ := fun _ : Fin n => ν) (X := fun _ => g) (fun _ => hfg)
  have hg : variance g ν = variance f ν := by
    change variance (fun x => f x - C) ν = _
    exact variance_sub_const hf.aestronglyMeasurable C
  unfold centeredFold
  change variance (fun z : Fin n → X => (√(n : ℝ))⁻¹ * ∑ k, g (z k)) _ = _
  rw [variance_const_mul, hs, hg, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    inv_pow, Real.sq_sqrt (Nat.cast_nonneg n), ← mul_assoc]
  have hnr : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [inv_mul_cancel₀ hnr.ne', one_mul]

theorem centeredFold_tail {X : Type*} [MeasurableSpace X] (ν : Measure X) [IsProbabilityMeasure ν]
    (n : ℕ) (hn : 0 < n) {f : X → ℝ} (hf : MemLp f 2 ν) {r : ℝ} (hr : 0 < r) :
    (Measure.pi (fun _ : Fin n => ν)) {z | r ≤ |centeredFold ν n f z|} ≤
      ENNReal.ofReal (variance f ν / r ^ 2) := by
  have h := meas_ge_le_variance_div_sq (centeredFold_L2 ν n hf) hr
  rw [centeredFold_mean ν n hf, centeredFold_variance ν n hn hf] at h
  simpa only [sub_zero] using h

end OffPolicyDRL.CrossFit
end FoldMomentPacket

section FoldTailPacket
set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace OffPolicyDRL.CrossFit

theorem product_tail_bound {T X : Type*} [MeasurableSpace T] [MeasurableSpace X]
    (α : Measure T) (β : Measure X) [IsProbabilityMeasure α] [IsProbabilityMeasure β]
    {G : Set T} (hG : MeasurableSet G) {E : Set (T × X)} (hE : MeasurableSet E)
    (c : ℝ≥0∞) (h : ∀ t ∈ G, β (Prod.mk t ⁻¹' E) ≤ c) :
    (α.prod β) E ≤ α Gᶜ + c := by
  classical
  rw [Measure.prod_apply hE]
  calc
    _ ≤ ∫⁻ t, c + Gᶜ.indicator (fun _ => (1 : ℝ≥0∞)) t ∂α := by
      refine lintegral_mono fun t => ?_
      by_cases ht : t ∈ G
      · simpa [ht] using h t ht
      · have hβ : β (Prod.mk t ⁻¹' E) ≤ (1 : ℝ≥0∞) := by
          simpa using (measure_mono (μ := β) (Set.subset_univ (Prod.mk t ⁻¹' E)))
        exact hβ.trans (by simpa [ht] using (le_add_self : (1 : ℝ≥0∞) ≤ c + 1))
    _ = _ := by
      rw [lintegral_add_left measurable_const, lintegral_const, lintegral_indicator_const hG.compl]
      simp [add_comm]

theorem heldOut_centered_tail {T X : Type*} [MeasurableSpace T] [MeasurableSpace X]
    (α : Measure T) (ν : Measure X) [IsProbabilityMeasure α] [IsProbabilityMeasure ν]
    (n : ℕ) (hn : 0 < n) (F : T → X → ℝ) (hF : Measurable (Function.uncurry F))
    (G : Set T) (hG : MeasurableSet G) (B r : ℝ) (hr : 0 < r)
    (hb : ∀ t ∈ G, MemLp (F t) 2 ν ∧ variance (F t) ν ≤ B) :
    (α.prod (Measure.pi (fun _ : Fin n => ν)))
      {p : T × (Fin n → X) | r ≤ |centeredFold ν n (F p.1) p.2|} ≤
      α Gᶜ + ENNReal.ofReal (B / r ^ 2) := by
  let Y (p : T × (Fin n → X)) := centeredFold ν n (F p.1) p.2
  have hcenter : Measurable (fun t => ∫ x, F t x ∂ν) :=
    (hF.stronglyMeasurable.integral_prod_right' (ν := ν)).measurable
  have hEval (k : Fin n) : Measurable (fun p : T × (Fin n → X) => F p.1 (p.2 k)) :=
    hF.comp (measurable_fst.prodMk ((measurable_pi_apply k).comp measurable_snd))
  have hY : Measurable Y := by
    change Measurable (fun p : T × (Fin n → X) =>
      (√(n : ℝ))⁻¹ * ∑ k, (F p.1 (p.2 k) - ∫ x, F p.1 x ∂ν))
    exact measurable_const.mul (Finset.measurable_sum Finset.univ
      (fun k _ => (hEval k).sub (hcenter.comp measurable_fst)))
  refine product_tail_bound α _ hG
    (show MeasurableSet {p : T × (Fin n → X) | r ≤ |Y p|} from measurableSet_le measurable_const hY.abs)
    _ ?_
  intro t ht
  have row := centeredFold_tail ν n hn (hb t ht).1 hr
  exact row.trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (hb t ht).2 (sq_nonneg r)))

end OffPolicyDRL.CrossFit
end FoldTailPacket

section ConcentrationPacket
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace OffPolicyDRL.CrossFit

private theorem arbitrarilySmallFoldBound (K r : ℝ) (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ ENNReal.ofReal (K * d ^ 2 / r ^ 2) < ε := by
  have hf : Continuous (fun d : ℝ => ENNReal.ofReal (K * d ^ 2 / r ^ 2)) :=
    ENNReal.continuous_ofReal.comp (by fun_prop)
  have ht : Tendsto (fun d : ℝ => ENNReal.ofReal (K * d ^ 2 / r ^ 2)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hh : ContinuousWithinAt (fun d : ℝ => ENNReal.ofReal (K * d ^ 2 / r ^ 2))
        (Set.Ioi 0) 0 := hf.continuousAt.continuousWithinAt
    simpa [ContinuousWithinAt] using hh
  have hp : ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ), 0 < d := self_mem_nhdsWithin
  exact (hp.and (ht.eventually_lt_const hε)).exists

private theorem measurable_centeredFold_prod {T X : Type*} [MeasurableSpace T] [MeasurableSpace X]
    (ν : Measure X) [IsProbabilityMeasure ν] (k : ℕ) (F : T → X → ℝ)
    (hF : Measurable (Function.uncurry F)) :
    Measurable (fun p : T × (Fin k → X) => centeredFold ν k (F p.1) p.2) := by
  have hcenter : Measurable (fun t => ∫ x, F t x ∂ν) :=
    (hF.stronglyMeasurable.integral_prod_right' (ν := ν)).measurable
  have hEval (i : Fin k) : Measurable (fun p : T × (Fin k → X) => F p.1 (p.2 i)) :=
    hF.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
  change Measurable (fun p : T × (Fin k → X) =>
    (√(k : ℝ))⁻¹ * ∑ i, (F p.1 (p.2 i) - ∫ x, F p.1 x ∂ν))
  exact measurable_const.mul (Finset.measurable_sum Finset.univ
    (fun i _ => (hEval i).sub (hcenter.comp measurable_fst)))

/-- Plug an L² error bound into the independent held-out finite-fold tail bound. -/
theorem heldOut_convergesInMeasure
    {S A Ω : Type*} [MeasurableSpace S] [MeasurableSpace A] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (ν : Measure (S × A × ℝ × S)) [IsProbabilityMeasure ν]
    (O : ℕ → Ω → S × A × ℝ × S) (hO : ∀ i, Measurable (O i)) (hind : iIndepFun O μ)
    (hlaw : ∀ i, HasLaw (O i) ν μ) (j : Fin 2)
    (F : (n : ℕ) → (Fin (foldSize j n) → S × A × ℝ × S) → (S × A × ℝ × S) → ℝ)
    (a b : (n : ℕ) → (Fin (foldSize j n) → S × A × ℝ × S) → ℝ)
    (hF : ∀ n, Measurable (Function.uncurry (F n)))
    (ha : ∀ n, Measurable (a n)) (hb : ∀ n, Measurable (b n))
    (hLp : ∀ n t, MemLp (F n t) 2 ν)
    (K₁ K₂ : ℝ) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (hvar : ∀ n t, variance (F n t) ν ≤ K₁ * (a n t) ^ 2 + K₂ * (b n t) ^ 2)
    (ha0 : TendstoInMeasure μ (fun n ω => a n (foldData O j n ω)) atTop (fun _ => 0))
    (hb0 : TendstoInMeasure μ (fun n ω => b n (foldData O j n ω)) atTop (fun _ => 0)) :
    TendstoInMeasure μ (fun n ω => centeredFold ν (foldSize (1 - j) n)
      (F n (foldData O j n ω)) (foldData O (1 - j) n ω)) atTop (fun _ => 0) := by
  rw [tendstoInMeasure_iff_norm] at ha0 hb0 ⊢
  intro r hr
  simp only [sub_zero, Real.norm_eq_abs] at ha0 hb0 ⊢
  refine ENNReal.tendsto_nhds_zero.mpr (fun ε hε => ?_)
  obtain ⟨d, hd, hsmall⟩ := arbitrarilySmallFoldBound (K₁ + K₂) r ε hε
  let c := ENNReal.ofReal ((K₁ + K₂) * d ^ 2 / r ^ 2)
  have ht := (ha0 d hd).add (hb0 d hd)
  have ht' := ht.add (tendsto_const_nhds (x := c) (f := (atTop : Filter ℕ)))
  have he := ht'.eventually_lt_const (show (0 : ℝ≥0∞) + 0 + c < ε by simpa [c] using hsmall)
  filter_upwards [he] with n hn
  let α := μ.map (foldData O j n)
  have htrain : Measurable (foldData O j n) := measurable_pi_lambda _ (fun k => hO (foldIdx j n k))
  have htest : Measurable (foldData O (1 - j) n) :=
    measurable_pi_lambda _ (fun k => hO (foldIdx (1 - j) n k))
  haveI : IsProbabilityMeasure α := Measure.isProbabilityMeasure_map htrain.aemeasurable
  let G := {t | |a n t| < d ∧ |b n t| < d}
  have hG : MeasurableSet G :=
    (measurableSet_lt (ha n).abs measurable_const).inter (measurableSet_lt (hb n).abs measurable_const)
  have hbad : α Gᶜ ≤ μ {ω | d ≤ |a n (foldData O j n ω)|} + μ {ω | d ≤ |b n (foldData O j n ω)|} := by
    change (μ.map (foldData O j n)) Gᶜ ≤ _
    rw [Measure.map_apply htrain hG.compl]
    have hsub : (foldData O j n) ⁻¹' Gᶜ ⊆
        {ω | d ≤ |a n (foldData O j n ω)|} ∪ {ω | d ≤ |b n (foldData O j n ω)|} := by
      intro ω hω
      change ¬ (|a n (foldData O j n ω)| < d ∧ |b n (foldData O j n ω)| < d) at hω
      exact (not_and_or.mp hω).imp le_of_not_gt le_of_not_gt
    exact (measure_mono hsub).trans (measure_union_le _ _)
  by_cases hk : foldSize (1 - j) n = 0
  · have hs : {ω | r ≤ |centeredFold ν (foldSize (1 - j) n)
        (F n (foldData O j n ω)) (foldData O (1 - j) n ω)|} = ∅ := by
      ext ω
      simp [centeredFold, hk, not_le.mpr hr]
    rw [hs, measure_empty]
    exact zero_le
  · let E := {p : (Fin (foldSize j n) → S × A × ℝ × S) ×
        (Fin (foldSize (1 - j) n) → S × A × ℝ × S) |
        r ≤ |centeredFold ν (foldSize (1 - j) n) (F n p.1) p.2|}
    have hEm : MeasurableSet E := measurableSet_le measurable_const
      (measurable_centeredFold_prod ν _ (F n) (hF n)).abs
    have hpush := heldOut_product_law O hO hind ν hlaw j n
    have heq : μ {ω | r ≤ |centeredFold ν (foldSize (1 - j) n)
        (F n (foldData O j n ω)) (foldData O (1 - j) n ω)|} =
        (α.prod (Measure.pi (fun _ : Fin (foldSize (1 - j) n) => ν))) E := by
      change μ ((fun ω => (foldData O j n ω, foldData O (1 - j) n ω)) ⁻¹' E) = _
      rw [← hpush, Measure.map_apply (htrain.prodMk htest) hEm]
    have hrow (t) (ht : t ∈ G) : MemLp (F n t) 2 ν ∧
        variance (F n t) ν ≤ (K₁ + K₂) * d ^ 2 := by
      change |a n t| < d ∧ |b n t| < d at ht
      have hsa : (a n t) ^ 2 ≤ d ^ 2 := by
        rw [← sq_abs (a n t)]
        exact pow_le_pow_left₀ (abs_nonneg _) ht.1.le 2
      have hsb : (b n t) ^ 2 ≤ d ^ 2 := by
        rw [← sq_abs (b n t)]
        exact pow_le_pow_left₀ (abs_nonneg _) ht.2.le 2
      refine ⟨hLp n t, (hvar n t).trans ?_⟩
      rw [add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hsa hK₁) (mul_le_mul_of_nonneg_left hsb hK₂)
    rw [heq]
    refine (heldOut_centered_tail α ν _ (Nat.pos_of_ne_zero hk) (F n) (hF n) G hG _ r hr hrow).trans ?_
    exact ((add_le_add hbad (le_refl c)).trans hn.le)

end OffPolicyDRL.CrossFit
end ConcentrationPacket

section TermProofPacket
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace OffPolicyDRL.CrossFit

theorem _root_.accepted_held_out_concentration {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [MeasurableSpace.CountablyGenerated A] (M : Model S A) (hM : M.Standing)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (O : ℕ → Ω → S × A × ℝ × S) (hO : ∀ i, Measurable (O i)) (hind : iIndepFun O μ)
    (hlaw : ∀ i, HasLaw (O i) M.obsLaw μ)
    (L : Learners S A) (hL : L.IsMeasurable)
    (Cw CS' Cη : ℝ) (hCw : 0 < Cw) (hCS' : 0 < CS') (hCη : 0 < Cη)
    (h6a_w : ∀ᵐ s ∂M.ν0b, M.w s ≤ Cw)
    (h6a_S' : M.obsLaw.map (fun o => o.2.2.2) ≤ ENNReal.ofReal CS' • M.ν0b)
    (hη : ∀ᵐ x ∂(M.ν0b ⊗ₘ M.πb), M.η x.1 x.2 ≤ Cη)
    (j : Fin 2)
    (h6b_q : ∀ n ω x, 0 ≤ qhat L O j n ω x ∧ qhat L O j n ω x ≤ M.Rmax / (1 - M.γ))
    (h6b_w : ∀ n ω s, 0 ≤ what L O j n ω s ∧ what L O j n ω s ≤ Cw)
    (h6c_w : TendstoInMeasure μ (fun n ω => errW M L O j n ω) atTop (fun _ => 0))
    (h6c_q : TendstoInMeasure μ (fun n ω => errQ M L O j n ω) atTop (fun _ => 0)) :
    TendstoInMeasure μ
      (fun n ω => (√(foldSize (1 - j) n : ℝ))⁻¹ *
        ∑ k : Fin (foldSize (1 - j) n),
          (M.ψ (what L O j n ω) (qhat L O j n ω) (O (foldIdx (1 - j) n k) ω) -
            M.ψ M.w M.q (O (foldIdx (1 - j) n k) ω) -
            (∫ o, M.ψ (what L O j n ω) (qhat L O j n ω) o ∂M.obsLaw -
              ∫ o, M.ψ M.w M.q o ∂M.obsLaw)))
      atTop (fun _ => 0) := by
  letI : IsProbabilityMeasure M.obsLaw := frozen_obs_probability M hM
  letI : IsProbabilityMeasure M.ν0b := hM.prob_ν0b
  letI : IsMarkovKernel M.πb := hM.markov_πb
  let B := M.Rmax / (1 - M.γ)
  have hB : 0 ≤ B := div_nonneg hM.bounded.rmax_nonneg (sub_nonneg.mpr hM.γ_lt_one.le)
  let T (n : ℕ) := Fin (foldSize j n) → S × A × ℝ × S
  let W (n : ℕ) (t : T n) (s : S) := min Cw (max 0 (L.W j n t s))
  let Q (n : ℕ) (t : T n) (x : S × A) := min B (max 0 (L.Qh j n t x))
  have hW' (n : ℕ) : Measurable (Function.uncurry (W n)) :=
    measurable_const.min (measurable_const.max (hL.W j n))
  have hQ' (n : ℕ) : Measurable (Function.uncurry (Q n)) :=
    measurable_const.min (measurable_const.max (hL.Qh j n))
  have hWm (n : ℕ) (t : T n) : Measurable (W n t) :=
    (hW' n).comp (measurable_const.prodMk measurable_id)
  have hQm (n : ℕ) (t : T n) : Measurable (Q n t) :=
    (hQ' n).comp (measurable_const.prodMk measurable_id)
  have hWb (n : ℕ) (t : T n) (s : S) : 0 ≤ W n t s ∧ W n t s ≤ Cw :=
    ⟨le_min hCw.le (le_max_left _ _), min_le_left _ _⟩
  have hQb (n : ℕ) (t : T n) (x : S × A) : 0 ≤ Q n t x ∧ Q n t x ≤ B :=
    ⟨le_min hB (le_max_left _ _), min_le_left _ _⟩
  have hWsame (n : ℕ) (ω : Ω) : W n (foldData O j n ω) = what L O j n ω := by
    funext s
    change min Cw (max 0 (what L O j n ω s)) = what L O j n ω s
    rw [max_eq_right (h6b_w n ω s).1, min_eq_right (h6b_w n ω s).2]
  have hQsame (n : ℕ) (ω : Ω) : Q n (foldData O j n ω) = qhat L O j n ω := by
    funext x
    change min B (max 0 (qhat L O j n ω x)) = qhat L O j n ω x
    rw [max_eq_right (h6b_q n ω x).1, min_eq_right (h6b_q n ω x).2]
  have mw : Measurable M.w := (Measure.measurable_rnDeriv M.occ M.ν0b).ennreal_toReal
  have mq : Measurable M.q := frozen_true_q_measurable M hM
  let F (n : ℕ) (t : T n) (o : S × A × ℝ × S) := M.ψ (W n t) (Q n t) o - M.ψ M.w M.q o
  have hF (n : ℕ) : Measurable (Function.uncurry (F n)) :=
    (frozenScore_jointMeasurable M hM (W n) (Q n) (hW' n) (hQ' n)).sub
      (frozenScore_jointMeasurable M hM (fun _ : T n => M.w) (fun _ : T n => M.q)
        (mw.comp measurable_snd) (mq.comp measurable_snd))
  have trueLp : MemLp (M.ψ M.w M.q) 2 M.obsLaw :=
    frozenScore_memLp M hM Cw Cη hCw.le hCη.le hη M.w M.q mw mq
      (h6a_w.mono (fun _ h => ⟨ENNReal.toReal_nonneg, h⟩)) (frozen_true_q_bounds M hM)
  have fitLp (n : ℕ) (t : T n) : MemLp (M.ψ (W n t) (Q n t)) 2 M.obsLaw :=
    frozenScore_memLp M hM Cw Cη hCw.le hCη.le hη (W n t) (Q n t) (hWm n t) (hQm n t)
      (Eventually.of_forall (hWb n t)) (hQb n t)
  let a (n : ℕ) (t : T n) := M.normS (fun s => W n t s - M.w s)
  let b (n : ℕ) (t : T n) := M.normSA (fun x => Q n t x - M.q x)
  have ha (n : ℕ) : Measurable (a n) := by
    have h : Measurable (fun p : T n × S => (W n p.1 p.2 - M.w p.2) ^ 2) :=
      ((hW' n).sub (mw.comp measurable_snd)).pow_const 2
    exact Real.continuous_sqrt.measurable.comp
      (h.stronglyMeasurable.integral_prod_right' (ν := M.ν0b)).measurable
  have hb (n : ℕ) : Measurable (b n) := by
    have h : Measurable (fun p : T n × (S × A) => (Q n p.1 p.2 - M.q p.2) ^ 2) :=
      ((hQ' n).sub (mq.comp measurable_snd)).pow_const 2
    exact Real.continuous_sqrt.measurable.comp
      (h.stronglyMeasurable.integral_prod_right' (ν := M.ν0b ⊗ₘ M.πb)).measurable
  have ea : (fun n ω => a n (foldData O j n ω)) = (fun n ω => errW M L O j n ω) := by
    funext n ω
    dsimp only [a, errW]
    rw [hWsame]
  have eb : (fun n ω => b n (foldData O j n ω)) = (fun n ω => errQ M L O j n ω) := by
    funext n ω
    dsimp only [b, errQ]
    rw [hQsame]
  let K₁ := 2 * (Cη * M.Rmax / (1 - M.γ)) ^ 2
  let K₂ := 2 * (Cw * Cη * (1 + M.γ * √(CS' * Cη))) ^ 2
  have hv (n : ℕ) (t : T n) : variance (F n t) M.obsLaw ≤ K₁ * (a n t) ^ 2 + K₂ * (b n t) ^ 2 :=
    replayedTerm28Variance M hM Cw CS' Cη hCw hCS' hCη h6a_w h6a_S' hη
      (W n t) (hWm n t) (hWb n t) (Q n t) (hQm n t) (hQb n t)
  have hmain := heldOut_convergesInMeasure M.obsLaw O hO hind hlaw j F a b hF ha hb
    (fun n t => (fitLp n t).sub trueLp) K₁ K₂ (by dsimp [K₁]; positivity) (by dsimp [K₂]; positivity)
    hv (ea.symm ▸ h6c_w) (eb.symm ▸ h6c_q)
  convert hmain using 1
  funext n ω
  have hi : (∫ o, F n (foldData O j n ω) o ∂M.obsLaw) =
      (∫ o, M.ψ (W n (foldData O j n ω)) (Q n (foldData O j n ω)) o ∂M.obsLaw) -
      ∫ o, M.ψ M.w M.q o ∂M.obsLaw :=
    integral_sub ((fitLp n _).integrable (by norm_num)) (trueLp.integrable (by norm_num))
  unfold centeredFold
  rw [hi]
  simp only [F, hWsame n ω, hQsame n ω]
  rfl

end OffPolicyDRL.CrossFit
end TermProofPacket

end OffPolicyDRL_CrossFit_term_28_op1Scope

section RootScope
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ProbabilityTheory

namespace OffPolicyDRL.CrossFit

theorem _root_.solution {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [MeasurableSpace.CountablyGenerated A] (M : Model S A) (hM : M.Standing)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (O : ℕ → Ω → S × A × ℝ × S) (hO : ∀ i, Measurable (O i)) (hind : iIndepFun O μ)
    (hlaw : ∀ i, HasLaw (O i) M.obsLaw μ)
    (L : Learners S A) (hL : L.IsMeasurable)
    (Cw CS' Cη : ℝ) (hCw : 0 < Cw) (hCS' : 0 < CS') (hCη : 0 < Cη)
    (h6a_w : ∀ᵐ s ∂M.ν0b, M.w s ≤ Cw)
    (h6a_S' : M.obsLaw.map (fun o => o.2.2.2) ≤ ENNReal.ofReal CS' • M.ν0b)
    (hη : ∀ᵐ x ∂(M.ν0b ⊗ₘ M.πb), M.η x.1 x.2 ≤ Cη)
    (h6b_q : ∀ j n ω x, 0 ≤ qhat L O j n ω x ∧ qhat L O j n ω x ≤ M.Rmax / (1 - M.γ))
    (h6b_w : ∀ j n ω s, 0 ≤ what L O j n ω s ∧ what L O j n ω s ≤ Cw)
    (h6c_w : ∀ j, TendstoInMeasure μ (fun n ω => errW M L O j n ω) atTop (fun _ => 0))
    (h6c_q : ∀ j, TendstoInMeasure μ (fun n ω => errQ M L O j n ω) atTop (fun _ => 0))
    (h6d : ∀ j k : Fin 2, TendstoInMeasure μ
      (fun (n : ℕ) ω => √(n : ℝ) * errW M L O j n ω * errQ M L O k n ω) atTop (fun _ => 0))
    {Ω' : Type*} [MeasurableSpace Ω'] (μ' : Measure Ω') [IsProbabilityMeasure μ']
    (Z : Ω' → ℝ) (hZ : HasLaw Z (gaussianReal 0 M.EB.toNNReal) μ') :
    TendstoInMeasure μ
        (fun (n : ℕ) ω => √(n : ℝ) * (estimate M L O n ω - M.ρ) -
          (√(n : ℝ))⁻¹ * ∑ i ∈ Finset.range n, M.φeff (O i ω))
        atTop (fun _ => 0) ∧
      TendstoInDistribution (fun (n : ℕ) ω => √(n : ℝ) * (estimate M L O n ω - M.ρ)) atTop Z
        (fun _ => μ) μ' := by
  have hw : Measurable M.w := (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have hq := frozen_true_q_measurable M hM
  have hqb := frozen_true_q_bounds M hM
  have hqbounded : ∃ B : ℝ, ∀ x, |M.q x| ≤ B :=
    ⟨M.Rmax / (1 - M.γ), fun x => by rw [abs_of_nonneg (hqb x).1]; exact (hqb x).2⟩
  have hm := Occupancy.right_weight_score M hM M.q hq hqbounded
  have hs := accepted_score_identity M hM
  letI : IsProbabilityMeasure M.obsLaw := frozen_obs_probability M hM
  have hfd (j : Fin 2) (n : ℕ) : Measurable (foldData O j n) :=
    measurable_pi_lambda _ (fun k => hO (foldIdx j n k))
  have hwf (j : Fin 2) (n : ℕ) (ω : Ω) : Measurable (what L O j n ω) :=
    (hL.W j n).comp (measurable_const.prodMk measurable_id)
  have hqf (j : Fin 2) (n : ℕ) (ω : Ω) : Measurable (qhat L O j n ω) :=
    (hL.Qh j n).comp (measurable_const.prodMk measurable_id)
  let C := Cη + M.γ * Cη * √(CS' * Cη)
  have hlin := Assembly.assembled_linear (μ := μ) M O L hs hm
    (fun j => accepted_held_out_concentration M hM O hO hind hlaw L hL Cw CS' Cη hCw hCS' hCη
      h6a_w h6a_S' hη j (h6b_q j) (h6b_w j) (h6c_w j) (h6c_q j)) C
    (fun j n ω => accepted_mixed_bias M hM Cw CS' Cη hCw hCS' hCη h6a_w h6a_S' hη
      _ (hwf j n ω) (h6b_w j n ω) _ (hqf j n ω) (h6b_q j n ω))
    (fun j => h6d j j)
  refine ⟨hlin, ?_⟩
  have hF (j : Fin 2) (n i : ℕ) :
      Measurable (fun ω => M.ψ (what L O j n ω) (qhat L O j n ω) (O i ω)) :=
    (frozenScore_jointMeasurable M hM (L.W j n) (L.Qh j n) (hL.W j n) (hL.Qh j n)).comp
      ((hfd j n).prodMk (hO i))
  have hEst (n : ℕ) : Measurable (fun ω => √(n : ℝ) * (estimate M L O n ω - M.ρ)) := by
    have hsum : Measurable (fun ω => ∑ i ∈ Finset.range n,
        M.ψ (what L O (1 - foldOf n i) n ω) (qhat L O (1 - foldOf n i) n ω) (O i ω)) :=
      Finset.measurable_sum _ (fun i _ => hF (1 - foldOf n i) n i)
    exact measurable_const.mul ((measurable_const.mul hsum).sub measurable_const)
  have hsM : Measurable (M.ψ M.w M.q) :=
    (frozenScore_jointMeasurable M hM (fun _ : ℝ => M.w) (fun _ : ℝ => M.q)
      (hw.comp measurable_snd) (hq.comp measurable_snd)).comp
      (measurable_const.prodMk measurable_id : Measurable (fun o => ((0 : ℝ), o)))
  have hphi : M.φeff = fun o => M.ψ M.w M.q o - M.ρ := by
    funext o
    rw [hs]
    ring
  have hpM : Measurable M.φeff := hphi.symm ▸ hsM.sub measurable_const
  have h2s := frozenScore_memLp M hM Cw Cη hCw.le hCη.le hη M.w M.q hw hq
    (h6a_w.mono fun s hs => ⟨ENNReal.toReal_nonneg, hs⟩) hqb
  have h2p : MemLp M.φeff 2 M.obsLaw := hphi.symm ▸ h2s.sub (memLp_const _)
  have h0 : ∫ o, M.φeff o ∂M.obsLaw = 0 := by
    rw [hphi, integral_sub (h2s.integrable (by norm_num)) (integrable_const M.ρ), hm]
    simp
  let X (i : ℕ) (ω : Ω) := M.φeff (O i ω)
  have hX (i : ℕ) : Measurable (X i) := hpM.comp (hO i)
  have hmp := (hlaw 0).measurePreserving (hO 0)
  have hvar : Var[X 0; μ] = M.EB := by
    rw [hmp.variance_fun_comp hpM.aemeasurable, variance_eq_integral hpM.aemeasurable, h0]
    simp only [sub_zero, Model.EB]
  have h0' : ∫ ω, X 0 ω ∂μ = 0 := by
    rw [← h0, ← hmp.map_eq, integral_map (hO 0).aemeasurable hpM.aestronglyMeasurable]
  apply Assembly.distribution_of_linear _ X Z hEst hX
    (hind.comp (fun _ => M.φeff) (fun _ => hpM))
    (fun i => ((hlaw i).identDistrib (hlaw 0)).comp hpM)
    (h2p.comp_measurePreserving hmp) h0' _ hlin
  rwa [hvar]

end OffPolicyDRL.CrossFit

end RootScope
