-- Prove2me | solution 1 for DeepMDP.global_suboptimality_bound
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T18:21:32.20577+00:00
-- url     : https://prove2.me/submissions/3e8c2a2c-d3ea-4e07-8a39-80453785b48a

import Mathlib
import Definitions.hex_f5.hex_88.Def_DeepMDP_Basic

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal

namespace DeepMDP

theorem _root_.solution {S Sb A : Type*} [MeasurableSpace S] [DiscreteMeasurableSpace S] [Countable S]
    [MetricSpace Sb] [MeasurableSpace Sb] [BorelSpace Sb]
    [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (R : S → A → ℝ) (P : A → Kernel S S) (Rb : Sb → A → ℝ) (Pb : A → Kernel Sb Sb) (γ : ℝ)
    (φ : S → Sb) (hM : IsMDP R P γ) (hMb : IsMDP Rb Pb γ)
    (KRb KPb : ℝ≥0) (hLip : IsLipschitzMDP Rb Pb KRb KPb) (hA1 : γ * (KPb : ℝ) < 1)
    (πs : Kernel Sb A) (hopt : IsOptimalPolicy Rb Pb γ πs) (s : S) :
    ENNReal.ofReal (optValue R P γ s - vValue R P γ (liftPolicy πs φ) s) ≤
      2 * rewardLossGlobal R Rb φ / ENNReal.ofReal (1 - γ) +
        2 * ENNReal.ofReal γ * (KRb : ℝ≥0∞) * transLossGlobal P Pb φ /
          (ENNReal.ofReal (1 - γ) * ENNReal.ofReal (1 - γ * KPb)) := by
  classical
  have weightsS (π : Kernel S A) [IsMarkovKernel π] (x : S) :
      ∑ a : A, (π x {a}).toReal = 1 := by
    simp [← measureReal_def]
  have avgS {π : Kernel S A} [IsMarkovKernel π] (x : S) (v : A → ℝ) (C : ℝ)
      (hv : ∀ a, |v a| ≤ C) : |∑ a, (π x {a}).toReal * v a| ≤ C := by
    calc
      _ ≤ ∑ a : A, |(π x {a}).toReal * v a| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a : A, (π x {a}).toReal * C := by
        apply Finset.sum_le_sum
        intro a _
        rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
        exact mul_le_mul_of_nonneg_left (hv a) ENNReal.toReal_nonneg
      _ = C := by rw [← Finset.sum_mul, weightsS, one_mul]
  have originalFacts (π : Kernel S A) [IsMarkovKernel π] (x : S) (a : A) :
      ∃ B : ℝ, (∀ y b, |qValue R P γ π y b| ≤ B) ∧
        (∀ (μ : Measure S) [IsFiniteMeasure μ], Integrable (vValue R P γ π) μ) ∧
        (∀ y b, qValue R P γ π y b =
          R y b + γ * ∫ t, vValue R P γ π t ∂P b y) := by
    obtain ⟨C, hC⟩ := hM.2.2.2
    have hC0 := (abs_nonneg _).trans (hC x a)
    let Q := evalIter R P γ π
    let V := fun n y => ∑ b, (π y {b}).toReal * Q n y b
    haveI (b : A) : IsMarkovKernel (P b) := hM.2.1 b
    have meas (n : ℕ) (b : A) : Measurable fun y => Q n y b := by
      induction n generalizing b with
      | zero => exact measurable_const
      | succ n ih =>
        have h : Measurable (V n) := Finset.measurable_sum _ fun i _ =>
          ((π.measurable_coe (measurableSet_singleton i)).ennreal_toReal).mul (ih i)
        exact (hM.2.2.1 b).add (measurable_const.mul (h.stronglyMeasurable.integral_kernel.measurable))
    have vmeas (n : ℕ) : Measurable (V n) := Finset.measurable_sum _ fun i _ =>
      ((π.measurable_coe (measurableSet_singleton i)).ennreal_toReal).mul (meas n i)
    let B := C / (1 - γ)
    have B0 : 0 ≤ B := div_nonneg hC0 (sub_pos.mpr hM.1.2).le
    have eqB : C + γ * B = B := by
      dsimp [B]
      field_simp [ne_of_gt (sub_pos.mpr hM.1.2)]
      <;> ring
    have bound (n : ℕ) (y : S) (b : A) : |Q n y b| ≤ B := by
      induction n generalizing y b with
      | zero => simpa [Q, evalIter] using B0
      | succ n ih =>
        have h : |∫ t, V n t ∂P b y| ≤ B := by
          simpa using norm_integral_le_of_norm_le_const (μ := P b y) (f := V n)
            (ae_of_all _ fun t => avgS (π := π) t _ B (ih t))
        change |R y b + γ * _| ≤ B
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_of_nonneg hM.1.1, ← eqB]
        exact add_le_add (hC y b) (mul_le_mul_of_nonneg_left h hM.1.1)
    have intV (n : ℕ) (y : S) (b : A) : Integrable (V n) (P b y) :=
      Integrable.of_bound (vmeas n).aestronglyMeasurable B
        (ae_of_all _ fun t => avgS (π := π) t _ B (bound n t))
    have inc (n : ℕ) (y : S) (b : A) : |Q n y b - Q (n+1) y b| ≤ C * γ^n := by
      induction n generalizing y b with
      | zero => simpa [Q, evalIter] using hC y b
      | succ n ih =>
        have hv (t : S) : |V n t - V (n+1) t| ≤ C * γ^n := by
          simpa only [V, mul_sub, Finset.sum_sub_distrib] using
            avgS (π := π) t (fun b => Q n t b - Q (n+1) t b) _ (ih t)
        have h : |∫ t, V n t - V (n+1) t ∂P b y| ≤ C * γ^n := by
          simpa using norm_integral_le_of_norm_le_const (μ := P b y)
            (f := fun t => V n t - V (n+1) t) (ae_of_all _ hv)
        change |(R y b + γ * ∫ t, V n t ∂P b y) - (R y b + γ * ∫ t, V (n+1) t ∂P b y)| ≤ _
        rw [add_sub_add_left_eq_sub, ← mul_sub, ← integral_sub (intV n y b) (intV (n+1) y b),
          abs_mul, abs_of_nonneg hM.1.1, pow_succ]
        nlinarith [mul_le_mul_of_nonneg_left h hM.1.1]
    have conv (y : S) (b : A) : Tendsto (fun n => Q n y b) atTop (nhds (qValue R P γ π y b)) :=
      (cauchySeq_of_le_geometric (f := fun n => Q n y b) γ C hM.1.2
        (fun n => by simpa only [Real.dist_eq] using inc n y b)).tendsto_limUnder
    have qbound (y : S) (b : A) : |qValue R P γ π y b| ≤ B :=
      le_of_tendsto (conv y b).abs (Eventually.of_forall fun n => bound n y b)
    have vc (y : S) : Tendsto (fun n => V n y) atTop (nhds (vValue R P γ π y)) :=
      tendsto_finsetSum _ fun b _ => tendsto_const_nhds.mul (conv y b)
    refine ⟨B, qbound, ?_, ?_⟩
    · intro μ hμ
      exact Integrable.of_bound (measurable_of_tendsto_metrizable vmeas
        (tendsto_pi_nhds.mpr vc)).aestronglyMeasurable B (ae_of_all _ fun t =>
          avgS (π := π) t _ B (qbound t))
    · intro y b
      have hint := tendsto_integral_of_dominated_convergence (μ := P b y)
        (F := V) (f := vValue R P γ π) (fun _ => B)
        (fun n => (vmeas n).aestronglyMeasurable) (integrable_const _)
        (fun n => ae_of_all _ fun t => avgS (π := π) t _ B (bound n t)) (ae_of_all _ vc)
      exact tendsto_nhds_unique ((conv y b).comp (tendsto_add_atTop_nat 1))
        (tendsto_const_nhds.add (tendsto_const_nhds.mul hint))
  have weightsSb (π : Kernel Sb A) [IsMarkovKernel π] (x : Sb) :
      ∑ a : A, (π x {a}).toReal = 1 := by
    simp [← measureReal_def]
  have avgSb {π : Kernel Sb A} [IsMarkovKernel π] (x : Sb) (v : A → ℝ) (C : ℝ)
      (hv : ∀ a, |v a| ≤ C) : |∑ a, (π x {a}).toReal * v a| ≤ C := by
    calc
      _ ≤ ∑ a : A, |(π x {a}).toReal * v a| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a : A, (π x {a}).toReal * C := by
        apply Finset.sum_le_sum
        intro a _
        rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
        exact mul_le_mul_of_nonneg_left (hv a) ENNReal.toReal_nonneg
      _ = C := by rw [← Finset.sum_mul, weightsSb, one_mul]
  have latentFacts (π : Kernel Sb A) [IsMarkovKernel π] (x : Sb) (a : A) :
      ∃ B : ℝ, (∀ y b, |qValue Rb Pb γ π y b| ≤ B) ∧
        (∀ (μ : Measure Sb) [IsFiniteMeasure μ], Integrable (vValue Rb Pb γ π) μ) ∧
        (∀ y b, qValue Rb Pb γ π y b =
          Rb y b + γ * ∫ t, vValue Rb Pb γ π t ∂Pb b y) := by
    obtain ⟨C, hC⟩ := hMb.2.2.2
    have hC0 := (abs_nonneg _).trans (hC x a)
    let Q := evalIter Rb Pb γ π
    let V := fun n y => ∑ b, (π y {b}).toReal * Q n y b
    haveI (b : A) : IsMarkovKernel (Pb b) := hMb.2.1 b
    have meas (n : ℕ) (b : A) : Measurable fun y => Q n y b := by
      induction n generalizing b with
      | zero => exact measurable_const
      | succ n ih =>
        have h : Measurable (V n) := Finset.measurable_sum _ fun i _ =>
          ((π.measurable_coe (measurableSet_singleton i)).ennreal_toReal).mul (ih i)
        exact (hMb.2.2.1 b).add (measurable_const.mul (h.stronglyMeasurable.integral_kernel.measurable))
    have vmeas (n : ℕ) : Measurable (V n) := Finset.measurable_sum _ fun i _ =>
      ((π.measurable_coe (measurableSet_singleton i)).ennreal_toReal).mul (meas n i)
    let B := C / (1 - γ)
    have B0 : 0 ≤ B := div_nonneg hC0 (sub_pos.mpr hMb.1.2).le
    have eqB : C + γ * B = B := by
      dsimp [B]
      field_simp [ne_of_gt (sub_pos.mpr hMb.1.2)]
      <;> ring
    have bound (n : ℕ) (y : Sb) (b : A) : |Q n y b| ≤ B := by
      induction n generalizing y b with
      | zero => simpa [Q, evalIter] using B0
      | succ n ih =>
        have h : |∫ t, V n t ∂Pb b y| ≤ B := by
          simpa using norm_integral_le_of_norm_le_const (μ := Pb b y) (f := V n)
            (ae_of_all _ fun t => avgSb (π := π) t _ B (ih t))
        change |Rb y b + γ * _| ≤ B
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_of_nonneg hMb.1.1, ← eqB]
        exact add_le_add (hC y b) (mul_le_mul_of_nonneg_left h hMb.1.1)
    have intV (n : ℕ) (y : Sb) (b : A) : Integrable (V n) (Pb b y) :=
      Integrable.of_bound (vmeas n).aestronglyMeasurable B
        (ae_of_all _ fun t => avgSb (π := π) t _ B (bound n t))
    have inc (n : ℕ) (y : Sb) (b : A) : |Q n y b - Q (n+1) y b| ≤ C * γ^n := by
      induction n generalizing y b with
      | zero => simpa [Q, evalIter] using hC y b
      | succ n ih =>
        have hv (t : Sb) : |V n t - V (n+1) t| ≤ C * γ^n := by
          simpa only [V, mul_sub, Finset.sum_sub_distrib] using
            avgSb (π := π) t (fun b => Q n t b - Q (n+1) t b) _ (ih t)
        have h : |∫ t, V n t - V (n+1) t ∂Pb b y| ≤ C * γ^n := by
          simpa using norm_integral_le_of_norm_le_const (μ := Pb b y)
            (f := fun t => V n t - V (n+1) t) (ae_of_all _ hv)
        change |(Rb y b + γ * ∫ t, V n t ∂Pb b y) - (Rb y b + γ * ∫ t, V (n+1) t ∂Pb b y)| ≤ _
        rw [add_sub_add_left_eq_sub, ← mul_sub, ← integral_sub (intV n y b) (intV (n+1) y b),
          abs_mul, abs_of_nonneg hMb.1.1, pow_succ]
        nlinarith [mul_le_mul_of_nonneg_left h hMb.1.1]
    have conv (y : Sb) (b : A) : Tendsto (fun n => Q n y b) atTop (nhds (qValue Rb Pb γ π y b)) :=
      (cauchySeq_of_le_geometric (f := fun n => Q n y b) γ C hMb.1.2
        (fun n => by simpa only [Real.dist_eq] using inc n y b)).tendsto_limUnder
    have qbound (y : Sb) (b : A) : |qValue Rb Pb γ π y b| ≤ B :=
      le_of_tendsto (conv y b).abs (Eventually.of_forall fun n => bound n y b)
    have vc (y : Sb) : Tendsto (fun n => V n y) atTop (nhds (vValue Rb Pb γ π y)) :=
      tendsto_finsetSum _ fun b _ => tendsto_const_nhds.mul (conv y b)
    refine ⟨B, qbound, ?_, ?_⟩
    · intro μ hμ
      exact Integrable.of_bound (measurable_of_tendsto_metrizable vmeas
        (tendsto_pi_nhds.mpr vc)).aestronglyMeasurable B (ae_of_all _ fun t =>
          avgSb (π := π) t _ B (qbound t))
    · intro y b
      have hint := tendsto_integral_of_dominated_convergence (μ := Pb b y)
        (F := V) (f := vValue Rb Pb γ π) (fun _ => B)
        (fun n => (vmeas n).aestronglyMeasurable) (integrable_const _)
        (fun n => ae_of_all _ fun t => avgSb (π := π) t _ B (bound n t)) (ae_of_all _ vc)
      exact tendsto_nhds_unique ((conv y b).comp (tendsto_add_atTop_nat 1))
        (tendsto_const_nhds.add (tendsto_const_nhds.mul hint))
  have expectation (f : Sb → ℝ) (K : ℝ≥0) (D : ℝ) (hD : 0 ≤ D)
      (env : ∀ u v, |f u - f v| ≤ D + K * dist u v)
      (μ ν : Measure Sb) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
      (hμ : Integrable f μ) (hν : Integrable f ν) (w : ℝ) (hw : 0 ≤ w)
      (cost : wasserstein μ ν ≤ ENNReal.ofReal w) :
      |(∫ x, f x ∂μ) - ∫ x, f x ∂ν| ≤ D + K * w := by
    let d := ENNReal.ofReal D
    have along (c : Measure (Sb × Sb)) (hc : IsCoupling μ ν c) :
        edist (∫ x, f x ∂μ) (∫ x, f x ∂ν) ≤ d + (K : ℝ≥0∞) * ∫⁻ z, edist z.1 z.2 ∂c := by
      haveI : IsProbabilityMeasure (c.map Prod.fst) := hc.1.symm ▸ inferInstanceAs (IsProbabilityMeasure μ)
      haveI : IsProbabilityMeasure c := Measure.isProbabilityMeasure_of_map Prod.fst
      rw [← hc.1] at hμ ⊢
      rw [← hc.2] at hν ⊢
      rw [integral_map measurable_fst.aemeasurable hμ.1,
        integral_map measurable_snd.aemeasurable hν.1, edist_eq_enorm_sub,
        ← integral_sub (f := fun z : Sb × Sb => f z.1) (g := fun z : Sb × Sb => f z.2)
          (hμ.comp_measurable measurable_fst) (hν.comp_measurable measurable_snd)]
      refine (enorm_integral_le_lintegral_enorm _).trans ?_
      calc
        _ ≤ ∫⁻ z, d + (K : ℝ≥0∞) * edist z.1 z.2 ∂c := lintegral_mono fun z => by
          have h := ENNReal.ofReal_le_ofReal (env z.1 z.2)
          rw [ENNReal.ofReal_add hD (mul_nonneg (NNReal.coe_nonneg K) dist_nonneg), ENNReal.ofReal_mul (NNReal.coe_nonneg K),
            ENNReal.ofReal_coe_nnreal, ← edist_dist] at h
          simpa only [← edist_eq_enorm_sub, edist_dist, Real.dist_eq, d] using h
        _ = _ := by rw [lintegral_add_left measurable_const, lintegral_const_mul' _ _ ENNReal.coe_ne_top]; simp
    have scale : edist (∫ x, f x ∂μ) (∫ x, f x ∂ν) ≤ d + (K : ℝ≥0∞) * wasserstein μ ν := by
      by_cases hk : (K : ℝ≥0∞) = 0
      · simpa [hk] using along (μ.prod ν) ⟨Measure.fst_prod, Measure.snd_prod⟩
      · unfold wasserstein transportCost
        simp only [ENNReal.mul_iInf_of_ne hk ENNReal.coe_ne_top, ENNReal.add_iInf]
        exact le_iInf₂ along
    have h := scale.trans (add_le_add_right (mul_le_mul_right cost (K : ℝ≥0∞)) d)
    rw [edist_dist, Real.dist_eq] at h
    apply (ENNReal.ofReal_le_ofReal_iff (add_nonneg hD (mul_nonneg (NNReal.coe_nonneg K) hw))).1
    rw [ENNReal.ofReal_add hD (mul_nonneg (NNReal.coe_nonneg K) hw), ENNReal.ofReal_mul (NNReal.coe_nonneg K), ENNReal.ofReal_coe_nnreal]
    exact h
  have certify (f : Sb → ℝ) (K : ℝ≥0) (B : ℝ) (bound : ∀ x, |f x| ≤ B)
      (step : ∀ D : ℝ, 0 ≤ D → (∀ x y, |f x - f y| ≤ D + K * dist x y) →
        ∀ x y, |f x - f y| ≤ γ * D + K * dist x y) : LipschitzWith K f := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    let e := fun p : Sb × Sb => |f p.1 - f p.2| - K * dist p.1 p.2
    let D := ⨆ p, e p
    haveI : Nonempty Sb := ⟨x⟩
    have bounded : BddAbove (Set.range e) := by
      refine ⟨B+B, Set.forall_mem_range.mpr fun p => ?_⟩
      exact (sub_le_self _ (mul_nonneg (NNReal.coe_nonneg K) dist_nonneg)).trans
        ((abs_sub _ _).trans (add_le_add (bound _) (bound _)))
    have E (x y : Sb) := le_ciSup bounded (x,y)
    have hD : 0 ≤ D := by simpa [e, D] using E x x
    have s := step D hD (fun u v => by have h := E u v; change _ - _ ≤ D at h; linarith)
    have h : D ≤ γ * D := ciSup_le fun p => by
      change |f p.1 - f p.2| - K * dist p.1 p.2 ≤ _
      linarith [s p.1 p.2]
    have hz : D ≤ 0 := by
      by_contra! hp
      nlinarith [mul_pos (sub_pos.mpr hMb.1.2) hp]
    rw [Real.dist_eq]
    have he := (E x y).trans hz
    exact sub_nonpos.mp he
  haveI (a : A) : IsMarkovKernel (Pb a) := hMb.2.1 a
  let V := vValue Rb Pb γ
  let Q := qValue Rb Pb γ
  let K := Real.toNNReal ((KRb : ℝ) / (1-γ*KPb))
  have kEq : (KRb : ℝ) + γ * K * KPb = K := by
    dsimp only [K]
    rw [Real.coe_toNNReal _ (div_nonneg (NNReal.coe_nonneg KRb) (sub_pos.mpr hA1).le)]
    field_simp [ne_of_gt (sub_pos.mpr hA1)]
    <;> ring
  have qStep (π : Kernel Sb A) [IsMarkovKernel π] (k : ℝ≥0) (D : ℝ) (hD : 0 ≤ D)
      (env : ∀ x y, |V π x - V π y| ≤ D + k * dist x y) (a : A) (x y : Sb) :
      |Q π x a - Q π y a| ≤ γ * D + ((KRb : ℝ) + γ * k * KPb) * dist x y := by
    obtain ⟨B, hB, intV, bell⟩ := latentFacts π x a
    have h := expectation (V π) k D hD env (Pb a x) (Pb a y) (intV _) (intV _)
      ((KPb : ℝ) * dist x y) (mul_nonneg (NNReal.coe_nonneg KPb) dist_nonneg) (by
        rw [ENNReal.ofReal_mul (NNReal.coe_nonneg KPb), ENNReal.ofReal_coe_nnreal, ← edist_dist]
        exact (hLip a).2 x y)
    have rew := (hLip a).1.dist_le_mul x y
    rw [Real.dist_eq] at rew
    simp only [Q, bell]
    rw [show (Rb x a + γ * ∫ z, V π z ∂Pb a x) - (Rb y a + γ * ∫ z, V π z ∂Pb a y) =
        Rb x a - Rb y a + γ * ((∫ z, V π z ∂Pb a x) - ∫ z, V π z ∂Pb a y) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg hMb.1.1]
    linarith [mul_le_mul_of_nonneg_left h hMb.1.1]
  have fixed (π : Kernel Sb A) [IsMarkovKernel π] (a₀ : A) (x₀ : Sb)
      (shrink : ∀ x y (C : ℝ), (∀ b, |Q π x b - Q π y b| ≤ C) → |V π x - V π y| ≤ C) :
      IsLipschitzValued Rb Pb γ π K := by
    obtain ⟨B, hB, _, _⟩ := latentFacts π x₀ a₀
    have vLip : LipschitzWith K (V π) := by
      apply certify _ K B (fun t => avgSb (π := π) t _ B (hB t))
      intro D hD env x y
      exact shrink x y _ fun b => by simpa only [kEq] using qStep π K D hD env b x y
    refine ⟨vLip, fun b => LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    have h := qStep π K 0 le_rfl (fun u v => by simpa [Real.dist_eq] using vLip.dist_le_mul u v) b x y
    simpa only [kEq, mul_zero, zero_add, Real.dist_eq] using h
  have greedy (π : Kernel Sb A) (ho : IsOptimalPolicy Rb Pb γ π) (x : Sb) (a : A) :
      Q π x a ≤ V π x := by
    haveI : IsMarkovKernel π := ho.1
    by_contra! bad
    let τ := Kernel.piecewise (measurableSet_singleton x)
      (Kernel.const Sb (Measure.dirac a)) π
    haveI : IsMarkovKernel τ := inferInstanceAs (IsMarkovKernel (Kernel.piecewise
      (measurableSet_singleton x) (Kernel.const Sb (Measure.dirac a)) π))
    obtain ⟨B, hB, iV, bell⟩ := latentFacts π x a
    obtain ⟨C, hC, iW, bell'⟩ := latentFacts τ x a
    have atX (f : A → ℝ) : ∑ b, (τ x {b}).toReal * f b = f a := by
      simp [τ, Kernel.piecewise_apply, Kernel.const_apply, Measure.dirac_apply' _ (measurableSet_singleton _),
        Set.indicator_apply, Pi.one_apply, apply_ite ENNReal.toReal, ite_mul]
    have improves (t : Sb) : V π t ≤ ∑ b, (τ t {b}).toReal * Q π t b := by
      by_cases h : t = x
      · subst t; rw [atX]; exact bad.le
      · simp [τ, Kernel.piecewise_apply, h, V, Q, vValue]
    let e := fun t => V π t - V τ t
    let D := ⨆ t, e t
    haveI : Nonempty Sb := ⟨x⟩
    have eb : BddAbove (Set.range e) := by
      refine ⟨B+C, Set.forall_mem_range.mpr fun t => ?_⟩
      exact (le_abs_self _).trans ((abs_sub _ _).trans (add_le_add
        (avgSb (π := π) t _ B (hB t)) (avgSb (π := τ) t _ C (hC t))))
    have qt (t : Sb) (b : A) : Q π t b - Q τ t b ≤ γ * D := by
      change qValue Rb Pb γ π t b - qValue Rb Pb γ τ t b ≤ _
      rw [bell, bell', add_sub_add_left_eq_sub, ← mul_sub, ← integral_sub (iV _) (iW _)]
      apply mul_le_mul_of_nonneg_left _ hMb.1.1
      exact (integral_mono ((iV _).sub (iW _)) (integrable_const D) (fun u => le_ciSup eb u)).trans_eq
        (by simp)
    have self : D ≤ γ * D := by
      apply ciSup_le
      intro t
      unfold e
      refine (sub_le_sub_right (improves t) _).trans ?_
      change (∑ b, (τ t {b}).toReal * Q π t b) - ∑ b, (τ t {b}).toReal * Q τ t b ≤ _
      rw [← Finset.sum_sub_distrib]
      simp_rw [← mul_sub]
      calc
        _ ≤ ∑ b, (τ t {b}).toReal * (γ * D) := Finset.sum_le_sum fun b _ =>
          mul_le_mul_of_nonneg_left (qt t b) ENNReal.toReal_nonneg
        _ = _ := by rw [← Finset.sum_mul, weightsSb, one_mul]
    have hz : D ≤ 0 := by
      by_contra! h
      nlinarith [mul_pos (sub_pos.mpr hMb.1.2) h]
    have hv : V τ x = Q τ x a := atX _
    have hq := (qt x a).trans (mul_nonpos_of_nonneg_of_nonpos hMb.1.1 hz)
    have hh := ho.2 τ inferInstance x
    change V τ x ≤ V π x at hh
    linarith
  have transport (KV : ℝ≥0) (μ ν : Measure Sb) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
      (f : Sb → ℝ) (hf : LipschitzWith KV f) (hμ : Integrable f μ) (hν : Integrable f ν) :
      edist (∫ x, f x ∂μ) (∫ x, f x ∂ν) ≤ KV * wasserstein μ ν := by
    have along (c : Measure (Sb × Sb)) (hc : IsCoupling μ ν c) :
        edist (∫ x, f x ∂μ) (∫ x, f x ∂ν) ≤
          (KV : ℝ≥0∞) * ∫⁻ z, edist z.1 z.2 ∂c := by
      rw [← hc.1] at hμ ⊢
      rw [← hc.2] at hν ⊢
      rw [integral_map measurable_fst.aemeasurable hμ.1,
        integral_map measurable_snd.aemeasurable hν.1, edist_eq_enorm_sub,
        ← integral_sub (f := fun z : Sb × Sb => f z.1) (g := fun z : Sb × Sb => f z.2) (hμ.comp_measurable measurable_fst) (hν.comp_measurable measurable_snd),
        ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
      exact (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun z =>
        (by simpa only [← edist_eq_enorm_sub] using hf z.1 z.2))
    by_cases hK : (KV : ℝ≥0∞) = 0
    · simpa only [hK, zero_mul] using along (μ.prod ν) ⟨Measure.fst_prod, Measure.snd_prod⟩
    · unfold wasserstein transportCost
      rw [ENNReal.mul_iInf_of_ne hK ENNReal.coe_ne_top]
      apply le_iInf
      intro c
      rw [ENNReal.mul_iInf_of_ne hK ENNReal.coe_ne_top]
      exact le_iInf (along c)
  haveI : IsMarkovKernel πs := hopt.1
  let KV := K
  have allV : IsLipschitzValued Rb Pb γ πs KV := by
    apply fixed πs (Classical.arbitrary A) (φ s)
    intro x y C hxy
    have diff (x y : Sb) (h : ∀ b, Q πs x b - Q πs y b ≤ C) : V πs x - V πs y ≤ C := by
      apply sub_le_iff_le_add.mpr
      calc
        V πs x ≤ ∑ b, (πs x {b}).toReal * (C + V πs y) := by
          apply Finset.sum_le_sum
          intro b _
          exact mul_le_mul_of_nonneg_left (by linarith [h b, greedy πs hopt y b]) ENNReal.toReal_nonneg
        _ = _ := by rw [← Finset.sum_mul, weightsSb, one_mul]
    exact abs_sub_le_iff.mpr ⟨diff x y (fun b => (abs_le.mp (hxy b)).2),
      diff y x (fun b => by linarith [(abs_le.mp (hxy b)).1])⟩
  let π := liftPolicy πs φ
  haveI : IsMarkovKernel π := inferInstanceAs (IsMarkovKernel (πs.comap φ Measurable.of_discrete))
  haveI (b : A) : IsMarkovKernel (P b) := hM.2.1 b
  haveI : Nonempty S := ⟨s⟩
  let W := V πs
  let L := rewardLossGlobal R Rb φ + ENNReal.ofReal γ * (KV : ℝ≥0∞) * transLossGlobal P Pb φ
  let Z := L / ENNReal.ofReal (1-γ)
  have algebra : 2 * Z = 2 * rewardLossGlobal R Rb φ / ENNReal.ofReal (1 - γ) +
      2 * ENNReal.ofReal γ * (KRb : ℝ≥0∞) * transLossGlobal P Pb φ /
        (ENNReal.ofReal (1 - γ) * ENNReal.ofReal (1 - γ * KPb)) := by
    change 2 * Z = 2 * rewardLossGlobal R Rb φ / ENNReal.ofReal (1 - γ) +
      2 * ENNReal.ofReal γ * (KRb : ℝ≥0∞) * transLossGlobal P Pb φ /
        (ENNReal.ofReal (1 - γ) * ENNReal.ofReal (1 - γ * KPb))
    have coeff : (KV : ℝ≥0∞) = (KRb : ℝ≥0∞) / ENNReal.ofReal (1-γ*KPb) := by
      change ENNReal.ofReal ((KRb : ℝ) / (1-γ*KPb)) = _
      rw [ENNReal.ofReal_div_of_pos (sub_pos.mpr hA1), ENNReal.ofReal_coe_nnreal]
    simp only [Z, L, coeff, div_eq_mul_inv, ENNReal.mul_inv (Or.inr ENNReal.ofReal_ne_top)
      (Or.inl ENNReal.ofReal_ne_top)]
    ring
  rw [← algebra]
  by_cases htop : L = ⊤
  · simp [Z, htop, ENNReal.top_div_of_ne_top]
  let C := L.toReal / (1-γ)
  have cpos : 0 ≤ C := div_nonneg ENNReal.toReal_nonneg (sub_pos.mpr hM.1.2).le
  have cZ : ENNReal.ofReal C = Z := by
    rw [show C = L.toReal / (1-γ) from rfl, ENNReal.ofReal_div_of_pos (sub_pos.mpr hM.1.2),
      ENNReal.ofReal_toReal htop]
  obtain ⟨Bb, hBb, intW, bellb⟩ := latentFacts πs (φ s) (Classical.arbitrary A)
  have residual (t : S) (b : A) :
      |R t b - Rb (φ t) b| + γ * |(∫ u, W (φ u) ∂P b t) - ∫ x, W x ∂Pb b (φ t)| ≤ L.toReal := by
    let μ := embedTrans P φ t b
    let ν := Pb b (φ t)
    haveI : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map Measurable.of_discrete.aemeasurable
    have mapW : (∫ x, W x ∂μ) = ∫ u, W (φ u) ∂P b t :=
      integral_map Measurable.of_discrete.aemeasurable (intW μ).1
    rw [← mapW]
    apply (ENNReal.ofReal_le_iff_le_toReal htop).mp
    rw [ENNReal.ofReal_add (abs_nonneg _) (mul_nonneg hM.1.1 (abs_nonneg _)), ENNReal.ofReal_mul hM.1.1,
      ← Real.dist_eq (∫ x, W x ∂μ) _, ← edist_dist (∫ x, W x ∂μ) _]
    unfold L
    rw [mul_assoc]
    have hw : wasserstein μ ν ≤ transLossGlobal P Pb φ := le_iSup₂_of_le t b le_rfl
    exact add_le_add (le_iSup₂_of_le t b le_rfl) (mul_le_mul_right
      ((transport KV μ ν W allV.1 (intW μ) (intW ν)).trans (mul_le_mul_right hw _)) _)
  have comparison (τ : Kernel S A) [IsMarkovKernel τ] (c : ℝ) (hc : |c|=1)
      (action : ∀ t, c * ((∑ b, (τ t {b}).toReal * Q πs (φ t) b) - W (φ t)) ≤ 0) :
      c * (vValue R P γ τ s - W (φ s)) ≤ C := by
    obtain ⟨B, hB, intV, bell⟩ := originalFacts τ s (Classical.arbitrary A)
    let q := qValue R P γ τ
    let v := vValue R P γ τ
    let e := fun z : S × A => c * (q z.1 z.2 - Q πs (φ z.1) z.2)
    let D := ⨆ z, e z
    have bounded : BddAbove (Set.range e) := by
      refine ⟨B+Bb, Set.forall_mem_range.mpr fun z => (le_abs_self _).trans ?_⟩
      simp only [e, abs_mul, hc, one_mul]
      exact (abs_sub _ _).trans (add_le_add (hB _ _) (hBb _ _))
    have vBound (t : S) : c * (v t - W (φ t)) ≤ D := by
      have sumE : (∑ b, (τ t {b}).toReal * e (t,b)) ≤ D := calc
        _ ≤ ∑ b, (τ t {b}).toReal * D := Finset.sum_le_sum fun b _ =>
          mul_le_mul_of_nonneg_left (le_ciSup bounded (t,b)) ENNReal.toReal_nonneg
        _ = _ := by rw [← Finset.sum_mul, weightsS, one_mul]
      have eq : (∑ b, (τ t {b}).toReal * e (t,b)) =
          c * (v t - ∑ b, (τ t {b}).toReal * Q πs (φ t) b) := by
        unfold v vValue
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro b _
        simp only [e, q]
        ring
      rw [eq] at sumE
      linarith [action t]
    have cs (u : ℝ) : c*u ≤ |u| := (le_abs_self _).trans_eq (by rw [abs_mul,hc,one_mul])
    have self : D ≤ L.toReal + γ * D := by
      apply ciSup_le
      rintro ⟨t,b⟩
      haveI : IsProbabilityMeasure (embedTrans P φ t b) := Measure.isProbabilityMeasure_map Measurable.of_discrete.aemeasurable
      have intComp : Integrable (fun u => W (φ u)) (P b t) :=
        (intW (embedTrans P φ t b)).comp_measurable Measurable.of_discrete
      have next : c * ((∫ u, v u ∂P b t) - ∫ u, W (φ u) ∂P b t) ≤ D := by
        rw [← integral_sub (intV _) intComp, ← integral_const_mul]
        exact (integral_mono (((intV _).sub intComp).const_mul c) (integrable_const D) vBound).trans_eq
          (by simp)
      change c * (qValue R P γ τ t b - qValue Rb Pb γ πs (φ t) b) ≤ _
      rw [bell, bellb]
      change c * ((R t b + γ * ∫ u, v u ∂P b t) - (Rb (φ t) b + γ * ∫ x, W x ∂Pb b (φ t))) ≤ _
      linarith [cs (R t b - Rb (φ t) b), residual t b,
        mul_le_mul_of_nonneg_left (cs ((∫ u, W (φ u) ∂P b t) - ∫ x, W x ∂Pb b (φ t))) hM.1.1,
        mul_le_mul_of_nonneg_left next hM.1.1]
    exact (vBound s).trans ((le_div_iff₀ (sub_pos.mpr hM.1.2)).mpr (by linarith))
  haveI : Nonempty {τ : Kernel S A // IsMarkovKernel τ} := ⟨⟨π,inferInstance⟩⟩
  have upper : optValue R P γ s ≤ W (φ s) + C := by
    apply ciSup_le
    intro τ
    haveI : IsMarkovKernel τ.1 := τ.2
    have h := comparison τ.1 1 (by norm_num) fun t => by
      rw [one_mul, sub_nonpos]
      calc
        _ ≤ ∑ b, (τ.1 t {b}).toReal * W (φ t) := Finset.sum_le_sum fun b _ =>
          mul_le_mul_of_nonneg_left (greedy πs hopt _ _) ENNReal.toReal_nonneg
        _ = _ := by rw [← Finset.sum_mul, weightsS, one_mul]
    linarith
  have lower := comparison π (-1) (by norm_num) (fun t => by
    change (-1:ℝ) * (W (φ t) - W (φ t)) ≤ 0
    simp)
  rw [← cZ, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (2:ℝ))]
  apply ENNReal.ofReal_le_ofReal
  change optValue R P γ s - vValue R P γ π s ≤ 2*C
  linarith

end DeepMDP
