-- Prove2me | solution 1 for Helfgott.expSum_l2_book
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-08T01:22:58.170869+00:00
-- url     : https://prove2.me/submissions/f488cd1e-d310-4b38-b387-799b1125b5e3

import Mathlib
import Definitions.hex_c9.hex_3e.Def_Helfgott_Smoothings
import Definitions.hex_ef.hex_bb.Def_Helfgott_WeightedCounting
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
open MeasureTheory Set Finset
open scoped BigOperators Topology
open Filter
open Helfgott

theorem orth_pl (n m : ℤ) :
    (∫ t : AddCircle (1 : ℝ), fourier n t * star (fourier m t) ∂AddCircle.haarAddCircle)
      = if n = m then 1 else 0 := by
  have h := fourierCoeff_fourier (T := (1 : ℝ)) n
  have hm : fourierCoeff (T := (1 : ℝ)) (fourier n) m = if m = n then (1 : ℂ) else 0 := by
    rw [h]
    simp [Pi.single_apply]
  rw [fourierCoeff] at hm
  rw [show (∫ t : AddCircle (1 : ℝ), fourier n t * star (fourier m t)
        ∂AddCircle.haarAddCircle)
      = ∫ t : AddCircle (1 : ℝ), fourier (-m) t • fourier n t ∂AddCircle.haarAddCircle from by
    congr 1
    funext t
    simp [smul_eq_mul, fourier_neg, mul_comm]]
  simpa [eq_comm] using hm

theorem finite_pl (X : ℕ) (a : ℕ → ℂ) :
    (∫ α : AddCircle (1 : ℝ), ‖∑ n ∈ Finset.range (X + 1), a n * fourier (n : ℤ) α‖ ^ 2
      ∂AddCircle.haarAddCircle) = ∑ n ∈ Finset.range (X + 1), ‖a n‖ ^ 2 := by
  classical
  set R := Finset.range (X + 1) with hR
  set F : AddCircle (1 : ℝ) → ℂ := fun α => ∑ n ∈ R, a n * fourier (n : ℤ) α with hF
  have hchar : ∀ (m n : ℤ), Integrable (fun α : AddCircle (1 : ℝ) =>
      fourier m α * star (fourier n α)) AddCircle.haarAddCircle := by
    intro m n
    have hc : Continuous fun α : AddCircle (1 : ℝ) => fourier m α * star (fourier n α) :=
      (map_continuous (fourier m)).mul (map_continuous (fourier n)).star
    refine Integrable.mono' (integrable_const (1 : ℝ)) hc.aestronglyMeasurable
      (Filter.Eventually.of_forall fun α => ?_)
    simp [Circle.norm_coe]
  have hexp : ∀ α : AddCircle (1 : ℝ), F α * star (F α) =
      ∑ m ∈ R, ∑ n ∈ R, (a m * fourier (m : ℤ) α) * star (a n * fourier (n : ℤ) α) := by
    intro α
    have h2 : star (∑ n ∈ R, a n * fourier (n : ℤ) α)
        = ∑ n ∈ R, star (a n) * star (fourier (n : ℤ) α) := by
      rw [star_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [star_mul]
      ring
    show (∑ n ∈ R, a n * fourier (n : ℤ) α) * star (∑ n ∈ R, a n * fourier (n : ℤ) α) = _
    rw [h2, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
    rw [star_mul]
    ring
  have hexp2 : ∀ α : AddCircle (1 : ℝ), F α * star (F α) =
      ∑ m ∈ R, ∑ n ∈ R,
        (a m * star (a n)) * (fourier (m : ℤ) α * star (fourier (n : ℤ) α)) := by
    intro α
    rw [hexp α]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
    rw [star_mul]
    ring
  have hterm : ∀ m n : ℕ, Integrable (fun α : AddCircle (1 : ℝ) =>
      (a m * star (a n)) * (fourier (m : ℤ) α * star (fourier (n : ℤ) α)))
      AddCircle.haarAddCircle := fun m n => (hchar m n).const_mul (a m * star (a n))
  have hcollapse : ∀ (c : ℕ → ℂ),
      (∑ t ∈ R ×ˢ R, (c t.1 * star (c t.2)) *
        (if ((t.1 : ℤ) = (t.2 : ℤ)) then (1 : ℂ) else 0))
        = ((∑ n ∈ R, ‖c n‖ ^ 2 : ℝ) : ℂ) := by
    intro c
    rw [Finset.sum_product R R]
    have hinner : ∀ m ∈ R, (∑ n ∈ R, (c m * star (c n)) *
        (if ((m : ℤ) = (n : ℤ)) then (1 : ℂ) else 0)) = c m * star (c m) := by
      intro m hm
      have h1 : ∀ n ∈ R, n ≠ m → (c m * star (c n)) *
          (if ((m : ℤ) = (n : ℤ)) then (1 : ℂ) else 0) = 0 := by
        intro n hn hnm
        have hne : ((m : ℤ) ≠ (n : ℤ)) := fun h => hnm (Eq.symm (by exact_mod_cast h))
        simp [hne]
      have h2 : m ∉ R → (c m * star (c m)) *
          (if ((m : ℤ) = (m : ℤ)) then (1 : ℂ) else 0) = 0 := by
        intro h
        exact absurd hm h
      rw [Finset.sum_eq_single m h1 h2]
      simp
    rw [Finset.sum_congr rfl hinner]
    have hpt : ∀ m ∈ R, c m * star (c m) = ((‖c m‖ ^ 2 : ℝ) : ℂ) := by
      intro m _
      simpa using Complex.mul_conj' (c m)
    rw [Finset.sum_congr rfl hpt]
    push_cast
    rfl
  have hexp3 : ∀ α : AddCircle (1 : ℝ), F α * star (F α) =
      ∑ t ∈ R ×ˢ R,
        (a t.1 * star (a t.2)) * (fourier (t.1 : ℤ) α * star (fourier (t.2 : ℤ) α)) := by
    intro α
    rw [hexp2 α, Finset.sum_product]
  have hcomplex : (∫ α : AddCircle (1 : ℝ), F α * star (F α) ∂AddCircle.haarAddCircle)
      = ((∑ n ∈ R, ‖a n‖ ^ 2 : ℝ) : ℂ) := by
    have h1 : (∫ α : AddCircle (1 : ℝ), F α * star (F α) ∂AddCircle.haarAddCircle) =
        ∫ α : AddCircle (1 : ℝ), ∑ t ∈ R ×ˢ R,
          (a t.1 * star (a t.2)) * (fourier (t.1 : ℤ) α * star (fourier (t.2 : ℤ) α))
          ∂AddCircle.haarAddCircle := by
      congr 1
      funext α
      exact hexp3 α
    rw [h1]
    calc (∫ α : AddCircle (1 : ℝ), ∑ t ∈ R ×ˢ R,
          (a t.1 * star (a t.2)) * (fourier (t.1 : ℤ) α * star (fourier (t.2 : ℤ) α))
          ∂AddCircle.haarAddCircle)
        = ∑ t ∈ R ×ˢ R, (∫ α : AddCircle (1 : ℝ),
            (a t.1 * star (a t.2)) * (fourier (t.1 : ℤ) α * star (fourier (t.2 : ℤ) α))
            ∂AddCircle.haarAddCircle) :=
          integral_finsetSum (R ×ˢ R) (fun t _ => hterm t.1 t.2)
      _ = ∑ t ∈ R ×ˢ R, (a t.1 * star (a t.2)) *
            (if ((t.1 : ℤ) = (t.2 : ℤ)) then (1 : ℂ) else 0) := by
          refine Finset.sum_congr rfl fun t _ => ?_
          have hc : (∫ α : AddCircle (1 : ℝ), (a t.1 * star (a t.2)) *
              (fourier (t.1 : ℤ) α * star (fourier (t.2 : ℤ) α))
              ∂AddCircle.haarAddCircle)
              = (a t.1 * star (a t.2)) * (∫ α : AddCircle (1 : ℝ),
                fourier (t.1 : ℤ) α * star (fourier (t.2 : ℤ) α)
                ∂AddCircle.haarAddCircle) :=
            integral_const_mul (a t.1 * star (a t.2))
              (f := fun α : AddCircle (1 : ℝ) =>
                fourier (t.1 : ℤ) α * star (fourier (t.2 : ℤ) α))
          rw [hc, orth_pl]
      _ = ((∑ n ∈ R, ‖a n‖ ^ 2 : ℝ) : ℂ) := hcollapse a
  have hptre : ∀ α : AddCircle (1 : ℝ), (F α * star (F α)).re = ‖F α‖ ^ 2 := by
    intro α
    have hh : F α * star (F α) = ((‖F α‖ ^ 2 : ℝ) : ℂ) := by
      simpa using Complex.mul_conj' (F α)
    rw [hh, Complex.ofReal_re]
  have hFint : Integrable (fun α : AddCircle (1 : ℝ) => F α * star (F α))
      AddCircle.haarAddCircle := by
    have hcont : Continuous fun α : AddCircle (1 : ℝ) => F α * star (F α) := by
      have h1 : Continuous fun α : AddCircle (1 : ℝ) => F α :=
        continuous_finsetSum _ fun n _ =>
          continuous_const.mul (map_continuous (fourier (n : ℤ)))
      exact h1.mul h1.star
    have hb : ∀ α : AddCircle (1 : ℝ), ‖F α‖ ≤ ∑ n ∈ R, ‖a n‖ := by
      intro α
      refine (norm_sum_le _ _).trans (le_of_eq ?_)
      exact Finset.sum_congr rfl fun n _ => by
        rw [norm_mul]
        simp [Circle.norm_coe]
    refine Integrable.mono' (integrable_const ((∑ n ∈ R, ‖a n‖) ^ 2)) hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun α => ?_)
    rw [norm_mul, norm_star]
    have hbb : ‖F α‖ * ‖F α‖ ≤ (∑ n ∈ R, ‖a n‖) * (∑ n ∈ R, ‖a n‖) :=
      mul_self_le_mul_self (norm_nonneg _) (hb α)
    calc ‖F α‖ * ‖F α‖ ≤ (∑ n ∈ R, ‖a n‖) * (∑ n ∈ R, ‖a n‖) := hbb
      _ = (∑ n ∈ R, ‖a n‖) ^ 2 := by rw [pow_two]
  have hre : (∫ α : AddCircle (1 : ℝ), ‖F α‖ ^ 2 ∂AddCircle.haarAddCircle)
      = (∫ α : AddCircle (1 : ℝ), F α * star (F α) ∂AddCircle.haarAddCircle).re := by
    have h1 : (∫ α : AddCircle (1 : ℝ), ‖F α‖ ^ 2 ∂AddCircle.haarAddCircle)
        = ∫ α : AddCircle (1 : ℝ), (F α * star (F α)).re ∂AddCircle.haarAddCircle :=
      integral_congr_ae (Filter.Eventually.of_forall fun α => (hptre α).symm)
    rw [h1]
    exact integral_re (f := fun α : AddCircle (1 : ℝ) => F α * star (F α)) hFint
  rw [hre, hcomplex, Complex.ofReal_re]

set_option maxHeartbeats 900000 in
theorem solution {a : ℕ → ℂ} (ha : Summable fun n => ‖a n‖) :
    (∫ α : AddCircle (1 : ℝ), ‖expSum a α‖ ^ 2 ∂AddCircle.haarAddCircle)
      = ∑' n, ‖a n‖ ^ 2 := by
  classical
  set B : ℝ := ∑' n, ‖a n‖ with hB
  have hB0 : 0 ≤ B := tsum_nonneg fun n => norm_nonneg _
  have hfourier : ∀ (k : ℤ) (α : AddCircle (1 : ℝ)), ‖fourier k α‖ = 1 := by
    intro k α
    rw [fourier_apply, Circle.norm_coe]
  have hterm : ∀ n, ‖a n‖ ≤ B := fun n =>
    Summable.le_tsum ha n (fun i _ => norm_nonneg (a i))
  have hsq : Summable fun n => ‖a n‖ ^ 2 := by
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) (ha.mul_left B)
    have h1 : 0 ≤ ‖a n‖ := norm_nonneg _
    have h2 := hterm n
    nlinarith
  have hnormX : ∀ (X : ℕ) (α : AddCircle (1 : ℝ)),
      ‖∑ n ∈ Finset.range (X + 1), a n * fourier (n : ℤ) α‖ ≤ B := by
    intro X α
    refine (norm_sum_le _ _).trans ?_
    have hEq : ∑ n ∈ Finset.range (X + 1), ‖a n * fourier (n : ℤ) α‖
        = ∑ n ∈ Finset.range (X + 1), ‖a n‖ := by
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [norm_mul, hfourier n α, mul_one]
    rw [hEq]
    exact Summable.sum_le_tsum _ (fun i _ => norm_nonneg _) ha
  have hFint : ∀ X : ℕ, Integrable (fun α : AddCircle (1 : ℝ) =>
      ‖∑ n ∈ Finset.range (X + 1), a n * fourier (n : ℤ) α‖ ^ 2)
      AddCircle.haarAddCircle := by
    intro X
    have hcont : Continuous fun α : AddCircle (1 : ℝ) =>
        ∑ n ∈ Finset.range (X + 1), a n * fourier (n : ℤ) α :=
      continuous_finsetSum _ (fun n _ => continuous_const.mul (map_continuous (fourier (n : ℤ))))
    refine Integrable.mono' (integrable_const (B ^ 2)) (hcont.norm.pow 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun α => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hnormX X α) 2
  have hlim : ∀ᵐ α : AddCircle (1 : ℝ) ∂AddCircle.haarAddCircle,
      Tendsto (fun X : ℕ => ‖∑ n ∈ Finset.range (X + 1), a n * fourier (n : ℤ) α‖ ^ 2)
        atTop (𝓝 (‖expSum a α‖ ^ 2)) := by
    refine Filter.Eventually.of_forall fun α => ?_
    have hsum : Summable fun n : ℕ => a n * fourier (n : ℤ) α :=
      Summable.of_norm_bounded (g := fun n => ‖a n‖) ha fun n => by
        rw [norm_mul, hfourier n α, mul_one]
    have hp : Tendsto (fun X : ℕ => ∑ n ∈ Finset.range (X + 1), a n * fourier (n : ℤ) α)
        atTop (𝓝 (expSum a α)) := by
      have h1 : Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, a i * fourier (i : ℤ) α)
          atTop (𝓝 (expSum a α)) := hsum.hasSum.tendsto_sum_nat
      exact h1.comp (tendsto_add_atTop_nat 1)
    simpa [expSum] using hp.norm.pow 2
  have hdc := tendsto_integral_of_dominated_convergence
    (μ := AddCircle.haarAddCircle) (F := fun (X : ℕ) (α : AddCircle (1 : ℝ)) =>
      ‖∑ n ∈ Finset.range (X + 1), a n * fourier (n : ℤ) α‖ ^ 2)
    (f := fun (α : AddCircle (1 : ℝ)) => ‖expSum a α‖ ^ 2) (fun _ => B ^ 2)
    (fun X => (hFint X).aestronglyMeasurable)
    (integrable_const (B ^ 2))
    (fun X => Filter.Eventually.of_forall fun α => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hnormX X α) 2)
    hlim
  have hfin : ∀ X : ℕ, (∫ α : AddCircle (1 : ℝ),
      ‖∑ n ∈ Finset.range (X + 1), a n * fourier (n : ℤ) α‖ ^ 2 ∂AddCircle.haarAddCircle)
      = ∑ n ∈ Finset.range (X + 1), ‖a n‖ ^ 2 := fun X => finite_pl X a
  have hsum2 : Tendsto (fun X : ℕ => ∑ n ∈ Finset.range (X + 1), ‖a n‖ ^ 2)
      atTop (𝓝 (∑' n, ‖a n‖ ^ 2)) := by
    have h1 : Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, ‖a i‖ ^ 2) atTop (𝓝 (∑' n, ‖a n‖ ^ 2)) :=
      hsq.hasSum.tendsto_sum_nat
    exact h1.comp (tendsto_add_atTop_nat 1)
  have : Tendsto (fun X : ℕ => ∫ α : AddCircle (1 : ℝ),
      ‖∑ n ∈ Finset.range (X + 1), a n * fourier (n : ℤ) α‖ ^ 2 ∂AddCircle.haarAddCircle)
      atTop (𝓝 (∑' n, ‖a n‖ ^ 2)) := by
    rw [show (∑' n, ‖a n‖ ^ 2) = ∑' n, ‖a n‖ ^ 2 from rfl]
    refine hsum2.congr (fun X => ?_)
    exact (hfin X).symm
  exact tendsto_nhds_unique hdc this