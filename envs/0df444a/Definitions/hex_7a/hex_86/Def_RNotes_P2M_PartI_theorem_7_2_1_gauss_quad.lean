-- Prove2me | Definitions.hex_7a.hex_86.Def_RNotes_P2M_PartI_theorem_7_2_1_gauss_quad
-- name    : RNotes_P2M_PartI_theorem_7_2_1_gauss_quad
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T02:57:00.283739+00:00
-- url     : https://prove2.me/theorems/7a867154-db7c-5a8b-a2c0-a20dc2f9931d
-- title:
--   Lost Notebook formalization support module P2M.PartI.theorem_7_2_1_gauss_quad
-- statement:
--   Support module `RNotes.P2M.PartI.theorem_7_2_1_gauss_quad` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 29 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.theorem_7_2_1_gauss_quad of the rnote repository at 4d5ddaa8.

import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# The quadratic Gauss sum for odd moduli

Clean-room proof that `∑_{n<c} exp(2πi n²/c) = √c` or `i√c` for odd `c`, from the
Jacobi theta transformation formula `Complex.tsum_exp_neg_quadratic` and a residue-class
Poisson summation. No external source is used.
-/
open scoped BigOperators
open Filter Asymptotics
noncomputable section
namespace RNotes.P2M.PartI.GaussQuad

/-- Splitting an integer sum into residue classes modulo `P`. -/
theorem sum_int_eq_sum_range_tsum_mul_add (f : ℤ → ℂ) (hf : Summable f) (P : ℕ) (hP : 0 < P) :
    ∑' (n : ℤ), f n = ∑ r ∈ Finset.range P, ∑' (m : ℤ), f (m * (P : ℤ) + (r : ℤ)) := by
  have hP' : NeZero P := NeZero.of_pos hP
  have hsym : Summable (fun p : ℤ × Fin P => f ((Int.divModEquiv P).symm p)) :=
    (Equiv.summable_iff (Int.divModEquiv P).symm).mpr hf
  have h1 : (∑' (p : ℤ × Fin P), f ((Int.divModEquiv P).symm p)) = ∑' (n : ℤ), f n :=
    Equiv.tsum_eq (Int.divModEquiv P).symm f
  rw [← h1]
  have h2 : (∑' (p : ℤ × Fin P), f ((Int.divModEquiv P).symm p))
      = ∑' (q : Fin P × ℤ), f ((Int.divModEquiv P).symm ((Equiv.prodComm (Fin P) ℤ) q)) := by
    exact (Equiv.tsum_eq (Equiv.prodComm (Fin P) ℤ) _).symm
  rw [h2]
  have hsum : Summable (fun q : Fin P × ℤ => f
      ((Int.divModEquiv P).symm ((Equiv.prodComm (Fin P) ℤ) q))) :=
    (Equiv.summable_iff (Equiv.prodComm (Fin P) ℤ)).mpr hsym
  rw [hsum.tsum_prod]
  simp only [Equiv.prodComm_apply, Prod.swap, Int.divModEquiv_symm_apply]
  rw [tsum_fintype]
  rw [Fin.sum_univ_eq_sum_range (fun n => ∑' (m : ℤ), f (m * (P : ℤ) + ((n : ℤ)))) P]

/-- A bounded coefficient times a Gaussian is summable. -/
theorem summable_mul_cexp_neg_pi_mul_sq (c : ℤ → ℂ) (hc : ∀ n, ‖c n‖ ≤ 1)
    (t : ℂ) (ht : 0 < t.re) :
    Summable (fun n : ℤ => c n * Complex.exp (-(Real.pi : ℂ) * t * (n : ℂ) ^ 2)) := by
  have hI : (Complex.I * t).im = t.re := by simp [Complex.mul_im]
  have hsum : Summable (fun n : ℤ => jacobiTheta₂_term n 0 (Complex.I * t)) := by
    rw [summable_jacobiTheta₂_term_iff]
    rw [hI]; exact ht
  have hbound : Summable (fun n : ℤ => ‖jacobiTheta₂_term n 0 (Complex.I * t)‖) := hsum.norm
  apply Summable.of_norm_bounded hbound
  intro n
  have heq : Complex.exp (-(Real.pi : ℂ) * t * (n : ℂ) ^ 2)
      = jacobiTheta₂_term n 0 (Complex.I * t) := by
    unfold jacobiTheta₂_term
    congr 1
    simp only [mul_zero]
    linear_combination (-(Real.pi : ℂ) * t * (n : ℂ) ^ 2) * Complex.I_sq
  rw [heq]
  calc ‖c n * jacobiTheta₂_term n 0 (Complex.I * t)‖
      = ‖c n‖ * ‖jacobiTheta₂_term n 0 (Complex.I * t)‖ := norm_mul _ _
    _ ≤ 1 * ‖jacobiTheta₂_term n 0 (Complex.I * t)‖ :=
        mul_le_mul_of_nonneg_right (hc n) (norm_nonneg _)
    _ = ‖jacobiTheta₂_term n 0 (Complex.I * t)‖ := one_mul _

/-- `P ^ 2 * t` has positive real part iff `t` does. -/
theorem sq_mul_re_pos_iff (P : ℕ) (hP : 0 < P) (t : ℂ) :
    0 < ((P : ℂ) ^ 2 * t).re ↔ 0 < t.re := by
  rw [← Complex.ofReal_natCast P, ← Complex.ofReal_pow, Complex.re_ofReal_mul]
  exact mul_pos_iff_of_pos_left (by positivity)

/-- `1 / w` has positive real part iff `w` does. -/
theorem one_div_re_pos_iff (w : ℂ) : 0 < (1 / w).re ↔ 0 < w.re := by
  rw [one_div, Complex.inv_re]
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  · exact div_pos_iff_of_pos_right (Complex.normSq_pos.mpr hw)

/-- The residue-class Poisson formula. -/
theorem residue_poisson (P : ℕ) (hP : 0 < P) (r : ℤ) (t : ℂ) (ht : 0 < t.re) :
    ((P : ℂ)^2 * t) ^ ((1/2 : ℂ)) * ∑' (m : ℤ), Complex.exp
        (-(Real.pi : ℂ) * t * (((m : ℂ) * (P : ℂ) + (r : ℂ))^2))
    = ∑' (k : ℤ), Complex.exp (-(Real.pi : ℂ) * (1 / (((P : ℂ)^2 * t))) * (k : ℂ)^2) * Complex.exp
        (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (r : ℂ) / (P : ℂ)) := by
  have hP0 : (P : ℂ) ≠ 0 := by exact_mod_cast (by omega : P ≠ 0)
  have hP2 : ((P : ℂ)^2) ≠ 0 := pow_ne_zero 2 hP0
  have ht0 : t ≠ 0 := by intro h; rw [h] at ht; simp at ht
  have hA0 : ((P : ℂ)^2 * t) ≠ 0 := mul_ne_zero hP2 ht0
  have hAre : 0 < (((P : ℂ)^2 * t)).re := (sq_mul_re_pos_iff P hP t).mpr ht
  have hPoisson := Complex.tsum_exp_neg_quadratic (a := ((P:ℂ)^2 * t)) hAre (-((P:ℂ) * t * (r:ℂ)))
  have hsplit : (fun m : ℤ => Complex.exp (-(Real.pi : ℂ) * t * (((m : ℂ) * (P : ℂ) + (r : ℂ))^2)))
      = (fun m : ℤ => Complex.exp (-(Real.pi : ℂ) * ((P:ℂ)^2 * t) * (m:ℂ)^2 + 2 * (Real.pi:ℂ) *
          (-((P:ℂ)*t*(r:ℂ))) * (m:ℂ)) * Complex.exp (-(Real.pi:ℂ) * t * (r:ℂ)^2)) := by
    funext m
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [hsplit, tsum_mul_right] at *
  rw [hPoisson]
  have hcp : ((P:ℂ)^2 * t) ^ ((1/2:ℂ)) ≠ 0 := by
    rw [Complex.cpow_ne_zero_iff]
    left; exact hA0
  have hcancel : ((P:ℂ)^2 * t) ^ ((1/2:ℂ)) * (1 / (((P:ℂ)^2 * t) ^ ((1/2:ℂ)))) = 1 := by
    field_simp
  have hpush : (∑' (n : ℤ), Complex.exp
      (-(Real.pi:ℂ) / ((P:ℂ)^2 * t) * (↑n + Complex.I * -((P:ℂ) * t * ↑r)) ^ 2)) * Complex.exp
          (-(Real.pi:ℂ) * t * (r:ℂ)^2)
      = ∑' (n : ℤ), (Complex.exp (-(Real.pi:ℂ) / ((P:ℂ)^2 * t) *
          (↑n + Complex.I * -((P:ℂ) * t * ↑r)) ^ 2) * Complex.exp
              (-(Real.pi:ℂ) * t * (r:ℂ)^2)) := by
    rw [tsum_mul_right]
  have hterm : ∀ k : ℤ, Complex.exp
      (-(Real.pi:ℂ) / ((P:ℂ)^2 * t) * ((k:ℂ) + Complex.I * -((P:ℂ) * t * (r:ℂ))) ^ 2) * Complex.exp
          (-(Real.pi:ℂ) * t * (r:ℂ)^2)
      = Complex.exp (-(Real.pi : ℂ) * (1 / (((P : ℂ)^2 * t))) * (k : ℂ)^2) * Complex.exp
          (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (r : ℂ) / (P : ℂ)) := by
    intro k
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    field_simp
    linear_combination (-((P:ℂ)^2 * t^2 * (r:ℂ)^2)) * Complex.I_sq
  calc ((P:ℂ)^2 * t) ^ ((1/2:ℂ)) *
      ((1 / (((P:ℂ)^2 * t) ^ ((1/2:ℂ))) *
          (∑' (n : ℤ), Complex.exp (-(Real.pi:ℂ) / ((P:ℂ)^2 * t) *
              (↑n + Complex.I * -((P:ℂ) * t * ↑r)) ^ 2))) * Complex.exp
                  (-(Real.pi:ℂ) * t * (r:ℂ)^2))
      = (((P:ℂ)^2 * t) ^ ((1/2:ℂ)) * (1 / (((P:ℂ)^2 * t) ^ ((1/2:ℂ))))) *
          ((∑' (n : ℤ), Complex.exp (-(Real.pi:ℂ) / ((P:ℂ)^2 * t) *
              (↑n + Complex.I * -((P:ℂ) * t * ↑r)) ^ 2)) * Complex.exp
                  (-(Real.pi:ℂ) * t * (r:ℂ)^2)) := by ring
    _ = (∑' (n : ℤ), Complex.exp (-(Real.pi:ℂ) / ((P:ℂ)^2 * t) *
        (↑n + Complex.I * -((P:ℂ) * t * ↑r)) ^ 2)) * Complex.exp
            (-(Real.pi:ℂ) * t * (r:ℂ)^2) := by rw [hcancel, one_mul]
    _ = ∑' (k : ℤ), Complex.exp (-(Real.pi : ℂ) * (1 / (((P : ℂ)^2 * t))) * (k : ℂ)^2) * Complex.exp
        (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (r : ℂ) / (P : ℂ)) := by
        rw [hpush]
        apply tsum_congr hterm

/-- The cusp limit: a Gaussian sum against a bounded coefficient tends to the value at `0`. -/
theorem cusp_limit {α : Type*} {l : Filter α} (W : α → ℂ)
    (hW : Filter.Tendsto (fun x => (W x).re) l Filter.atTop)
    (g : ℤ → ℂ) (hg1 : ∀ k, ‖g k‖ ≤ 1) (hg0 : g 0 = 1) :
    Filter.Tendsto (fun x => ∑' (k : ℤ), Complex.exp (-(Real.pi : ℂ) * W x * (k : ℂ)^2) * g k) l
        (nhds 1) := by
  have hIsum : Summable (fun k : ℤ => jacobiTheta₂_term k 0 Complex.I) := by
    rw [summable_jacobiTheta₂_term_iff]
    simp
  have hbound : Summable (fun k : ℤ => Real.exp (-Real.pi * ((k : ℝ))^2)) := by
    have h := hIsum.norm
    simpa [norm_jacobiTheta₂_term] using h
  have hnorm : ∀ (x : α) (k : ℤ), ‖Complex.exp (-(Real.pi : ℂ) * W x * (k : ℂ)^2)‖ = Real.exp
      (-Real.pi * ((k:ℝ))^2 * (W x).re) := by
    intro x k
    rw [Complex.norm_exp]
    congr 1
    have hk2re : (((k : ℂ)^2 : ℂ)).re = ((k : ℝ))^2 := by
      simp [pow_two, Complex.intCast_re, Complex.intCast_im]
    have hk2im : (((k : ℂ)^2 : ℂ)).im = 0 := by
      simp [pow_two, Complex.mul_im, Complex.intCast_re, Complex.intCast_im]
    simp [pow_two, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hpt : ∀ k : ℤ, Filter.Tendsto (fun x => Complex.exp (-(Real.pi : ℂ) * W x * (k : ℂ)^2) * g k)
      l (nhds (if k = 0 then 1 else 0)) := by
    intro k
    by_cases hk : k = 0
    · subst hk
      simp only [ite_true]
      have heq : (fun x => Complex.exp (-(Real.pi : ℂ) * W x * ((0 : ℤ) : ℂ)^2) * g 0) = fun _ =>
          (1:ℂ) := by
        funext x
        simp [hg0]
      rw [heq]
      exact tendsto_const_nhds
    · simp only [hk, ite_false]
      apply (tendsto_zero_iff_norm_tendsto_zero).mpr
      have hkr : ((k : ℝ)) ≠ 0 := by exact_mod_cast hk
      have hneg : -Real.pi * ((k:ℝ))^2 < 0 := by
        apply mul_neg_of_neg_of_pos
        · exact neg_lt_zero.mpr Real.pi_pos
        · positivity
      have harg : Filter.Tendsto (fun x => -Real.pi * ((k:ℝ))^2 * (W x).re) l Filter.atBot :=
        Filter.Tendsto.const_mul_atTop_of_neg hneg hW
      have hexp : Filter.Tendsto (fun x => Real.exp (-Real.pi * ((k:ℝ))^2 * (W x).re)) l (nhds 0) :=
        Real.tendsto_exp_atBot.comp harg
      refine squeeze_zero (fun x => norm_nonneg _) (fun x => ?_) hexp
      calc ‖Complex.exp (-(Real.pi : ℂ) * W x * (k : ℂ)^2) * g k‖
          = ‖Complex.exp (-(Real.pi : ℂ) * W x * (k : ℂ)^2)‖ * ‖g k‖ := norm_mul _ _
        _ ≤ ‖Complex.exp (-(Real.pi : ℂ) * W x * (k : ℂ)^2)‖ * 1 :=
            mul_le_mul_of_nonneg_left (hg1 k) (norm_nonneg _)
        _ = Real.exp (-Real.pi * ((k:ℝ))^2 * (W x).re) := by rw [hnorm, mul_one]
  have hdom : ∀ᶠ (x : α) in l, ∀ (k : ℤ), ‖Complex.exp (-(Real.pi : ℂ) * W x * (k : ℂ)^2) * g k‖ ≤
      Real.exp (-Real.pi * ((k:ℝ))^2) := by
    have hev := hW.eventually_ge_atTop 1
    filter_upwards [hev] with x hx k
    calc ‖Complex.exp (-(Real.pi : ℂ) * W x * (k : ℂ)^2) * g k‖
        = ‖Complex.exp (-(Real.pi : ℂ) * W x * (k : ℂ)^2)‖ * ‖g k‖ := norm_mul _ _
      _ ≤ ‖Complex.exp (-(Real.pi : ℂ) * W x * (k : ℂ)^2)‖ * 1 :=
          mul_le_mul_of_nonneg_left (hg1 k) (norm_nonneg _)
      _ = Real.exp (-Real.pi * ((k:ℝ))^2 * (W x).re) := by rw [hnorm, mul_one]
      _ ≤ Real.exp (-Real.pi * ((k:ℝ))^2 * 1) := by
          apply Real.exp_le_exp.mpr
          apply mul_le_mul_of_nonpos_left hx
          nlinarith [Real.pi_pos, sq_nonneg ((k:ℝ))]
      _ = Real.exp (-Real.pi * ((k:ℝ))^2) := by ring_nf
  have hlim := tendsto_tsum_of_dominated_convergence hbound hpt hdom
  have hsum1 : (∑' (k : ℤ), (if k = 0 then (1:ℂ) else 0)) = 1 := by
    simp
  simpa [hsum1] using hlim

/-- Normalized residue-class limit. -/
theorem normalized_residue {α : Type*} {l : Filter α} (P : ℕ) (hP : 0 < P) (r : ℤ)
    (t : α → ℂ)
    (ht : Filter.Tendsto (fun x => (1 / (((P : ℂ) ^ 2 * t x))).re) l Filter.atTop) :
    Filter.Tendsto (fun x => (((P : ℂ)^2 * t x) ^ ((1/2 : ℂ))) * ∑' (m : ℤ), Complex.exp
        (-(Real.pi : ℂ) * t x * (((m : ℂ) * (P : ℂ) + (r : ℂ))^2))) l (nhds 1) := by
  have hret : ∀ᶠ x in l, 0 < (t x).re := by
    filter_upwards [ht.eventually_gt_atTop 0] with x hx
    exact (sq_mul_re_pos_iff P hP (t x)).mp ((one_div_re_pos_iff _).mp hx)
  have hg1 : ∀ k : ℤ, ‖Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (r : ℂ) / (P : ℂ))‖ ≤
      1 := by
    intro k
    have hre : (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (r : ℂ) / (P : ℂ)).re = 0 := by
      simp [Complex.mul_re, Complex.mul_im, Complex.div_re,
        Complex.I_re, Complex.I_im, Complex.intCast_im, Complex.intCast_re,
        Complex.natCast_im, Complex.natCast_re, Complex.ofReal_re, Complex.ofReal_im]
    rw [Complex.norm_exp, hre]
    simp
  have hg0 : (fun k : ℤ => Complex.exp
      (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (r : ℂ) / (P : ℂ))) 0 = 1 := by
    simp
  have hN4 := cusp_limit (fun x => 1 / (((P : ℂ)^2 * t x))) ht
      (fun k : ℤ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (r : ℂ) / (P : ℂ))) hg1
          hg0
  apply Filter.Tendsto.congr' _ hN4
  filter_upwards [hret] with x hx
  exact (residue_poisson P hP r (t x) hx).symm

/-- Normalized periodic cusp limit. -/
theorem normalized_periodic {α : Type*} {l : Filter α} (P : ℕ) (hP : 0 < P) (c : ℤ → ℂ)
    (hper : Function.Periodic c ((P : ℤ))) (hbd : ∀ n, ‖c n‖ ≤ 1) (t : α → ℂ)
    (ht : Filter.Tendsto (fun x => (1 / (((P : ℂ) ^ 2 * t x))).re) l Filter.atTop) :
    Filter.Tendsto (fun x => (((P : ℂ)^2 * t x) ^ ((1/2 : ℂ))) * ∑' (n : ℤ), c n * Complex.exp
        (-(Real.pi : ℂ) * t x * (n : ℂ)^2)) l (nhds (∑ r ∈ Finset.range P, c ((r : ℤ)))) := by
  have hret : ∀ᶠ x in l, 0 < (t x).re := by
    filter_upwards [ht.eventually_gt_atTop 0] with x hx
    exact (sq_mul_re_pos_iff P hP (t x)).mp ((one_div_re_pos_iff _).mp hx)
  have hcr : ∀ (r m : ℤ), c (m * (P:ℤ) + r) = c r := by
    intro r m
    have h := (hper.int_mul m) r
    simpa [add_comm] using h
  have hcast : ∀ (m r : ℤ), (((m * (P:ℤ) + r : ℤ)) : ℂ) = (m:ℂ) * (P:ℂ) + (r:ℂ) := by
    intro m r
    push_cast
    ring
  have hsplit : ∀ᶠ x in l, (∑' (n : ℤ), c n * Complex.exp (-(Real.pi : ℂ) * t x * (n : ℂ)^2))
      = ∑ r ∈ Finset.range P, c ((r:ℤ)) *
          (∑' (m : ℤ), Complex.exp (-(Real.pi : ℂ) * t x *
              (((m : ℂ) * (P : ℂ) + ((r:ℤ) : ℂ))^2))) := by
    filter_upwards [hret] with x hx
    have hsumm : Summable (fun n : ℤ => c n * Complex.exp (-(Real.pi : ℂ) * t x * (n : ℂ)^2)) :=
      summable_mul_cexp_neg_pi_mul_sq c hbd (t x) hx
    have h1 := sum_int_eq_sum_range_tsum_mul_add
        (fun n : ℤ => c n * Complex.exp (-(Real.pi : ℂ) * t x * (n : ℂ)^2)) hsumm P hP
    rw [h1]
    apply Finset.sum_congr rfl
    intro r hr
    have hinner : (∑' (m : ℤ), c (m * (P:ℤ) + ((r:ℕ) : ℤ)) * Complex.exp
        (-(Real.pi : ℂ) * t x * (((m * (P:ℤ) + ((r:ℕ):ℤ) : ℤ)) : ℂ)^2))
        = c ((r:ℤ)) * (∑' (m : ℤ), Complex.exp
            (-(Real.pi : ℂ) * t x * (((m : ℂ) * (P : ℂ) + ((r:ℤ) : ℂ))^2))) := by
      have hterm : ∀ m : ℤ, c (m * (P:ℤ) + ((r:ℕ) : ℤ)) * Complex.exp
          (-(Real.pi : ℂ) * t x * (((m * (P:ℤ) + ((r:ℕ):ℤ) : ℤ)) : ℂ)^2)
          = c ((r:ℤ)) * Complex.exp (-(Real.pi : ℂ) * t x *
              (((m : ℂ) * (P : ℂ) + ((r:ℤ) : ℂ))^2)) := by
        intro m
        have e1 : c (m * (P:ℤ) + ((r:ℕ) : ℤ)) = c ((r:ℤ)) := by
          have := hcr ((r:ℤ)) m
          simpa using this
        have e2 : ((((m * (P:ℤ) + ((r:ℕ):ℤ) : ℤ)) : ℂ)) = ((m : ℂ) * (P : ℂ) + ((r:ℤ) : ℂ)) := by
          have := hcast m ((r:ℤ))
          simp
        rw [e1, e2]
      rw [tsum_congr hterm, tsum_mul_left]
    simpa using hinner
  have hlim : Filter.Tendsto (fun x => ∑ r ∈ Finset.range P, c ((r:ℤ)) *
      ((((P : ℂ)^2 * t x) ^ ((1/2 : ℂ))) * ∑' (m : ℤ), Complex.exp
          (-(Real.pi : ℂ) * t x * (((m : ℂ) * (P : ℂ) + ((r:ℤ) : ℂ))^2)))) l
              (nhds (∑ r ∈ Finset.range P, c ((r:ℤ)))) := by
    apply tendsto_finsetSum
    intro r hr
    have h5 := normalized_residue P hP ((r:ℤ)) t ht
    have hc := Filter.Tendsto.const_mul (c ((r:ℤ))) h5
    simpa [mul_one] using hc
  apply Filter.Tendsto.congr' _ hlim
  filter_upwards [hret, hsplit] with x hx hs
  rw [hs, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r hr
  ring

/-! ## The theta transformation at the rational cusp -/

/-- The two parameters of the twisted theta identity. -/
def cA (p : ℕ) (s : ℝ) : ℂ := ((s : ℂ))⁻¹ - 2 * Complex.I / (p : ℂ)

def cW (p : ℕ) (s : ℝ) : ℂ := 4 * (s : ℂ) / (p : ℂ)^2 + 2 * Complex.I / (p : ℂ)

/-- `exp(2πi n²/p)` is `p`-periodic. -/
theorem c1_periodic (p : ℕ) (hp : 0 < p) (n : ℤ) :
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((((n + (p : ℤ)) : ℤ) : ℂ)^2 / (p : ℂ)))
      = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((n : ℂ)^2 / (p : ℂ))) := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hp)
  have h : 2 * (Real.pi : ℂ) * Complex.I * ((((n + (p : ℤ)) : ℤ) : ℂ)^2 / (p : ℂ))
      = 2 * (Real.pi : ℂ) * Complex.I * ((n : ℂ)^2 / (p : ℂ))
        + (2 * n + (p : ℤ) : ℤ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast
    field_simp
    ring
  rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Its norm is `1`. -/
theorem c1_norm (p : ℕ) (n : ℤ) :
    ‖Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((n : ℂ)^2 / (p : ℂ)))‖ ≤ 1 := by
  rw [Complex.norm_exp]
  have hn : (((n : ℂ)^2 / (p : ℂ))).im = 0 := by
    rw [Complex.div_im]
    have hni : (((n : ℂ)^2)).im = 0 := by
      simp [pow_two, Complex.mul_im, Complex.intCast_re, Complex.intCast_im]
    have hpi : ((p : ℂ)).im = 0 := by simp
    rw [hni, hpi]
    ring
  have hre : (2 * (Real.pi : ℂ) * Complex.I * ((n : ℂ)^2 / (p : ℂ))).re = 0 := by
    simp [Complex.mul_re, Complex.mul_im, hn]
  rw [hre]
  simp

/-- `exp(-πi n² p / 2)` is `2`-periodic. -/
theorem c2_periodic (p : ℕ) (n : ℤ) :
    Complex.exp (-(Real.pi : ℂ) * Complex.I * ((((n + 2 : ℤ) : ℂ)^2 * (p : ℂ) / 2)))
      = Complex.exp (-(Real.pi : ℂ) * Complex.I * ((n : ℂ)^2 * (p : ℂ) / 2)) := by
  have h : -(Real.pi : ℂ) * Complex.I * ((((n + 2 : ℤ) : ℂ)^2 * (p : ℂ) / 2))
      = -(Real.pi : ℂ) * Complex.I * ((n : ℂ)^2 * (p : ℂ) / 2)
        + (-(n + 1) * (p : ℤ) : ℤ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Its norm is `1`. -/
theorem c2_norm (p : ℕ) (n : ℤ) :
    ‖Complex.exp (-(Real.pi : ℂ) * Complex.I * ((n : ℂ)^2 * (p : ℂ) / 2))‖ ≤ 1 := by
  rw [Complex.norm_exp]
  have hn : (((n : ℂ)^2 * (p : ℂ) / 2)).im = 0 := by
    rw [Complex.div_im]
    have hni : (((n : ℂ)^2)).im = 0 := by
      simp [pow_two, Complex.mul_im, Complex.intCast_re, Complex.intCast_im]
    have hpi : ((p : ℂ)).im = 0 := by simp
    have h1 : (((n : ℂ)^2 * (p : ℂ))).im = 0 := by
      simp [Complex.mul_im, hni, hpi]
    rw [h1]
    simp
  have hre : (-(Real.pi : ℂ) * Complex.I * ((n : ℂ)^2 * (p : ℂ) / 2)).re = 0 := by
    simp [Complex.mul_re, Complex.mul_im, hn]
  rw [hre]
  simp

/-- The real part of `a`. -/
theorem cA_re (p : ℕ) (s : ℝ) (hs : 0 < s) : (cA p s).re = s⁻¹ := by
  have h1 : (((s : ℂ))⁻¹).re = s⁻¹ := by
    rw [← Complex.ofReal_inv, Complex.ofReal_re]
  have h2 : (2 * Complex.I / (p : ℂ)).re = 0 := by
    rw [Complex.div_re]
    simp [Complex.mul_re, Complex.mul_im, Complex.normSq]
  rw [cA, Complex.sub_re, h1, h2, sub_zero]

/-- The twisted theta identity: `L s = a^{-1/2} R s`. -/
theorem twisted (p : ℕ) (hp : 1 ≤ p) (s : ℝ) (hs : 0 < s) :
    (∑' n : ℤ, Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((n : ℂ)^2 / (p : ℂ))) *
        Complex.exp (-(Real.pi : ℂ) * ((s : ℂ))⁻¹ * (n : ℂ)^2)) =
    1 / ((cA p s) ^ ((1/2 : ℂ))) *
      ∑' n : ℤ, Complex.exp (-(Real.pi : ℂ) * Complex.I * ((n : ℂ)^2 * (p : ℂ) / 2)) *
        Complex.exp (-(Real.pi : ℂ) * (cW p s)⁻¹ * (n : ℂ)^2) := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  have hs0 : (s : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hs)
  have hAre : (0:ℝ) < (cA p s).re := by
    rw [cA_re p s hs]
    exact inv_pos.mpr hs
  have hkey : (1 : ℂ) / (cA p s) = Complex.I * (p : ℂ) / 2 + 1 / (cW p s) := by
    have hA' : cA p s ≠ 0 := Complex.ne_zero_of_re_pos hAre
    have e1 : (s : ℂ) * (s : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hs0
    have e2 : (p : ℂ) * (p : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hp0
    have hc : cA p s * (Complex.I * (p : ℂ) / 2 * cW p s + 1) = cW p s := by
      simp only [cA, cW]
      linear_combination (2 * Complex.I * (p:ℂ) * ((p:ℂ)⁻¹)^2) * e1
        + (4 * Complex.I * (p:ℂ)⁻¹ - (s:ℂ)⁻¹ + 4 * (s:ℂ) * ((p:ℂ)⁻¹)^2) * e2
        + ((p:ℂ) * (s:ℂ)⁻¹ * (p:ℂ)⁻¹ - 4 * (p:ℂ) * (s:ℂ) * ((p:ℂ)⁻¹)^3
            - 2 * Complex.I * (p:ℂ) * ((p:ℂ)⁻¹)^2) * Complex.I_sq
    have hW' : cW p s ≠ 0 := by
      intro h
      rw [h] at hc
      simp [hA'] at hc
    have f1 : cA p s * (cA p s)⁻¹ = 1 := mul_inv_cancel₀ hA'
    have f2 : cW p s * (cW p s)⁻¹ = 1 := mul_inv_cancel₀ hW'
    linear_combination (-(cA p s)⁻¹ * (cW p s)⁻¹) * hc
      + ((cW p s)⁻¹ * (Complex.I * (p:ℂ) / 2 * cW p s + 1)) * f1
      - ((cA p s)⁻¹ - Complex.I * (p:ℂ) / 2) * f2
  have hP := Complex.tsum_exp_neg_mul_int_sq (a := cA p s) hAre
  have hL : ∀ n : ℤ, Complex.exp (-(Real.pi : ℂ) * (cA p s) * (n : ℂ)^2)
      = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((n : ℂ)^2 / (p : ℂ))) *
          Complex.exp (-(Real.pi : ℂ) * ((s : ℂ))⁻¹ * (n : ℂ)^2) := by
    intro n
    rw [← Complex.exp_add]
    congr 1
    simp only [cA]
    ring
  have hR : ∀ n : ℤ, Complex.exp (-(Real.pi : ℂ) / (cA p s) * (n : ℂ)^2)
      = Complex.exp (-(Real.pi : ℂ) * Complex.I * ((n : ℂ)^2 * (p : ℂ) / 2)) *
          Complex.exp (-(Real.pi : ℂ) * (cW p s)⁻¹ * (n : ℂ)^2) := by
    intro n
    rw [← Complex.exp_add]
    congr 1
    have h1 : -(Real.pi : ℂ) / (cA p s) = -(Real.pi : ℂ) * ((1:ℂ) / (cA p s)) := by ring
    rw [h1, hkey]
    ring
  rw [tsum_congr hL, tsum_congr hR] at hP
  exact hP

/-- The real part of `w`. -/
theorem cW_re (p : ℕ) (s : ℝ) : (cW p s).re = 4 * s / (p:ℝ)^2 := by
  have h2 : (2 * Complex.I / (p : ℂ)).re = 0 := by
    rw [Complex.div_re]
    simp [Complex.mul_re, Complex.mul_im, Complex.normSq]
  have h1 : (4 * (s : ℂ) / (p : ℂ)^2).re = 4 * s / (p:ℝ)^2 := by
    have h : (4 * (s : ℂ) / (p : ℂ)^2) = (((4*s : ℝ) / (p:ℝ)^2 : ℝ) : ℂ) := by
      push_cast
      ring
    calc (4 * (s : ℂ) / (p : ℂ)^2).re = ((((4*s : ℝ) / (p:ℝ)^2 : ℝ) : ℂ)).re :=
          congrArg Complex.re h
      _ = 4 * s / (p:ℝ)^2 := Complex.ofReal_re _
  rw [cW, Complex.add_re, h1, h2, add_zero]

theorem cpow_half_mul_aux (K : ℂ) {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) :
    K * a ^ (1/2 : ℂ) * b ^ (1/2 : ℂ) = K * (a * b) ^ (1/2 : ℂ) := by
  have ha0 := Complex.ne_zero_of_re_pos ha
  have hb0 := Complex.ne_zero_of_re_pos hb
  have h1 := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl ha))
  have h2 := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hb))
  have hlog : Complex.log (a * b) = Complex.log a + Complex.log b :=
    (Complex.log_mul_eq_add_log_iff ha0 hb0).mpr
      ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩
  rw [mul_assoc, Complex.cpow_def_of_ne_zero ha0, Complex.cpow_def_of_ne_zero hb0,
    Complex.cpow_def_of_ne_zero (mul_ne_zero ha0 hb0), hlog, ← Complex.exp_add, add_mul]

/-- The square-root constant identity. -/
theorem sqrt_const (p : ℕ) (hp : 1 ≤ p) (s : ℝ) (hs : 0 < s) :
    (((p : ℂ)^2 * ((s : ℂ))⁻¹) ^ ((1/2 : ℂ)))
      = (((Real.sqrt (p : ℝ) : ℂ)) * Complex.exp ((Real.pi : ℂ) * Complex.I / 4) /
          (Real.sqrt 2 : ℂ)) *
        ((cA p s) ^ ((1/2 : ℂ))) * (((4 * (cW p s)⁻¹)) ^ ((1/2 : ℂ))) := by
  have hpR : (0:ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hW0 : cW p s ≠ 0 := Complex.ne_zero_of_re_pos (by
    rw [cW_re p s]; exact div_pos (by linarith) (pow_pos hpR 2))
  have hAre : 0 < (cA p s).re := by rw [cA_re p s hs]; exact inv_pos.mpr hs
  have hBre : 0 < (4 * (cW p s)⁻¹).re := by
    have hWre : 0 < (cW p s).re := by
      rw [cW_re p s]
      exact div_pos (by linarith) (pow_pos hpR 2)
    have e : (4 * (cW p s)⁻¹ : ℂ) = ((4:ℝ):ℂ) * (cW p s)⁻¹ := by norm_num
    rw [e, Complex.re_ofReal_mul, Complex.inv_re]
    exact mul_pos (by norm_num) (div_pos hWre (Complex.normSq_pos.mpr hW0))
  have hr : (0:ℝ) < 2 * p / s := div_pos (mul_pos two_pos hpR) hs
  have hcpos : (0:ℝ) < (p:ℝ)^2 / s := div_pos (pow_pos hpR 2) hs
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hpR.ne'
  have hs0 : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hab : cA p s * (4 * (cW p s)⁻¹) = (((2 * p / s : ℝ)) : ℂ) * (-Complex.I) := by
    have e1 : (s:ℂ) * (s:ℂ)⁻¹ = 1 := mul_inv_cancel₀ hs0
    have e2 : (p:ℂ) * (p:ℂ)⁻¹ = 1 := mul_inv_cancel₀ hp0
    have key : cA p s * 4 = (((2 * p / s : ℝ)) : ℂ) * (-Complex.I) * cW p s := by
      simp only [cA, cW]; push_cast
      linear_combination (8 * Complex.I * (p:ℂ)⁻¹ * ((p:ℂ) * (p:ℂ)⁻¹)) * e1
        + (8 * Complex.I * (p:ℂ)⁻¹ - 4 * (s:ℂ)⁻¹) * e2
        + (4 * (s:ℂ)⁻¹ * ((p:ℂ) * (p:ℂ)⁻¹)) * Complex.I_sq
    calc cA p s * (4 * (cW p s)⁻¹) = (cA p s * 4) * (cW p s)⁻¹ := by ring
      _ = _ := by rw [key, mul_assoc, mul_inv_cancel₀ hW0, mul_one]
  have hc : (p : ℂ)^2 * ((s : ℂ))⁻¹ = (((p:ℝ)^2 / s : ℝ) : ℂ) := by push_cast; ring
  have hsq : ∀ x : ℝ, 0 < x →
      ((Real.sqrt x : ℝ) : ℂ) = Complex.exp (((Real.log x : ℝ) : ℂ) * (1/2)) := by
    intro x hx
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx, Complex.ofReal_exp]
    simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
  have hnI : (-Complex.I) ≠ 0 := neg_ne_zero.mpr Complex.I_ne_zero
  rw [cpow_half_mul_aux _ hAre hBre, hab, hc,
    Complex.cpow_def_of_ne_zero (x := (((p:ℝ)^2 / s : ℝ) : ℂ))
      (Complex.ofReal_ne_zero.mpr hcpos.ne'),
    Complex.cpow_def_of_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') hnI),
    ← Complex.ofReal_log hcpos.le, Complex.log_ofReal_mul hr hnI, Complex.log_neg_I,
    hsq (p:ℝ) hpR, hsq 2 two_pos, ← Complex.exp_add, ← Complex.exp_sub, ← Complex.exp_add]
  congr 1
  rw [Real.log_div (pow_ne_zero 2 hpR.ne') hs.ne', Real.log_div (mul_pos two_pos hpR).ne' hs.ne',
    Real.log_mul two_ne_zero hpR.ne', Real.log_pow]
  push_cast
  ring

/-- The real-part computations for the two cusp limits. -/
theorem inv_re1 (p : ℕ) (hp : 1 ≤ p) (s : ℝ) (hs : 0 < s) :
    (1 / ((p : ℂ)^2 * ((s : ℂ))⁻¹)).re = s / (p : ℝ)^2 := by
  have h : (1 / ((p : ℂ)^2 * ((s : ℂ))⁻¹)) = ((s / (p:ℝ)^2 : ℝ) : ℂ) := by
    push_cast
    rw [one_div, mul_inv, inv_inv, div_eq_mul_inv, mul_comm]
  rw [h, Complex.ofReal_re]

theorem inv_re5 (p : ℕ) (hp : 1 ≤ p) (s : ℝ) (hs : 0 < s) :
    (1 / (((2 : ℂ)^2 * ((cW p s)⁻¹)))).re = s / (p : ℝ)^2 := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  have hne : cW p s ≠ 0 := by
    apply Complex.ne_zero_of_re_pos
    rw [cW_re p s]
    positivity
  have h : (1:ℂ) / (((2 : ℂ)^2 * ((cW p s)⁻¹))) = (cW p s) / 4 := by
    field_simp
    ring
  calc (1 / (((2 : ℂ)^2 * ((cW p s)⁻¹)))).re = ((cW p s) / 4).re := congrArg Complex.re h
    _ = (cW p s).re / 4 := by
        rw [Complex.div_re]
        simp [Complex.normSq]
        ring
    _ = s / (p:ℝ)^2 := by rw [cW_re p s]; ring

/-- `e^{πi/4} = (1+i)/√2`. -/
theorem exp_pi_div_four :
    Complex.exp ((Real.pi : ℂ) * Complex.I / 4) = (1 + Complex.I) / (Real.sqrt 2 : ℂ) := by
  have hsqrt2 : (Real.sqrt 2 : ℂ) ≠ 0 := by
    have : (Real.sqrt 2 : ℝ) ≠ 0 := by positivity
    exact_mod_cast this
  have hsq2c : ((Real.sqrt 2 : ℂ))^2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]; norm_num
  rw [show (Real.pi : ℂ) * Complex.I / 4 = ((Real.pi/4 : ℝ) : ℂ) * Complex.I by push_cast; ring]
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_four, Real.sin_pi_div_four]
  rw [eq_div_iff hsqrt2]
  push_cast
  linear_combination ((1 + Complex.I) / 2) * hsq2c

/-- **Landsberg–Schaar at `q = 1`.** -/
theorem landsberg_schaar_q1 (p : ℕ) (hp : 1 ≤ p) :
    (1 / (Real.sqrt (p : ℝ) : ℂ)) * ∑ n ∈ Finset.range p, Complex.exp
      (2 * (Real.pi : ℂ) * Complex.I * ((n : ℂ)^2 / (p : ℂ))) =
    (Complex.exp ((Real.pi : ℂ) * Complex.I / 4) / (Real.sqrt 2 : ℂ)) *
      ∑ n ∈ Finset.range 2, Complex.exp (-(Real.pi : ℂ) * Complex.I * ((n : ℂ)^2 * (p : ℂ) / 2)) := by
  have hp0 : (0:ℝ) < (p:ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hpp : (0:ℝ) < (p:ℝ)^2 := pow_pos hp0 2
  have hsp : Filter.Tendsto (fun s : ℝ => s / (p:ℝ)^2) Filter.atTop Filter.atTop :=
    Filter.tendsto_id.atTop_div_const hpp
  have ht1 : Filter.Tendsto
      (fun s : ℝ => Complex.re (1 / (((p : ℂ)^2 * ((s : ℂ))⁻¹))))
      Filter.atTop Filter.atTop := by
    apply Filter.Tendsto.congr' _ hsp
    filter_upwards [Filter.eventually_gt_atTop (0:ℝ)] with s hs
    exact (inv_re1 p hp s hs).symm
  have ht2 : Filter.Tendsto
      (fun s : ℝ => Complex.re (1 / (((2 : ℂ)^2 * ((cW p s)⁻¹)))))
      Filter.atTop Filter.atTop := by
    apply Filter.Tendsto.congr' _ hsp
    filter_upwards [Filter.eventually_gt_atTop (0:ℝ)] with s hs
    exact (inv_re5 p hp s hs).symm
  have hA : Filter.Tendsto (fun s : ℝ => ((p : ℂ)^2 * ((s : ℂ))⁻¹) ^ ((1/2:ℂ)) *
      (∑' n : ℤ, Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((n : ℂ)^2 / (p : ℂ))) *
        Complex.exp (-(Real.pi : ℂ) * ((s : ℂ))⁻¹ * (n : ℂ)^2))) Filter.atTop
      (nhds (∑ r ∈ Finset.range p, Complex.exp
        (2 * (Real.pi : ℂ) * Complex.I * ((r : ℂ)^2 / (p : ℂ))))) := by
    simpa using normalized_periodic p (by omega)
      (fun n : ℤ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((n : ℂ)^2 / (p : ℂ))))
      (c1_periodic p (by omega)) (c1_norm p)
      (fun s : ℝ => ((s : ℂ))⁻¹) ht1
  have hB : Filter.Tendsto (fun s : ℝ => ((2 : ℂ)^2 * ((cW p s)⁻¹)) ^ ((1/2:ℂ)) *
      (∑' n : ℤ, Complex.exp (-(Real.pi : ℂ) * Complex.I * ((n : ℂ)^2 * (p : ℂ) / 2)) *
        Complex.exp (-(Real.pi : ℂ) * (cW p s)⁻¹ * (n : ℂ)^2))) Filter.atTop
      (nhds (∑ r ∈ Finset.range 2, Complex.exp
        (-(Real.pi : ℂ) * Complex.I * ((r : ℂ)^2 * (p : ℂ) / 2)))) := by
    simpa only [Int.cast_natCast, Nat.cast_ofNat] using normalized_periodic 2 (by norm_num)
      (fun n : ℤ => Complex.exp (-(Real.pi : ℂ) * Complex.I * ((n : ℂ)^2 * (p : ℂ) / 2)))
      (c2_periodic p) (c2_norm p)
      (fun s : ℝ => (cW p s)⁻¹) ht2
  have hAeq : (fun s : ℝ => ((p : ℂ)^2 * ((s : ℂ))⁻¹) ^ ((1/2:ℂ)) *
      (∑' n : ℤ, Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((n : ℂ)^2 / (p : ℂ))) *
        Complex.exp (-(Real.pi : ℂ) * ((s : ℂ))⁻¹ * (n : ℂ)^2))) =ᶠ[Filter.atTop]
      (fun s : ℝ => (((Real.sqrt (p : ℝ) : ℂ) * Complex.exp ((Real.pi : ℂ) * Complex.I / 4) /
          (Real.sqrt 2 : ℂ)) *
        (((2 : ℂ)^2 * ((cW p s)⁻¹)) ^ ((1/2:ℂ)) *
          (∑' n : ℤ, Complex.exp (-(Real.pi : ℂ) * Complex.I * ((n : ℂ)^2 * (p : ℂ) / 2)) *
            Complex.exp (-(Real.pi : ℂ) * (cW p s)⁻¹ * (n : ℂ)^2))))) := by
    filter_upwards [Filter.eventually_gt_atTop (0:ℝ)] with s hs
    have hcz : (cA p s) ^ ((2:ℂ)⁻¹) ≠ 0 :=
      (Complex.cpow_ne_zero_iff_of_exponent_ne_zero (by norm_num : ((2:ℂ)⁻¹) ≠ 0)).mpr
        (Complex.ne_zero_of_re_pos (by rw [cA_re p s hs]; exact inv_pos.mpr hs))
    have hsqrt2 : (Real.sqrt 2 : ℂ) ≠ 0 := by
      have : (Real.sqrt 2 : ℝ) ≠ 0 := by positivity
      exact_mod_cast this
    have h2 : (2:ℂ)^2 = 4 := by norm_num
    rw [twisted p hp s hs, sqrt_const p hp s hs, h2]
    have hu : (cA p s) ^ ((1/2:ℂ)) * (1 / (cA p s) ^ ((1/2:ℂ))) = 1 := by
      have h2eq : ((1/2:ℂ)) = (2:ℂ)⁻¹ := by norm_num
      rw [h2eq]
      simp [hcz]
    linear_combination
      ((Real.sqrt (p : ℝ) : ℂ) * Complex.exp ((Real.pi : ℂ) * Complex.I / 4) / (Real.sqrt 2 : ℂ)) *
        ((4:ℂ) * (cW p s)⁻¹) ^ ((1/2:ℂ)) *
        (∑' n : ℤ, Complex.exp (-(Real.pi : ℂ) * Complex.I * ((n : ℂ)^2 * (p : ℂ) / 2)) *
          Complex.exp (-(Real.pi : ℂ) * (cW p s)⁻¹ * (n : ℂ)^2)) * hu
  have hAk : Filter.Tendsto (fun s : ℝ => ((Real.sqrt (p : ℝ) : ℂ) *
      Complex.exp ((Real.pi : ℂ) * Complex.I / 4) / (Real.sqrt 2 : ℂ)) *
        ((((2 : ℂ)^2 * ((cW p s)⁻¹)) ^ ((1/2:ℂ)) *
          (∑' n : ℤ, Complex.exp (-(Real.pi : ℂ) * Complex.I * ((n : ℂ)^2 * (p : ℂ) / 2)) *
            Complex.exp (-(Real.pi : ℂ) * (cW p s)⁻¹ * (n : ℂ)^2))))) Filter.atTop
      (nhds (((Real.sqrt (p : ℝ) : ℂ) * Complex.exp ((Real.pi : ℂ) * Complex.I / 4) /
        (Real.sqrt 2 : ℂ)) *
          ∑ r ∈ Finset.range 2, Complex.exp
            (-(Real.pi : ℂ) * Complex.I * ((r : ℂ)^2 * (p : ℂ) / 2)))) :=
    Filter.Tendsto.const_mul _ hB
  have hseq : (∑ r ∈ Finset.range p, Complex.exp
        (2 * (Real.pi : ℂ) * Complex.I * ((r : ℂ)^2 / (p : ℂ))))
      = ((Real.sqrt (p : ℝ) : ℂ) * Complex.exp ((Real.pi : ℂ) * Complex.I / 4) /
          (Real.sqrt 2 : ℂ)) *
        (∑ r ∈ Finset.range 2, Complex.exp
          (-(Real.pi : ℂ) * Complex.I * ((r : ℂ)^2 * (p : ℂ) / 2))) :=
    tendsto_nhds_unique hA (Filter.Tendsto.congr' hAeq.symm hAk)
  have hsqrt : (Real.sqrt (p:ℝ) : ℂ) ≠ 0 := by
    have : (Real.sqrt (p:ℝ) : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hp0).ne'
    exact_mod_cast this
  calc (1 / (Real.sqrt (p : ℝ) : ℂ)) * ∑ n ∈ Finset.range p, Complex.exp
        (2 * (Real.pi : ℂ) * Complex.I * ((n : ℂ)^2 / (p : ℂ)))
      = (1 / (Real.sqrt (p:ℝ) : ℂ)) * (((Real.sqrt (p : ℝ) : ℂ) *
          Complex.exp ((Real.pi : ℂ) * Complex.I / 4) / (Real.sqrt 2 : ℂ)) *
        (∑ n ∈ Finset.range 2, Complex.exp
          (-(Real.pi : ℂ) * Complex.I * ((n : ℂ)^2 * (p : ℂ) / 2)))) := by rw [hseq]
    _ = (Complex.exp ((Real.pi : ℂ) * Complex.I / 4) / (Real.sqrt 2 : ℂ)) *
        ∑ n ∈ Finset.range 2, Complex.exp
          (-(Real.pi : ℂ) * Complex.I * ((n : ℂ)^2 * (p : ℂ) / 2)) := by
      have h1 : (Real.sqrt (p:ℝ) : ℂ)⁻¹ * (Real.sqrt (p:ℝ) : ℂ) = 1 :=
        inv_mul_cancel₀ hsqrt
      rw [one_div, ← mul_assoc]
      congr 1
      rw [mul_div_assoc, ← mul_assoc, h1, one_mul]

/-- The quadratic Gauss sum for `p % 4 = 1`. -/
theorem sum_range_cexp_sq_of_mod_four_eq_one {p : ℕ} (hp : p % 4 = 1) :
    ∑ n ∈ Finset.range p, Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((n : ℂ)^2 / (p : ℂ)))
      = (Real.sqrt (p : ℝ) : ℂ) := by
  have hp1 : 1 ≤ p := by omega
  have hp0 : (0:ℝ) < (p:ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hls := landsberg_schaar_q1 p hp1
  have hexp : Complex.exp (-(Real.pi : ℂ) * Complex.I * (((1:ℕ) : ℂ)^2 * (p : ℂ) / 2)) = -Complex.I := by
    obtain ⟨k, hk⟩ : ∃ k, p = 4 * k + 1 := ⟨p / 4, by omega⟩
    have h : -(Real.pi : ℂ) * Complex.I * (((1:ℕ) : ℂ)^2 * (p : ℂ) / 2)
        = ((-(k:ℤ) : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) + (-Real.pi / 2 * Complex.I) := by
      subst hk; push_cast; ring
    rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul,
      Complex.exp_neg_pi_div_two_mul_I]
  have hH : (∑ n ∈ Finset.range 2, Complex.exp
        (-(Real.pi : ℂ) * Complex.I * ((n : ℂ)^2 * (p : ℂ) / 2))) = 1 - Complex.I := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    have h0 : Complex.exp (-(Real.pi : ℂ) * Complex.I * (((0:ℕ) : ℂ)^2 * (p : ℂ) / 2)) = 1 := by simp
    have h1 : Complex.exp (-(Real.pi : ℂ) * Complex.I * (((1:ℕ) : ℂ)^2 * (p : ℂ) / 2)) = -Complex.I := hexp
    rw [h0, h1]
    ring
  rw [hH] at hls
  have he : Complex.exp ((Real.pi : ℂ) * Complex.I / 4) / (Real.sqrt 2 : ℂ) * (1 - Complex.I) = 1 := by
    have hsq2c : ((Real.sqrt 2 : ℂ))^2 = 2 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]; norm_num
    rw [exp_pi_div_four, div_div, ← sq, hsq2c]
    linear_combination (-1/2 : ℂ) * Complex.I_sq
  rw [he] at hls
  have hsqrt : (Real.sqrt (p:ℝ) : ℂ) ≠ 0 := by
    have : (Real.sqrt (p:ℝ) : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hp0).ne'
    exact_mod_cast this
  calc ∑ n ∈ Finset.range p, Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((n : ℂ)^2 / (p : ℂ)))
      = (Real.sqrt (p:ℝ) : ℂ) * ((1 / (Real.sqrt (p:ℝ) : ℂ)) *
          ∑ n ∈ Finset.range p, Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((n : ℂ)^2 / (p : ℂ)))) := by
        rw [one_div, ← mul_assoc, mul_inv_cancel₀ hsqrt, one_mul]
    _ = (Real.sqrt (p:ℝ) : ℂ) := by rw [hls, mul_one]

/-- The quadratic Gauss sum for `p % 4 = 3`. -/
theorem sum_range_cexp_sq_of_mod_four_eq_three {p : ℕ} (hp : p % 4 = 3) :
    ∑ n ∈ Finset.range p, Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((n : ℂ)^2 / (p : ℂ)))
      = Complex.I * (Real.sqrt (p : ℝ) : ℂ) := by
  have hp1 : 1 ≤ p := by omega
  have hp0 : (0:ℝ) < (p:ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hls := landsberg_schaar_q1 p hp1
  have hexp : Complex.exp (-(Real.pi : ℂ) * Complex.I * (((1:ℕ) : ℂ)^2 * (p : ℂ) / 2)) = Complex.I := by
    obtain ⟨k, hk⟩ : ∃ k, p = 4 * k + 3 := ⟨p / 4, by omega⟩
    have h : -(Real.pi : ℂ) * Complex.I * (((1:ℕ) : ℂ)^2 * (p : ℂ) / 2)
        = ((-(k:ℤ) - 1 : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) + (Real.pi / 2 * Complex.I) := by
      subst hk; push_cast; ring
    rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul, Complex.exp_pi_div_two_mul_I]
  have hH : (∑ n ∈ Finset.range 2, Complex.exp
        (-(Real.pi : ℂ) * Complex.I * ((n : ℂ)^2 * (p : ℂ) / 2))) = 1 + Complex.I := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    have h0 : Complex.exp (-(Real.pi : ℂ) * Complex.I * (((0:ℕ) : ℂ)^2 * (p : ℂ) / 2)) = 1 := by simp
    have h1 : Complex.exp (-(Real.pi : ℂ) * Complex.I * (((1:ℕ) : ℂ)^2 * (p : ℂ) / 2)) = Complex.I := hexp
    rw [h0, h1]
  rw [hH] at hls
  have he : Complex.exp ((Real.pi : ℂ) * Complex.I / 4) / (Real.sqrt 2 : ℂ) * (1 + Complex.I) = Complex.I := by
    have hsq2c : ((Real.sqrt 2 : ℂ))^2 = 2 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]; norm_num
    rw [exp_pi_div_four, div_div, ← sq, hsq2c]
    linear_combination (1/2 : ℂ) * Complex.I_sq
  rw [he] at hls
  have hsqrt : (Real.sqrt (p:ℝ) : ℂ) ≠ 0 := by
    have : (Real.sqrt (p:ℝ) : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hp0).ne'
    exact_mod_cast this
  calc ∑ n ∈ Finset.range p, Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((n : ℂ)^2 / (p : ℂ)))
      = (Real.sqrt (p:ℝ) : ℂ) * ((1 / (Real.sqrt (p:ℝ) : ℂ)) *
          ∑ n ∈ Finset.range p, Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((n : ℂ)^2 / (p : ℂ)))) := by
        rw [one_div, ← mul_assoc, mul_inv_cancel₀ hsqrt, one_mul]
    _ = (Real.sqrt (p:ℝ) : ℂ) * Complex.I := by rw [hls]
    _ = Complex.I * (Real.sqrt (p:ℝ) : ℂ) := by ring

/-- Sums over `ZMod p` are sums over `range p`. -/
theorem sum_zmod_eq_sum_range [NeZero p] (f : ZMod p → ℂ) :
    (∑ a : ZMod p, f a) = ∑ r ∈ Finset.range p, f (r : ZMod p) := by
  refine Finset.sum_bij (fun a _ => a.val) ?_ ?_ ?_ ?_
  · intro a _
    simp only [Finset.mem_univ, Finset.mem_range]
    exact ZMod.val_lt a
  · intro a _ b _ hab
    exact ZMod.val_injective p hab
  · intro r hr
    exact ⟨(r : ZMod p), Finset.mem_univ _,
      by rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp hr)]⟩
  · intro a _
    rw [ZMod.natCast_zmod_val]

/-- For an odd prime `p`, the quadratic Gauss sum of the quadratic character equals
the standard quadratic exponential sum. -/
theorem sum_range_cexp_sq_eq_gaussSum {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    ∑ n ∈ Finset.range p, Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((n : ℂ)^2 / (p : ℂ)))
      = gaussSum ((quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)) ZMod.stdAddChar := by
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hpodd : ringChar (ZMod p) ≠ 2 := by
    rw [ringChar.eq (ZMod p) p]
    exact hp2
  have hL : (∑ n ∈ Finset.range p, Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((n : ℂ)^2 / (p : ℂ))))
      = ∑ a : ZMod p, ZMod.stdAddChar (a ^ 2) := by
    rw [sum_zmod_eq_sum_range (fun a : ZMod p => ZMod.stdAddChar (a ^ 2))]
    apply Finset.sum_congr rfl
    intro n _
    rw [show ((n : ZMod p)) ^ 2 = (((n ^ 2 : ℕ) : ℤ) : ZMod p) by push_cast; ring]
    rw [ZMod.stdAddChar_coe]
    congr 1
    push_cast
    ring
  have h2 : (∑ a : ZMod p, ZMod.stdAddChar (a ^ 2))
      = ∑ b : ZMod p, (∑ a : ZMod p, if a ^ 2 = b then (1:ℂ) else 0) * ZMod.stdAddChar b := by
    have step1 : (∑ a : ZMod p, ZMod.stdAddChar (a ^ 2))
        = ∑ a : ZMod p, ∑ b : ZMod p, (if a ^ 2 = b then ZMod.stdAddChar b else 0) := by
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_ite_eq]
      simp
    rw [step1, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    split_ifs <;> simp
  have h3 : ∀ b : ZMod p, (∑ a : ZMod p, if a ^ 2 = b then (1:ℂ) else 0)
      = (((quadraticChar (ZMod p) b) + 1 : ℤ) : ℂ) := by
    intro b
    rw [Finset.sum_boole]
    have hcard : (Finset.univ.filter (fun a : ZMod p => a ^ 2 = b))
        = {x : ZMod p | x ^ 2 = b}.toFinset := by
      ext x
      simp
    rw [hcard]
    have hc := quadraticChar_card_sqrts hpodd b
    rw [← hc]
    push_cast
    ring
  have h4 : (∑ b : ZMod p, (((quadraticChar (ZMod p) b) + 1 : ℤ) : ℂ) * ZMod.stdAddChar b)
      = (∑ b : ZMod p, (((quadraticChar (ZMod p) b : ℤ) : ℂ) * ZMod.stdAddChar b))
        + ∑ b : ZMod p, ZMod.stdAddChar b := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro b _
    push_cast
    ring
  have h5 : (∑ b : ZMod p, ZMod.stdAddChar b) = 0 := by
    have hshift : (∑ b : ZMod p, ZMod.stdAddChar b)
        = (∑ b : ZMod p, ZMod.stdAddChar b) * ZMod.stdAddChar (1 : ZMod p) := by
      rw [Finset.sum_mul]
      refine Finset.sum_bij (fun b _ => b - 1) ?_ ?_ ?_ ?_
      · intro b _; simp
      · intro a _ b _ hab; exact sub_left_inj.mp hab
      · intro b _; exact ⟨b + 1, by simp, by simp⟩
      · intro b _
        rw [← AddChar.map_add_eq_mul]
        congr 1
        abel
    have hψ1 : ZMod.stdAddChar (1 : ZMod p) ≠ 1 := by
      intro h
      have h01 : (1 : ZMod p) = 0 := by
        apply ZMod.injective_stdAddChar
        rw [h, AddChar.map_zero_eq_one]
      have hpdvd : p ∣ 1 := (ZMod.natCast_eq_zero_iff 1 p).mp (by simpa using h01)
      exact (Fact.out : p.Prime).ne_one (Nat.dvd_one.mp hpdvd)
    have hzero : (∑ b : ZMod p, ZMod.stdAddChar b) * (ZMod.stdAddChar (1 : ZMod p) - 1) = 0 := by
      rw [mul_sub, mul_one, ← hshift]
      ring
    exact (mul_eq_zero.mp hzero).resolve_right (sub_ne_zero.mpr hψ1)
  have h6 : (∑ b : ZMod p, (((quadraticChar (ZMod p) b : ℤ) : ℂ) * ZMod.stdAddChar b))
      = gaussSum ((quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)) ZMod.stdAddChar := by
    rw [gaussSum]
    apply Finset.sum_congr rfl
    intro b _
    rw [MulChar.ringHomComp_apply]
    rfl
  rw [hL, h2]
  simp only [h3]
  rw [h4, h5, add_zero]
  exact h6

/-- The Legendre Gauss sum at an odd prime `p ≡ 1 mod 4` is `√p`. -/
theorem gaussSum_quadraticChar_stdAddChar_of_mod_four_eq_one {p : ℕ} [Fact p.Prime]
    (hp : p % 4 = 1) :
    gaussSum ((quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)) ZMod.stdAddChar
      = (Real.sqrt p : ℂ) := by
  have hp2 : p ≠ 2 := by omega
  rw [← sum_range_cexp_sq_eq_gaussSum (p := p) hp2]
  exact sum_range_cexp_sq_of_mod_four_eq_one hp

/-- The Legendre Gauss sum at an odd prime `p ≡ 3 mod 4` is `I * √p`. -/
theorem gaussSum_quadraticChar_stdAddChar_of_mod_four_eq_three {p : ℕ} [Fact p.Prime]
    (hp : p % 4 = 3) :
    gaussSum ((quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)) ZMod.stdAddChar
      = Complex.I * (Real.sqrt p : ℂ) := by
  have hp2 : p ≠ 2 := by omega
  rw [← sum_range_cexp_sq_eq_gaussSum (p := p) hp2]
  exact sum_range_cexp_sq_of_mod_four_eq_three hp

end RNotes.P2M.PartI.GaussQuad


