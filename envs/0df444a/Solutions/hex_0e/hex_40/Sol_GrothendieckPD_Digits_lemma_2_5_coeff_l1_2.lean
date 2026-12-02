-- Prove2me | solution 2 for GrothendieckPD.Digits.lemma_2_5_coeff_l1
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-02T09:46:28.582069+00:00
-- url     : https://prove2.me/submissions/b16a8e49-f57f-481d-b430-3c1a30a3a7c1

import Mathlib
import Definitions.hex_84.hex_2f.Def_GrothendieckPD_Digits_FiniteGames

open MeasureTheory ProbabilityTheory GrothendieckPD.Digits
open scoped BigOperators

namespace Lemma25CoeffL1

noncomputable abbrev gamma1 : Measure ℝ := gaussianReal 0 1

lemma integral_gamma1 (f : ℝ → ℝ) :
    ∫ x, f x ∂gamma1 = ∫ x, gaussianPDFReal 0 1 x * f x := by
  simpa [gamma1, smul_eq_mul] using
    integral_gaussianReal_eq_integral_smul (μ := 0) (v := 1) (hv := by norm_num) (f := f)

lemma gaussianPDFReal_std (x : ℝ) :
    gaussianPDFReal 0 1 x = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2)) := by
  unfold gaussianPDFReal
  simp [neg_div]

lemma derivative_hermite (n : ℕ) :
    Polynomial.derivative (Polynomial.hermite (n + 1)) =
      ((n + 1 : ℕ) : Polynomial ℤ) * Polynomial.hermite n := by
  induction n with
  | zero =>
    simp [Polynomial.hermite_zero]
  | succ n ih =>
    rw [Polynomial.hermite_succ (n + 1), ih]
    simp only [map_sub, Polynomial.derivative_mul, Polynomial.derivative_X, one_mul,
      Polynomial.derivative_natCast, zero_mul, zero_add, ih]
    rw [Polynomial.hermite_succ n]
    push_cast
    ring

lemma hasDerivAt_hermite_exp (n : ℕ) (x : ℝ) :
    HasDerivAt
      (fun y => -Polynomial.aeval y (Polynomial.hermite n) * Real.exp (-(y ^ 2 / 2)))
      (Polynomial.aeval x (Polynomial.hermite (n + 1)) * Real.exp (-(x ^ 2 / 2))) x := by
  have h1 : HasDerivAt (fun y => Polynomial.aeval y (Polynomial.hermite n))
      (Polynomial.aeval x (Polynomial.derivative (Polynomial.hermite n))) x := by
    have := Polynomial.hasDerivAt_aeval (Polynomial.hermite n) x
    simpa [Polynomial.aeval_def, Polynomial.eval₂_map] using this
  have h2 : HasDerivAt (fun y => Real.exp (-(y ^ 2 / 2)))
      (-x * Real.exp (-(x ^ 2 / 2))) x := by
    have hpoly : HasDerivAt (fun y : ℝ => -(y ^ 2 / 2)) (-x) x := by
      have h := ((hasDerivAt_pow 2 x).div_const 2).fun_neg
      have hval : -(((2 : ℕ) : ℝ) * x ^ (2 - 1) / 2) = -x := by push_cast; ring
      rwa [hval] at h
    simpa [mul_comm] using hpoly.exp
  have hval : -(Polynomial.aeval x (Polynomial.derivative (Polynomial.hermite n))) * Real.exp (-(x ^ 2 / 2)) +
      -(Polynomial.aeval x (Polynomial.hermite n)) * (-x * Real.exp (-(x ^ 2 / 2))) =
      Polynomial.aeval x (Polynomial.hermite (n + 1)) * Real.exp (-(x ^ 2 / 2)) := by
    rw [Polynomial.hermite_succ]
    simp only [map_sub, map_mul, Polynomial.aeval_X]
    ring
  rw [← hval]
  exact h1.fun_neg.fun_mul h2

lemma integrable_pow_mul_exp_neg_sq (a : ℝ) (ha : 0 < a) (k : ℕ) :
    Integrable (fun x : ℝ => |x| ^ k * Real.exp (-a * x ^ 2)) := by
  have hIoi : IntegrableOn (fun x : ℝ => |x| ^ k * Real.exp (-a * x ^ 2)) (Set.Ioi 0) := by
    have h := integrable_rpow_mul_exp_neg_mul_sq ha (s := (k : ℝ))
      (by linarith [Nat.cast_nonneg (α := ℝ) k])
    refine h.integrableOn.congr_fun (fun x hx => ?_) measurableSet_Ioi
    simp only [abs_of_pos (Set.mem_Ioi.mp hx), Real.rpow_natCast]
  have hIic : IntegrableOn (fun x : ℝ => |x| ^ k * Real.exp (-a * x ^ 2)) (Set.Iic 0) := by
    have hneg : IntegrableOn (fun x : ℝ => |-x| ^ k * Real.exp (-a * (-x) ^ 2)) (Set.Ici 0) := by
      have h1 : IntegrableOn (fun x : ℝ => |x| ^ k * Real.exp (-a * x ^ 2)) (Set.Ici 0) :=
        (integrableOn_Ici_iff_integrableOn_Ioi).mpr hIoi
      refine h1.congr_fun (fun x _ => ?_) measurableSet_Ici
      simp [abs_neg]
    have hcomp := hneg.comp_neg
    have hpre : (fun x : ℝ => -x) ⁻¹' Set.Ici (0 : ℝ) = Set.Iic (0 : ℝ) := by ext x; simp
    simpa [hpre] using hcomp
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
  exact hIic.union hIoi

lemma integrable_poly_mul_exp (p : Polynomial ℝ) (a : ℝ) (ha : 0 < a) :
    Integrable (fun x : ℝ => p.eval x * Real.exp (-a * x ^ 2)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    refine (hp.add hq).congr (ae_of_all _ fun x => ?_)
    simp [Polynomial.eval_add, add_mul]
  | monomial n c =>
    have h1 : Integrable (fun x : ℝ => |x| ^ n * Real.exp (-a * x ^ 2)) :=
      integrable_pow_mul_exp_neg_sq a ha n
    refine (h1.const_mul |c|).mono' ?_ (ae_of_all _ fun x => ?_)
    · exact ((Polynomial.continuous _).mul (by fun_prop)).aestronglyMeasurable
    · simp only [Polynomial.eval_monomial, Real.norm_eq_abs, abs_mul, abs_pow,
        abs_of_pos (Real.exp_pos _)]
      ring_nf
      exact le_rfl

lemma integrable_hermite_exp (n : ℕ) :
    Integrable (fun x : ℝ => Polynomial.aeval x (Polynomial.hermite n) * Real.exp (-(x ^ 2 / 2))) := by
  have h := integrable_poly_mul_exp ((Polynomial.hermite n).map (Int.castRingHom ℝ)) (1 / 2) (by norm_num)
  refine h.congr (ae_of_all _ fun x => ?_)
  simp [Polynomial.aeval_def, Polynomial.eval_map, div_eq_mul_inv, mul_comm]

lemma integrable_psi_mul_pdf (n : ℕ) :
    Integrable (fun x : ℝ => psi n x * gaussianPDFReal 0 1 x) := by
  have h := (integrable_hermite_exp n).const_mul ((Real.sqrt (n.factorial : ℝ))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹)
  refine h.congr (ae_of_all _ fun x => ?_)
  simp only [psi, gaussianPDFReal_std]
  ring

lemma integrable_psi_mul_psi_pdf (m n : ℕ) :
    Integrable (fun x : ℝ => psi m x * psi n x * gaussianPDFReal 0 1 x) := by
  have h := (integrable_poly_mul_exp
    ((Polynomial.hermite m).map (Int.castRingHom ℝ) * (Polynomial.hermite n).map (Int.castRingHom ℝ))
    (1 / 2) (by norm_num)).const_mul
    ((Real.sqrt (m.factorial : ℝ))⁻¹ * (Real.sqrt (n.factorial : ℝ))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹)
  refine h.congr (ae_of_all _ fun x => ?_)
  simp only [psi, gaussianPDFReal_std, Polynomial.eval_mul, Polynomial.aeval_def, Polynomial.eval_map]
  have hmap : Int.castRingHom ℝ = algebraMap ℤ ℝ := rfl
  rw [hmap]
  ring_nf

lemma integral_hermite_eq_zero (n : ℕ) (hn : 1 ≤ n) :
    ∫ x, Polynomial.aeval x (Polynomial.hermite n) ∂gamma1 = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [integral_gamma1]
  have hint : Integrable (fun x : ℝ => -Polynomial.aeval x (Polynomial.hermite k) * Real.exp (-(x ^ 2 / 2))) :=
    (integrable_hermite_exp k).neg.congr (ae_of_all _ fun x => by simp [Pi.neg_apply])
  have h0 : ∫ x, Polynomial.aeval x (Polynomial.hermite (k + 1)) * Real.exp (-(x ^ 2 / 2)) = 0 :=
    integral_eq_zero_of_hasDerivAt_of_integrable
      (hasDerivAt_hermite_exp k) (integrable_hermite_exp (k + 1)) hint
  calc
    ∫ x, gaussianPDFReal 0 1 x * Polynomial.aeval x (Polynomial.hermite (k + 1))
        = (Real.sqrt (2 * Real.pi))⁻¹ *
            ∫ x, Polynomial.aeval x (Polynomial.hermite (k + 1)) * Real.exp (-(x ^ 2 / 2)) := by
          rw [← integral_const_mul]
          congr 1; ext x; rw [gaussianPDFReal_std]; ring
    _ = 0 := by rw [h0, mul_zero]

lemma integral_poly_mul_hermite_succ (p : Polynomial ℝ) (k : ℕ) :
    ∫ x, p.eval x * Polynomial.aeval x (Polynomial.hermite (k + 1)) ∂gamma1 =
      ∫ x, (Polynomial.derivative p).eval x * Polynomial.aeval x (Polynomial.hermite k) ∂gamma1 := by
  rw [integral_gamma1, integral_gamma1]
  suffices h : ∫ x, (p.eval x * Polynomial.aeval x (Polynomial.hermite (k + 1)) -
      (Polynomial.derivative p).eval x * Polynomial.aeval x (Polynomial.hermite k)) *
      Real.exp (-(x ^ 2 / 2)) = 0 by
    have h1 : Integrable (fun x => p.eval x * Polynomial.aeval x (Polynomial.hermite (k + 1)) *
        Real.exp (-(x ^ 2 / 2))) := by
      have := integrable_poly_mul_exp (p * (Polynomial.hermite (k + 1)).map (Int.castRingHom ℝ)) (1 / 2) (by norm_num)
      refine this.congr (ae_of_all _ fun x => ?_)
      simp [Polynomial.eval_mul, Polynomial.aeval_def, Polynomial.eval_map, div_eq_mul_inv, mul_comm]
    have h2 : Integrable (fun x => (Polynomial.derivative p).eval x *
        Polynomial.aeval x (Polynomial.hermite k) * Real.exp (-(x ^ 2 / 2))) := by
      have := integrable_poly_mul_exp (Polynomial.derivative p * (Polynomial.hermite k).map (Int.castRingHom ℝ)) (1 / 2) (by norm_num)
      refine this.congr (ae_of_all _ fun x => ?_)
      simp [Polynomial.eval_mul, Polynomial.aeval_def, Polynomial.eval_map, div_eq_mul_inv, mul_comm]
    have hsub : ∫ x, p.eval x * Polynomial.aeval x (Polynomial.hermite (k + 1)) *
        Real.exp (-(x ^ 2 / 2)) =
        ∫ x, (Polynomial.derivative p).eval x * Polynomial.aeval x (Polynomial.hermite k) *
        Real.exp (-(x ^ 2 / 2)) := by
      have h' := integral_sub h1 h2
      have h'' : ∫ x, (p.eval x * Polynomial.aeval x (Polynomial.hermite (k + 1)) * Real.exp (-(x ^ 2 / 2)) -
          (Polynomial.derivative p).eval x * Polynomial.aeval x (Polynomial.hermite k) * Real.exp (-(x ^ 2 / 2))) = 0 := by
        simpa [sub_mul] using h
      linarith
    calc
      ∫ x, gaussianPDFReal 0 1 x * (p.eval x * Polynomial.aeval x (Polynomial.hermite (k + 1)))
          = (Real.sqrt (2 * Real.pi))⁻¹ *
              ∫ x, p.eval x * Polynomial.aeval x (Polynomial.hermite (k + 1)) * Real.exp (-(x ^ 2 / 2)) := by
            rw [← integral_const_mul]; congr 1; ext x; rw [gaussianPDFReal_std]; ring
      _ = (Real.sqrt (2 * Real.pi))⁻¹ *
            ∫ x, (Polynomial.derivative p).eval x * Polynomial.aeval x (Polynomial.hermite k) * Real.exp (-(x ^ 2 / 2)) := by
            rw [hsub]
      _ = ∫ x, gaussianPDFReal 0 1 x * ((Polynomial.derivative p).eval x * Polynomial.aeval x (Polynomial.hermite k)) := by
            rw [← integral_const_mul]; congr 1; ext x; rw [gaussianPDFReal_std]; ring
  refine integral_eq_zero_of_hasDerivAt_of_integrable
    (f := fun x => p.eval x * (-Polynomial.aeval x (Polynomial.hermite k) * Real.exp (-(x ^ 2 / 2)))) ?_ ?_ ?_
  · intro x
    have hA : HasDerivAt (fun y => p.eval y) ((Polynomial.derivative p).eval x) x := p.hasDerivAt x
    have hB := hasDerivAt_hermite_exp k x
    have hval : (Polynomial.derivative p).eval x *
        (-Polynomial.aeval x (Polynomial.hermite k) * Real.exp (-(x ^ 2 / 2))) +
        p.eval x * (Polynomial.aeval x (Polynomial.hermite (k + 1)) * Real.exp (-(x ^ 2 / 2))) =
        (p.eval x * Polynomial.aeval x (Polynomial.hermite (k + 1)) -
          (Polynomial.derivative p).eval x * Polynomial.aeval x (Polynomial.hermite k)) *
          Real.exp (-(x ^ 2 / 2)) := by ring
    rw [← hval]
    exact hA.fun_mul hB
  · have := integrable_poly_mul_exp
      (p * (Polynomial.hermite (k + 1)).map (Int.castRingHom ℝ) -
        Polynomial.derivative p * (Polynomial.hermite k).map (Int.castRingHom ℝ)) (1 / 2) (by norm_num)
    refine this.congr (ae_of_all _ fun x => ?_)
    simp [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.aeval_def, Polynomial.eval_map,
      div_eq_mul_inv, mul_comm]
  · have := (integrable_poly_mul_exp
      (p * (Polynomial.hermite k).map (Int.castRingHom ℝ)) (1 / 2) (by norm_num)).neg
    refine this.congr (ae_of_all _ fun x => ?_)
    have hmap : Int.castRingHom ℝ = algebraMap ℤ ℝ := rfl
    simp only [Pi.neg_apply, Polynomial.eval_mul, Polynomial.aeval_def, Polynomial.eval_map,
      hmap, neg_mul, mul_neg]
    ring_nf

lemma integral_hermite_mul_hermite (m n : ℕ) :
    ∫ x, Polynomial.aeval x (Polynomial.hermite m) *
      Polynomial.aeval x (Polynomial.hermite n) ∂gamma1 =
      if m = n then (m.factorial : ℝ) else 0 := by
  induction n generalizing m with
  | zero =>
    simp only [Polynomial.hermite_zero, map_one, mul_one]
    cases m with
    | zero => simp [Polynomial.hermite_zero, gamma1]
    | succ m =>
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      exact integral_hermite_eq_zero (m + 1) (by omega)
  | succ n ih =>
    have hstep := integral_poly_mul_hermite_succ ((Polynomial.hermite m).map (Int.castRingHom ℝ)) n
    have hcast : ∀ (r : ℕ) (x : ℝ), ((Polynomial.hermite r).map (Int.castRingHom ℝ)).eval x =
        Polynomial.aeval x (Polynomial.hermite r) := fun r x => by
      simp [Polynomial.aeval_def, Polynomial.eval_map]
    simp_rw [hcast m] at hstep
    rw [hstep]
    cases m with
    | zero =>
      simp [Polynomial.hermite_zero]
    | succ m =>
      have hder : Polynomial.derivative ((Polynomial.hermite (m + 1)).map (Int.castRingHom ℝ)) =
          Polynomial.C ((m + 1 : ℕ) : ℝ) * (Polynomial.hermite m).map (Int.castRingHom ℝ) := by
        rw [Polynomial.derivative_map, derivative_hermite, Polynomial.map_mul, Polynomial.map_natCast,
          Polynomial.C_eq_natCast]
      rw [hder]
      simp_rw [Polynomial.eval_mul, Polynomial.eval_C, hcast m, mul_assoc]
      rw [integral_const_mul, ih m]
      by_cases hmn : m = n
      · subst hmn
        simp [Nat.factorial_succ]
      · simp [hmn]

lemma integral_psi_mul_psi_pdf (m n : ℕ) :
    ∫ x, psi m x * psi n x * gaussianPDFReal 0 1 x = if m = n then 1 else 0 := by
  have h1 : ∫ x, psi m x * psi n x * gaussianPDFReal 0 1 x =
      ∫ x, psi m x * psi n x ∂gamma1 := by
    rw [integral_gamma1]
    congr 1; ext x; ring
  rw [h1]
  unfold psi
  have h : (fun x => Polynomial.aeval x (Polynomial.hermite m) / Real.sqrt (m.factorial : ℝ) *
      (Polynomial.aeval x (Polynomial.hermite n) / Real.sqrt (n.factorial : ℝ))) =
      fun x => (Real.sqrt (m.factorial : ℝ) * Real.sqrt (n.factorial : ℝ))⁻¹ *
        (Polynomial.aeval x (Polynomial.hermite m) * Polynomial.aeval x (Polynomial.hermite n)) := by
    ext x; ring
  rw [h, integral_const_mul, integral_hermite_mul_hermite]
  split_ifs with hmn
  · subst hmn
    rw [Real.mul_self_sqrt (by positivity), inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]
  · simp

noncomputable def psiVec {n : ℕ} (α : Fin n → ℕ) (x : Fin n → ℝ) : ℝ :=
  ∏ i, psi (α i) (x i)

noncomputable def hhat {n : ℕ} (f : (Fin n → ℝ) → ℝ) (α : Fin n → ℕ) : ℝ :=
  GrothendieckLB.gaussExp fun x => f x * psiVec α x

lemma measurable_psiVec {n : ℕ} (α : Fin n → ℕ) : Measurable (psiVec α) := by
  unfold psiVec psi
  refine Finset.measurable_prod _ fun i _ => ?_
  exact ((Polynomial.continuous_aeval _).measurable.div_const _).comp (measurable_pi_apply i)

lemma measurable_pdfProd (n : ℕ) :
    Measurable (fun x : Fin n → ℝ => ∏ i, gaussianPDFReal 0 1 (x i)) :=
  Finset.measurable_prod _ fun i _ => (measurable_gaussianPDFReal 0 1).comp (measurable_pi_apply i)

lemma pdfProd_nonneg {n : ℕ} (x : Fin n → ℝ) :
    0 ≤ ∏ i, gaussianPDFReal 0 1 (x i) :=
  Finset.prod_nonneg fun i _ => gaussianPDFReal_nonneg 0 1 (x i)

lemma integrable_pdfProd (n : ℕ) :
    Integrable (fun x : Fin n → ℝ => ∏ i, gaussianPDFReal 0 1 (x i)) :=
  Integrable.fin_nat_prod (f := fun _ t => gaussianPDFReal 0 1 t)
    (fun _ => integrable_gaussianPDFReal 0 1)

lemma gaussExp_one (n : ℕ) :
    GrothendieckLB.gaussExp (fun _ : Fin n → ℝ => (1 : ℝ)) = 1 := by
  unfold GrothendieckLB.gaussExp
  simp_rw [one_mul]
  rw [show (volume : Measure (Fin n → ℝ)) = Measure.pi (fun _ : Fin n => (volume : Measure ℝ)) from rfl]
  rw [MeasureTheory.integral_fin_nat_prod_eq_prod]
  simp [integral_gaussianPDFReal_eq_one (μ := 0) (v := 1) (by norm_num)]

lemma integrable_psiVec_mul_psiVec_pdf {n : ℕ} (α β : Fin n → ℕ) :
    Integrable (fun x : Fin n → ℝ => psiVec α x * psiVec β x * ∏ i, gaussianPDFReal 0 1 (x i)) := by
  have h : (fun x : Fin n → ℝ => psiVec α x * psiVec β x * ∏ i, gaussianPDFReal 0 1 (x i)) =
      fun x => ∏ i, (psi (α i) (x i) * psi (β i) (x i) * gaussianPDFReal 0 1 (x i)) := by
    ext x
    unfold psiVec
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  rw [h]
  exact Integrable.fin_nat_prod (fun i => integrable_psi_mul_psi_pdf (α i) (β i))

lemma integrable_sign_mul_psiVec_pdf {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf : GrothendieckLB.IsSignFn f) (α : Fin n → ℕ) :
    Integrable (fun x : Fin n → ℝ => f x * psiVec α x * ∏ i, gaussianPDFReal 0 1 (x i)) := by
  have hdom : Integrable (fun x : Fin n → ℝ => ∏ i, (|psi (α i) (x i)| * gaussianPDFReal 0 1 (x i))) := by
    refine Integrable.fin_nat_prod (f := fun i t => |psi (α i) t| * gaussianPDFReal 0 1 t)
      (μ := fun _ : Fin n => (volume : Measure ℝ)) fun i => ?_
    have h1 := (integrable_psi_mul_pdf (α i)).norm
    refine h1.congr (ae_of_all _ fun t => ?_)
    simp [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 t)]
  refine hdom.mono' ?_ (ae_of_all _ fun x => ?_)
  · exact ((hf.1.mul (measurable_psiVec α)).mul (measurable_pdfProd n)).aestronglyMeasurable
  · have hfx : |f x| = 1 := by rcases hf.2 x with h | h <;> simp [h]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, hfx, one_mul,
      abs_of_nonneg (pdfProd_nonneg x)]
    unfold psiVec
    rw [Finset.abs_prod, ← Finset.prod_mul_distrib]

lemma gaussExp_psiVec_mul_psiVec {n : ℕ} (α β : Fin n → ℕ) :
    GrothendieckLB.gaussExp (fun x => psiVec α x * psiVec β x) = if α = β then 1 else 0 := by
  unfold GrothendieckLB.gaussExp
  have h : (fun x : Fin n → ℝ => psiVec α x * psiVec β x * ∏ i, gaussianPDFReal 0 1 (x i)) =
      fun x => ∏ i, (psi (α i) (x i) * psi (β i) (x i) * gaussianPDFReal 0 1 (x i)) := by
    ext x; unfold psiVec; rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  rw [h, show (volume : Measure (Fin n → ℝ)) = Measure.pi (fun _ : Fin n => (volume : Measure ℝ)) from rfl,
    MeasureTheory.integral_fin_nat_prod_eq_prod
      (f := fun i t => psi (α i) t * psi (β i) t * gaussianPDFReal 0 1 t)]
  simp_rw [integral_psi_mul_psi_pdf]
  by_cases hab : α = β
  · subst hab; simp
  · rw [if_neg hab]
    have hex : ∃ i, α i ≠ β i := by
      by_contra hall
      push Not at hall
      exact hab (funext hall)
    obtain ⟨i, hi⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

lemma bessel_finset {n : ℕ} {f : (Fin n → ℝ) → ℝ} (hf : GrothendieckLB.IsSignFn f)
    (S : Finset (Fin n → ℕ)) :
    ∑ α ∈ S, (hhat f α) ^ 2 ≤ 1 := by
  let g : (Fin n → ℝ) → ℝ := fun x => ∑ α ∈ S, hhat f α * psiVec α x
  have hsq_nonneg : 0 ≤ ∫ x, (f x - g x) ^ 2 * ∏ i, gaussianPDFReal 0 1 (x i) :=
    integral_nonneg fun x => mul_nonneg (sq_nonneg _) (pdfProd_nonneg x)
  have h1_int : Integrable (fun x : Fin n → ℝ => f x ^ 2 * ∏ i, gaussianPDFReal 0 1 (x i)) := by
    refine (integrable_pdfProd n).congr (ae_of_all _ fun x => ?_)
    have hfx : f x ^ 2 = 1 := by rcases hf.2 x with h | h <;> simp [h]
    simp [hfx]
  have h2_int : Integrable (fun x : Fin n → ℝ => (2 * f x * g x) * ∏ i, gaussianPDFReal 0 1 (x i)) := by
    have hsum : (fun x : Fin n → ℝ => (2 * f x * g x) * ∏ i, gaussianPDFReal 0 1 (x i)) =
        fun x => ∑ α ∈ S, (2 * hhat f α) * (f x * psiVec α x * ∏ i, gaussianPDFReal 0 1 (x i)) := by
      ext x
      simp only [g, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun α _ => by ring
    rw [hsum]
    exact integrable_finsetSum S fun α _ => (integrable_sign_mul_psiVec_pdf hf α).const_mul _
  have h3_int : Integrable (fun x : Fin n → ℝ => g x ^ 2 * ∏ i, gaussianPDFReal 0 1 (x i)) := by
    have hsum : (fun x : Fin n → ℝ => g x ^ 2 * ∏ i, gaussianPDFReal 0 1 (x i)) =
        fun x => ∑ α ∈ S, ∑ β ∈ S,
          (hhat f α * hhat f β) * (psiVec α x * psiVec β x * ∏ i, gaussianPDFReal 0 1 (x i)) := by
      ext x
      simp only [g, sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring
    rw [hsum]
    exact integrable_finsetSum S fun α _ =>
      integrable_finsetSum S fun β _ => (integrable_psiVec_mul_psiVec_pdf α β).const_mul _
  have hexp : (fun x : Fin n → ℝ => (f x - g x) ^ 2 * ∏ i, gaussianPDFReal 0 1 (x i)) =
      fun x => (f x ^ 2 * ∏ i, gaussianPDFReal 0 1 (x i) -
        (2 * f x * g x) * ∏ i, gaussianPDFReal 0 1 (x i)) +
        g x ^ 2 * ∏ i, gaussianPDFReal 0 1 (x i) := by
    ext x; ring
  have h12_int : Integrable (fun x : Fin n → ℝ =>
      f x ^ 2 * ∏ i, gaussianPDFReal 0 1 (x i) - (2 * f x * g x) * ∏ i, gaussianPDFReal 0 1 (x i)) :=
    h1_int.sub h2_int
  rw [hexp, integral_add h12_int h3_int, integral_sub h1_int h2_int] at hsq_nonneg
  have hint1 : ∫ x, f x ^ 2 * ∏ i, gaussianPDFReal 0 1 (x i) = 1 := by
    have : (fun x : Fin n → ℝ => f x ^ 2 * ∏ i, gaussianPDFReal 0 1 (x i)) =
        fun x => 1 * ∏ i, gaussianPDFReal 0 1 (x i) := by
      ext x
      have hfx : f x ^ 2 = 1 := by rcases hf.2 x with h | h <;> simp [h]
      simp [hfx]
    rw [this]
    exact gaussExp_one n
  have hint2 : ∫ x, (2 * f x * g x) * ∏ i, gaussianPDFReal 0 1 (x i) =
      2 * ∑ α ∈ S, (hhat f α) ^ 2 := by
    have hsum : (fun x : Fin n → ℝ => (2 * f x * g x) * ∏ i, gaussianPDFReal 0 1 (x i)) =
        fun x => ∑ α ∈ S, (2 * hhat f α) * (f x * psiVec α x * ∏ i, gaussianPDFReal 0 1 (x i)) := by
      ext x
      simp only [g, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun α _ => by ring
    rw [hsum, integral_finsetSum S (fun α _ => (integrable_sign_mul_psiVec_pdf hf α).const_mul _)]
    simp_rw [integral_const_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => by
      change 2 * hhat f α * hhat f α = 2 * hhat f α ^ 2
      ring
  have hint3 : ∫ x, g x ^ 2 * ∏ i, gaussianPDFReal 0 1 (x i) = ∑ α ∈ S, (hhat f α) ^ 2 := by
    have hsum : (fun x : Fin n → ℝ => g x ^ 2 * ∏ i, gaussianPDFReal 0 1 (x i)) =
        fun x => ∑ α ∈ S, ∑ β ∈ S,
          (hhat f α * hhat f β) * (psiVec α x * psiVec β x * ∏ i, gaussianPDFReal 0 1 (x i)) := by
      ext x
      simp only [g, sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring
    rw [hsum, integral_finsetSum S (fun α _ =>
      integrable_finsetSum S fun β _ => (integrable_psiVec_mul_psiVec_pdf α β).const_mul _)]
    refine Finset.sum_congr rfl fun α hα => ?_
    rw [integral_finsetSum S (fun β _ => (integrable_psiVec_mul_psiVec_pdf α β).const_mul _)]
    have hinner : ∀ β ∈ S, ∫ x, (hhat f α * hhat f β) *
        (psiVec α x * psiVec β x * ∏ i, gaussianPDFReal 0 1 (x i)) =
        if α = β then (hhat f α) ^ 2 else 0 := by
      intro β _
      rw [integral_const_mul]
      change hhat f α * hhat f β * GrothendieckLB.gaussExp (fun x => psiVec α x * psiVec β x) = _
      rw [gaussExp_psiVec_mul_psiVec]
      split_ifs with hab
      · subst hab; ring
      · simp
    rw [Finset.sum_congr rfl hinner]
    simp [hα]
  linarith

lemma coeff_eq_sum_hhat {n : ℕ} (m : ℕ) (f g : (Fin n → ℝ) → ℝ) :
    coeff m f g = ∑ α ∈ Finset.Nat.antidiagonalTuple n m, hhat f α * hhat g α := by
  unfold coeff GrothendieckLB.pmInner hhat psiVec psi GrothendieckLB.gaussExp
  refine Finset.sum_congr rfl fun α _ => ?_
  have hprod_sqrt : ∀ (h : (Fin n → ℝ) → ℝ),
      (∫ x, h x * (∏ i, Polynomial.aeval (x i) (Polynomial.hermite (α i)) / Real.sqrt ((α i).factorial : ℝ)) *
        ∏ i, gaussianPDFReal 0 1 (x i)) =
      (∏ i, Real.sqrt ((α i).factorial : ℝ))⁻¹ *
        (∫ x, h x * (∏ i, Polynomial.aeval (x i) (Polynomial.hermite (α i))) *
          ∏ i, gaussianPDFReal 0 1 (x i)) := by
    intro h
    rw [← integral_const_mul]
    congr 1; ext x
    rw [Finset.prod_div_distrib]
    ring
  rw [hprod_sqrt f, hprod_sqrt g]
  have hsq : (∏ i : Fin n, Real.sqrt ((α i).factorial : ℝ)) ^ 2 = ∏ i : Fin n, ((α i).factorial : ℝ) := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ => Real.sq_sqrt (by positivity)
  calc
    ((∫ x, f x * (∏ i, Polynomial.aeval (x i) (Polynomial.hermite (α i))) *
        ∏ i, gaussianPDFReal 0 1 (x i)) *
      (∫ x, g x * (∏ i, Polynomial.aeval (x i) (Polynomial.hermite (α i))) *
        ∏ i, gaussianPDFReal 0 1 (x i))) / ∏ i, ((α i).factorial : ℝ)
        = ((∏ i, Real.sqrt ((α i).factorial : ℝ))⁻¹ *
            ∫ x, f x * (∏ i, Polynomial.aeval (x i) (Polynomial.hermite (α i))) *
              ∏ i, gaussianPDFReal 0 1 (x i)) *
          ((∏ i, Real.sqrt ((α i).factorial : ℝ))⁻¹ *
            ∫ x, g x * (∏ i, Polynomial.aeval (x i) (Polynomial.hermite (α i))) *
              ∏ i, gaussianPDFReal 0 1 (x i)) := by
          rw [← hsq]
          ring

lemma sum_coeff_self_le_one {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf : GrothendieckLB.IsSignFn f) (s : Finset ℕ) :
    ∑ m ∈ s, coeff m f f ≤ 1 := by
  have hdisj : Set.PairwiseDisjoint (s : Set ℕ) (fun m => Finset.Nat.antidiagonalTuple n m) := by
    intro m₁ _ m₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro α h1 h2
    have hm1 : ∑ i, α i = m₁ := (Finset.Nat.mem_antidiagonalTuple.mp h1)
    have hm2 : ∑ i, α i = m₂ := (Finset.Nat.mem_antidiagonalTuple.mp h2)
    exact hne (hm1.symm.trans hm2)
  have heq : ∑ m ∈ s, coeff m f f =
      ∑ α ∈ s.biUnion (fun m => Finset.Nat.antidiagonalTuple n m), (hhat f α) ^ 2 := by
    rw [Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [coeff_eq_sum_hhat]
    refine Finset.sum_congr rfl fun α _ => by ring
  rw [heq]
  exact bessel_finset hf _

lemma abs_coeff_le_avg {n : ℕ} (m : ℕ) (f g : (Fin n → ℝ) → ℝ) :
    |coeff m f g| ≤ (coeff m f f + coeff m g g) / 2 := by
  rw [coeff_eq_sum_hhat m f g, coeff_eq_sum_hhat m f f, coeff_eq_sum_hhat m g g]
  calc
    |∑ α ∈ Finset.Nat.antidiagonalTuple n m, hhat f α * hhat g α|
        ≤ ∑ α ∈ Finset.Nat.antidiagonalTuple n m, |hhat f α * hhat g α| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ α ∈ Finset.Nat.antidiagonalTuple n m, (hhat f α * hhat f α + hhat g α * hhat g α) / 2 := by
          refine Finset.sum_le_sum fun α _ => ?_
          have h1 : 0 ≤ (|hhat f α| - |hhat g α|) ^ 2 := sq_nonneg _
          have h2 : |hhat f α| ^ 2 = hhat f α * hhat f α := by rw [sq_abs, sq]
          have h3 : |hhat g α| ^ 2 = hhat g α * hhat g α := by rw [sq_abs, sq]
          rw [abs_mul]
          nlinarith
    _ = ((∑ α ∈ Finset.Nat.antidiagonalTuple n m, hhat f α * hhat f α) +
          (∑ α ∈ Finset.Nat.antidiagonalTuple n m, hhat g α * hhat g α)) / 2 := by
          rw [← Finset.sum_div, Finset.sum_add_distrib]

end Lemma25CoeffL1

theorem solution :
    ∀ (n : ℕ) (f g : (Fin n → ℝ) → ℝ), GrothendieckLB.IsSignFn f → GrothendieckLB.IsSignFn g →
      Summable (fun m => |GrothendieckPD.Digits.coeff m f g|) ∧
        ∑' m, |GrothendieckPD.Digits.coeff m f g| ≤ 1 := by
  intro n f g hf hg
  have hbound : ∀ s : Finset ℕ, ∑ m ∈ s, |GrothendieckPD.Digits.coeff m f g| ≤ 1 := by
    intro s
    calc
      ∑ m ∈ s, |GrothendieckPD.Digits.coeff m f g|
          ≤ ∑ m ∈ s, (GrothendieckPD.Digits.coeff m f f + GrothendieckPD.Digits.coeff m g g) / 2 :=
            Finset.sum_le_sum fun m _ => Lemma25CoeffL1.abs_coeff_le_avg m f g
      _ = ((∑ m ∈ s, GrothendieckPD.Digits.coeff m f f) +
            (∑ m ∈ s, GrothendieckPD.Digits.coeff m g g)) / 2 := by
            rw [← Finset.sum_div, Finset.sum_add_distrib]
      _ ≤ (1 + 1) / 2 := by
            have h1 := Lemma25CoeffL1.sum_coeff_self_le_one hf s
            have h2 := Lemma25CoeffL1.sum_coeff_self_le_one hg s
            linarith
      _ = 1 := by norm_num
  have hsum : Summable (fun m => |GrothendieckPD.Digits.coeff m f g|) :=
    summable_of_sum_le (fun m => abs_nonneg _) hbound
  exact ⟨hsum, hsum.tsum_le_of_sum_le hbound⟩
