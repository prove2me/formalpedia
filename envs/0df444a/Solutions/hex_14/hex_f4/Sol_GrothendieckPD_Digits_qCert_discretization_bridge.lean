-- Prove2me | solution 1 for GrothendieckPD.Digits.qCert_discretization_bridge
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-02T16:54:47.251226+00:00
-- url     : https://prove2.me/submissions/c35ae9cd-45fb-4f37-9009-bf67618ae26f

import Mathlib
import Definitions.hex_84.hex_2f.Def_GrothendieckPD_Digits_FiniteGames
import Theorems.hex_05.hex_39.Thm_GrothendieckConstant_grothendieckConst_bounds
import Theorems.hex_0e.hex_40.Thm_GrothendieckPD_Digits_lemma_2_5_coeff_l1

open MeasureTheory ProbabilityTheory GrothendieckPD.Digits
open scoped BigOperators InnerProductSpace

namespace Lemma25Parseval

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
  | zero => simp [Polynomial.hermite_zero]
  | succ n ih =>
    rw [Polynomial.hermite_succ (n + 1), ih]
    simp only [map_sub, Polynomial.derivative_mul, Polynomial.derivative_X, one_mul,
      Polynomial.derivative_natCast, zero_mul, zero_add, ih]
    rw [Polynomial.hermite_succ n]
    push_cast; ring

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
    simp only [map_sub, map_mul, Polynomial.aeval_X]; ring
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
      ring_nf; exact le_rfl

lemma integrable_hermite_exp (n : ℕ) :
    Integrable (fun x : ℝ => Polynomial.aeval x (Polynomial.hermite n) * Real.exp (-(x ^ 2 / 2))) := by
  have h := integrable_poly_mul_exp ((Polynomial.hermite n).map (Int.castRingHom ℝ)) (1 / 2) (by norm_num)
  refine h.congr (ae_of_all _ fun x => ?_)
  simp [Polynomial.aeval_def, Polynomial.eval_map, div_eq_mul_inv, mul_comm]

lemma integrable_psi_mul_psi_pdf (m n : ℕ) :
    Integrable (fun x : ℝ => psi m x * psi n x * gaussianPDFReal 0 1 x) := by
  have h := (integrable_poly_mul_exp
    ((Polynomial.hermite m).map (Int.castRingHom ℝ) * (Polynomial.hermite n).map (Int.castRingHom ℝ))
    (1 / 2) (by norm_num)).const_mul
    ((Real.sqrt (m.factorial : ℝ))⁻¹ * (Real.sqrt (n.factorial : ℝ))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹)
  refine h.congr (ae_of_all _ fun x => ?_)
  simp only [psi, gaussianPDFReal_std, Polynomial.eval_mul, Polynomial.aeval_def, Polynomial.eval_map]
  have hmap : Int.castRingHom ℝ = algebraMap ℤ ℝ := rfl
  rw [hmap]; ring_nf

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
          rw [← integral_const_mul]; congr 1; ext x; rw [gaussianPDFReal_std]; ring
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
    | zero => simp [Polynomial.hermite_zero]
    | succ m =>
      have hder : Polynomial.derivative ((Polynomial.hermite (m + 1)).map (Int.castRingHom ℝ)) =
          Polynomial.C ((m + 1 : ℕ) : ℝ) * (Polynomial.hermite m).map (Int.castRingHom ℝ) := by
        rw [Polynomial.derivative_map, derivative_hermite, Polynomial.map_mul, Polynomial.map_natCast,
          Polynomial.C_eq_natCast]
      rw [hder]
      simp_rw [Polynomial.eval_mul, Polynomial.eval_C, hcast m, mul_assoc]
      rw [integral_const_mul, ih m]
      by_cases hmn : m = n
      · subst hmn; simp [Nat.factorial_succ]
      · simp [hmn]

lemma integral_psi_mul_psi_pdf (m n : ℕ) :
    ∫ x, psi m x * psi n x * gaussianPDFReal 0 1 x = if m = n then 1 else 0 := by
  have h1 : ∫ x, psi m x * psi n x * gaussianPDFReal 0 1 x =
      ∫ x, psi m x * psi n x ∂gamma1 := by
    rw [integral_gamma1]; congr 1; ext x; ring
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

lemma gaussMeasure_eq_withDensity (n : ℕ) :
    gaussMeasure n = volume.withDensity (fun x : Fin n → ℝ => ENNReal.ofReal (∏ i, gaussianPDFReal 0 1 (x i))) := by
  unfold gaussMeasure
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  have hind : ∀ x : Fin n → ℝ,
      (Set.univ.pi s).indicator (fun y => ENNReal.ofReal (∏ i, gaussianPDFReal 0 1 (y i))) x =
        ENNReal.ofReal (∏ i, (s i).indicator (gaussianPDFReal 0 1) (x i)) := by
    intro x
    by_cases hx : x ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hx]
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Set.indicator_of_mem (hx i (Set.mem_univ i))]
    · rw [Set.indicator_of_notMem hx]
      simp only [Set.mem_univ_pi, not_forall] at hx
      obtain ⟨i0, hi0⟩ := hx
      have h0 : (∏ i, (s i).indicator (gaussianPDFReal 0 1) (x i)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i0) (Set.indicator_of_notMem hi0 _)
      rw [h0, ENNReal.ofReal_zero]
  rw [← lintegral_indicator (MeasurableSet.univ_pi hs)]
  simp_rw [hind]
  have hint_prod : Integrable (fun x : Fin n → ℝ => ∏ i, (s i).indicator (gaussianPDFReal 0 1) (x i)) :=
    Integrable.fin_nat_prod (f := fun i t => (s i).indicator (gaussianPDFReal 0 1) t)
      (μ := fun _ => (volume : Measure ℝ)) fun i =>
      (integrable_gaussianPDFReal 0 1).indicator (hs i)
  have hnn_prod : 0 ≤ᵐ[volume] (fun x : Fin n → ℝ => ∏ i, (s i).indicator (gaussianPDFReal 0 1) (x i)) :=
    ae_of_all _ fun x => Finset.prod_nonneg fun i _ =>
      Set.indicator_nonneg (fun t _ => gaussianPDFReal_nonneg 0 1 t) _
  rw [← ofReal_integral_eq_lintegral_ofReal hint_prod hnn_prod,
    integral_fin_nat_prod_volume_eq_prod (f := fun i t => (s i).indicator (gaussianPDFReal 0 1) t),
    ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg fun t =>
      Set.indicator_nonneg (fun u _ => gaussianPDFReal_nonneg 0 1 u) _)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [ofReal_integral_eq_lintegral_ofReal ((integrable_gaussianPDFReal 0 1).indicator (hs i))
    (ae_of_all _ fun t => Set.indicator_nonneg (fun u _ => gaussianPDFReal_nonneg 0 1 u) _)]
  rw [gaussianReal_of_var_ne_zero 0 (by norm_num), withDensity_apply _ (hs i),
    ← lintegral_indicator (hs i)]
  congr 1; ext t
  by_cases ht : t ∈ s i
  · simp [ht, gaussianPDF_def]
  · simp [ht]

lemma integral_gaussMeasure_eq_gaussExp {n : ℕ} (F : (Fin n → ℝ) → ℝ) :
    ∫ x, F x ∂gaussMeasure n = GrothendieckLB.gaussExp F := by
  rw [gaussMeasure_eq_withDensity,
    integral_withDensity_eq_integral_toReal_smul
      ((measurable_pdfProd n).ennreal_ofReal)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  unfold GrothendieckLB.gaussExp
  congr 1; ext x
  rw [ENNReal.toReal_ofReal (pdfProd_nonneg x), smul_eq_mul, mul_comm]

lemma integrable_psiVec_mul_psiVec_pdf {n : ℕ} (α β : Fin n → ℕ) :
    Integrable (fun x : Fin n → ℝ => psiVec α x * psiVec β x * ∏ i, gaussianPDFReal 0 1 (x i)) := by
  have h : (fun x : Fin n → ℝ => psiVec α x * psiVec β x * ∏ i, gaussianPDFReal 0 1 (x i)) =
      fun x => ∏ i, (psi (α i) (x i) * psi (β i) (x i) * gaussianPDFReal 0 1 (x i)) := by
    ext x; unfold psiVec; rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  rw [h]
  exact Integrable.fin_nat_prod (fun i => integrable_psi_mul_psi_pdf (α i) (β i))

lemma gaussExp_psiVec_mul_psiVec {n : ℕ} (α β : Fin n → ℕ) :
    GrothendieckLB.gaussExp (fun x => psiVec α x * psiVec β x) = if α = β then 1 else 0 := by
  unfold GrothendieckLB.gaussExp
  have h : (fun x : Fin n → ℝ => psiVec α x * psiVec β x * ∏ i, gaussianPDFReal 0 1 (x i)) =
      fun x => ∏ i, (psi (α i) (x i) * psi (β i) (x i) * gaussianPDFReal 0 1 (x i)) := by
    ext x; unfold psiVec; rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  rw [h, integral_fin_nat_prod_volume_eq_prod
    (f := fun i t => psi (α i) t * psi (β i) t * gaussianPDFReal 0 1 t)]
  simp_rw [integral_psi_mul_psi_pdf]
  by_cases hab : α = β
  · subst hab; simp
  · rw [if_neg hab]
    have hex : ∃ i, α i ≠ β i := by
      by_contra hall; push Not at hall; exact hab (funext hall)
    obtain ⟨i, hi⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

instance instIsProbGaussMeasure (n : ℕ) : IsProbabilityMeasure (gaussMeasure n) := by
  unfold gaussMeasure
  infer_instance

lemma memLp_psiVec {n : ℕ} (α : Fin n → ℕ) : MemLp (psiVec α) 2 (gaussMeasure n) := by
  rw [memLp_two_iff_integrable_sq (measurable_psiVec α).aestronglyMeasurable]
  rw [gaussMeasure_eq_withDensity,
    integrable_withDensity_iff ((measurable_pdfProd n).ennreal_ofReal)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine (integrable_psiVec_mul_psiVec_pdf α α).congr (ae_of_all _ fun x => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (pdfProd_nonneg x), sq]

lemma memLp_signFn {n : ℕ} {f : (Fin n → ℝ) → ℝ} (hf : GrothendieckLB.IsSignFn f) :
    MemLp f 2 (gaussMeasure n) := by
  refine MemLp.of_bound hf.1.aestronglyMeasurable 1 (ae_of_all _ fun x => ?_)
  rcases hf.2 x with h | h <;> simp [h]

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
    congr 1; ext x; rw [Finset.prod_div_distrib]; ring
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
          rw [← hsq]; ring

end Lemma25Parseval


namespace QCertBridge

open Lemma25Parseval

/-! ### Part 1: Properties of `qCert` -/

lemma qCert_eq_zero_of_ge (m : ℕ) (hm : 22 ≤ m) : qCert m = 0 := by
  match m with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 =>
    omega
  | _ + 22 => rfl

lemma qCert_abs_le_one (m : ℕ) : |qCert m| ≤ 1 := by
  by_cases hm : m < 22
  · interval_cases m <;> norm_num [qCert]
  · rw [qCert_eq_zero_of_ge m (by omega)]; norm_num

lemma gamePayoff_qCert_eq_sum {d : ℕ} (f g : (Fin d → ℝ) → ℝ) :
    gamePayoff qCert f g = ∑ m ∈ Finset.range 22, qCert m * coeff m f g := by
  unfold gamePayoff
  refine tsum_eq_sum fun m hm => ?_
  rw [Finset.mem_range, not_lt] at hm
  rw [qCert_eq_zero_of_ge m hm, zero_mul]

lemma gameValue_qCert_bddAbove (d : ℕ) :
    BddAbove {s : ℝ | ∃ f g : (Fin d → ℝ) → ℝ, GrothendieckLB.IsSignFn f ∧
      GrothendieckLB.IsSignFn g ∧ s = gamePayoff qCert f g} := by
  refine ⟨22, ?_⟩
  rintro s ⟨f, g, hf, hg, rfl⟩
  rw [gamePayoff_qCert_eq_sum]
  have hl1 := GrothendieckPD.Digits.lemma_2_5_coeff_l1 d f g hf hg
  calc ∑ m ∈ Finset.range 22, qCert m * coeff m f g
      ≤ ∑ m ∈ Finset.range 22, |qCert m * coeff m f g| :=
        Finset.sum_le_sum fun m _ => le_abs_self _
    _ ≤ ∑ _m ∈ Finset.range 22, (1 : ℝ) := by
        refine Finset.sum_le_sum fun m _ => ?_
        rw [abs_mul]
        have hcm : |coeff m f g| ≤ 1 :=
          (hl1.1.le_tsum m (fun _ _ => abs_nonneg _)).trans hl1.2
        nlinarith [qCert_abs_le_one m, abs_nonneg (qCert m), abs_nonneg (coeff m f g)]
    _ = 22 := by norm_num

lemma gameValue_le_gameValueInf_qCert (d : ℕ) :
    gameValue d qCert ≤ gameValueInf qCert := by
  unfold gameValueInf
  refine le_ciSup (f := fun n => gameValue n qCert) ?_ d
  refine ⟨22, ?_⟩
  rintro s ⟨n, rfl⟩
  unfold gameValue
  refine csSup_le ?_ ?_
  · refine ⟨gamePayoff qCert (fun _ => 1) (fun _ => 1),
      fun _ => 1, fun _ => 1,
      ⟨measurable_const, fun _ => Or.inl rfl⟩,
      ⟨measurable_const, fun _ => Or.inl rfl⟩, rfl⟩
  · rintro y ⟨f, g, hf, hg, rfl⟩
    rw [gamePayoff_qCert_eq_sum]
    have hl1 := GrothendieckPD.Digits.lemma_2_5_coeff_l1 n f g hf hg
    calc ∑ m ∈ Finset.range 22, qCert m * coeff m f g
        ≤ ∑ m ∈ Finset.range 22, |qCert m * coeff m f g| :=
          Finset.sum_le_sum fun m _ => le_abs_self _
      _ ≤ ∑ _m ∈ Finset.range 22, (1 : ℝ) := by
          refine Finset.sum_le_sum fun m _ => ?_
          rw [abs_mul]
          have hcm : |coeff m f g| ≤ 1 :=
            (hl1.1.le_tsum m (fun _ _ => abs_nonneg _)).trans hl1.2
          nlinarith [qCert_abs_le_one m, abs_nonneg (qCert m), abs_nonneg (coeff m f g)]
      _ = 22 := by norm_num

/-! ### Part 2: Finite Bessel inequality for `psiVec` -/

lemma bessel_finite {d : ℕ} (h : (Fin d → ℝ) → ℝ) (hh : MemLp h 2 (gaussMeasure d))
    (F : Finset (Fin d → ℕ)) :
    ∑ α ∈ F, (hhat h α) ^ 2 ≤ ∫ x, (h x) ^ 2 ∂gaussMeasure d := by
  let g : (Fin d → ℝ) → ℝ := fun x => ∑ α ∈ F, hhat h α * psiVec α x
  have hg : MemLp g 2 (gaussMeasure d) :=
    memLp_finsetSum F fun α _ => (memLp_psiVec α).const_mul (hhat h α)
  have hdiff_sq : 0 ≤ ∫ x, (h x - g x) ^ 2 ∂gaussMeasure d :=
    integral_nonneg fun x => sq_nonneg _
  have hh2 : Integrable (fun x => (h x) ^ 2) (gaussMeasure d) :=
    hh.integrable_sq
  have hg2 : Integrable (fun x => (g x) ^ 2) (gaussMeasure d) :=
    hg.integrable_sq
  have hhg : Integrable (fun x => 2 * (h x * g x)) (gaussMeasure d) :=
    (hh.integrable_mul hg).const_mul 2
  have hh2_sub : Integrable (fun x => (h x) ^ 2 - 2 * (h x * g x)) (gaussMeasure d) :=
    hh2.sub hhg
  have hexp : (fun x => (h x - g x) ^ 2) = fun x => ((h x) ^ 2 - 2 * (h x * g x)) + (g x) ^ 2 := by
    ext x; ring
  have hcross : ∫ x, h x * g x ∂gaussMeasure d = ∑ α ∈ F, (hhat h α) ^ 2 := by
    have hpt : (fun x => h x * g x) = fun x => ∑ α ∈ F, hhat h α * (h x * psiVec α x) := by
      ext x; simp only [g, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ => by ring
    have hintα : ∀ α ∈ F, Integrable (fun x => hhat h α * (h x * psiVec α x)) (gaussMeasure d) :=
      fun α _ => (hh.integrable_mul (memLp_psiVec α)).const_mul (hhat h α)
    rw [hpt, integral_finsetSum F hintα]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [integral_const_mul, integral_gaussMeasure_eq_gaussExp]
    unfold hhat; ring
  have hgsq : ∫ x, (g x) ^ 2 ∂gaussMeasure d = ∑ α ∈ F, (hhat h α) ^ 2 := by
    have hpt : (fun x => (g x) ^ 2) =
        fun x => ∑ α ∈ F, ∑ β ∈ F, (hhat h α * hhat h β) * (psiVec α x * psiVec β x) := by
      ext x
      simp only [g, sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring
    have hintαβ : ∀ α ∈ F, ∀ β ∈ F,
        Integrable (fun x => (hhat h α * hhat h β) * (psiVec α x * psiVec β x)) (gaussMeasure d) :=
      fun α _ β _ => ((memLp_psiVec α).integrable_mul (memLp_psiVec β)).const_mul _
    rw [hpt, integral_finsetSum F fun α hα => integrable_finsetSum F (hintαβ α hα)]
    refine Finset.sum_congr rfl fun α hα => ?_
    rw [integral_finsetSum F (hintαβ α hα)]
    have hterm : ∀ β ∈ F, ∫ x, (hhat h α * hhat h β) * (psiVec α x * psiVec β x) ∂gaussMeasure d =
        if α = β then (hhat h α) ^ 2 else 0 := by
      intro β _
      rw [integral_const_mul, integral_gaussMeasure_eq_gaussExp, gaussExp_psiVec_mul_psiVec]
      split_ifs with hab
      · subst hab; ring
      · simp
    rw [Finset.sum_congr rfl hterm]
    simp [hα]
  rw [hexp, integral_add hh2_sub hg2, integral_sub hh2 hhg, integral_const_mul, hcross, hgsq] at hdiff_sq
  linarith

/-! ### Part 3: Lower bound `E[‖x‖] ≥ (1 - 1/d) * √d` -/

lemma integrable_poly_gamma1 (P : Polynomial ℝ) :
    Integrable (fun y : ℝ => P.eval y) gamma1 := by
  let gNN : ℝ → NNReal := fun y => ⟨gaussianPDFReal 0 1 y, gaussianPDFReal_nonneg 0 1 y⟩
  have hEq : gamma1 = volume.withDensity (fun y => (gNN y : ENNReal)) := by
    have h1 := gaussianReal_of_var_ne_zero (0 : ℝ) (by norm_num : (1 : NNReal) ≠ 0)
    change gaussianReal 0 1 = _
    rw [h1]
    congr 1; ext y
    rw [gaussianPDF_def]
    dsimp only
    rw [ENNReal.ofReal_eq_coe_nnreal (gaussianPDFReal_nonneg 0 1 y)]
    rfl
  have hg_meas : Measurable gNN := (measurable_gaussianPDFReal 0 1).subtype_mk
  rw [hEq, integrable_withDensity_iff_integrable_smul₀ hg_meas.aemeasurable]
  have hbase := (integrable_poly_mul_exp P (1 / 2) (by norm_num)).const_mul
    (Real.sqrt (2 * Real.pi))⁻¹
  refine hbase.congr (ae_of_all _ fun y => ?_)
  change (Real.sqrt (2 * Real.pi))⁻¹ * (P.eval y * Real.exp (-(1 / 2 : ℝ) * y ^ 2)) =
    gaussianPDFReal 0 1 y * P.eval y
  rw [gaussianPDFReal_std]
  have hneg : -(1 / 2 : ℝ) * y ^ 2 = -(y ^ 2 / 2) := by ring
  rw [hneg]; ring

lemma integral_sq_gamma1 : ∫ x : ℝ, x ^ 2 ∂gamma1 = 1 := by
  have h := integral_hermite_mul_hermite 1 1
  simp only [Polynomial.hermite_one, Polynomial.aeval_X, ↓reduceIte, Nat.factorial_one, Nat.cast_one] at h
  simpa [sq] using h

lemma integral_sq_sub_one_gamma1 : ∫ x : ℝ, (x ^ 2 - 1) ∂gamma1 = 0 := by
  have hint : Integrable (fun x : ℝ => x ^ 2) gamma1 :=
    (integrable_poly_gamma1 (Polynomial.X ^ 2)).congr (ae_of_all _ fun y => by simp)
  rw [integral_sub hint (integrable_const 1), integral_sq_gamma1, integral_const, probReal_univ, one_smul, sub_self]

lemma integral_sq_sub_one_sq_gamma1 : ∫ x : ℝ, (x ^ 2 - 1) ^ 2 ∂gamma1 = 2 := by
  have h := integral_hermite_mul_hermite 2 2
  have hHe2 : ∀ x : ℝ, Polynomial.aeval x (Polynomial.hermite 2) = x ^ 2 - 1 := by
    intro x
    rw [Polynomial.hermite_succ 1, derivative_hermite 0, Polynomial.hermite_one, Polynomial.hermite_zero]
    simp; ring
  simp_rw [hHe2] at h
  norm_num [Nat.factorial] at h
  simpa [sq] using h

lemma integrable_sq_sub_one_gamma1 : Integrable (fun x : ℝ => x ^ 2 - 1) gamma1 :=
  (integrable_poly_gamma1 (Polynomial.X ^ 2 - 1)).congr (ae_of_all _ fun y => by simp)

lemma integrable_sq_sub_one_sq_gamma1 : Integrable (fun x : ℝ => (x ^ 2 - 1) ^ 2) gamma1 :=
  (integrable_poly_gamma1 ((Polynomial.X ^ 2 - 1) ^ 2)).congr (ae_of_all _ fun y => by simp)

lemma integral_norm_ge (d : ℕ) (hd : 1 ≤ d) :
    (1 - 1 / (d : ℝ)) * Real.sqrt d ≤
      ∫ x : Fin d → ℝ, Real.sqrt (∑ r : Fin d, (x r) ^ 2) ∂gaussMeasure d := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hsd_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd_pos
  -- Pointwise polynomial lower bound: for s ≥ 0, 1 + (s^2 - 1)/2 - (s^2 - 1)^2/2 ≤ s
  have hpt : ∀ x : Fin d → ℝ,
      1 + ((∑ r : Fin d, ((x r) ^ 2 - 1)) / (d : ℝ)) / 2 -
        (((∑ r : Fin d, ((x r) ^ 2 - 1)) / (d : ℝ)) ^ 2) / 2 ≤
      Real.sqrt (∑ r : Fin d, (x r) ^ 2) / Real.sqrt d := by
    intro x
    let s : ℝ := Real.sqrt (∑ r : Fin d, (x r) ^ 2) / Real.sqrt d
    have hs_nn : 0 ≤ s := div_nonneg (Real.sqrt_nonneg _) (le_of_lt hsd_pos)
    have hs_sq : s ^ 2 - 1 = (∑ r : Fin d, ((x r) ^ 2 - 1)) / (d : ℝ) := by
      dsimp only [s]
      rw [div_pow, Real.sq_sqrt (Finset.sum_nonneg fun r _ => sq_nonneg _), Real.sq_sqrt (le_of_lt hd_pos)]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      field_simp [ne_of_gt hd_pos]
    rw [← hs_sq]
    have hpoly : s - (1 + (s ^ 2 - 1) / 2 - (s ^ 2 - 1) ^ 2 / 2) = (s - 1) ^ 2 * (s ^ 2 + 2 * s) / 2 := by ring
    have hnn : 0 ≤ (s - 1) ^ 2 * (s ^ 2 + 2 * s) / 2 := by positivity
    linarith
  -- Integrability of the coordinate terms on gaussMeasure d
  have hint_coord : ∀ r : Fin d, Integrable (fun x : Fin d → ℝ => (x r) ^ 2 - 1) (gaussMeasure d) := fun r =>
    (measurePreserving_eval (fun _ : Fin d => gamma1) r).integrable_comp_of_integrable integrable_sq_sub_one_gamma1
  have hint_coord_sq : ∀ r : Fin d, Integrable (fun x : Fin d → ℝ => ((x r) ^ 2 - 1) ^ 2) (gaussMeasure d) := fun r =>
    (measurePreserving_eval (fun _ : Fin d => gamma1) r).integrable_comp_of_integrable integrable_sq_sub_one_sq_gamma1
  have hint_cross : ∀ r r' : Fin d, Integrable (fun x : Fin d → ℝ => ((x r) ^ 2 - 1) * ((x r') ^ 2 - 1)) (gaussMeasure d) := by
    intro r r'
    by_cases hrr' : r = r'
    · subst hrr'; simpa [sq] using hint_coord_sq r
    · have hprod : (fun x : Fin d → ℝ => ((x r) ^ 2 - 1) * ((x r') ^ 2 - 1)) =
          fun x => ∏ i : Fin d, if i = r then ((x i) ^ 2 - 1) else if i = r' then ((x i) ^ 2 - 1) else 1 := by
        ext x
        have h1 : ∏ i : Fin d, (if i = r then ((x i) ^ 2 - 1) else if i = r' then ((x i) ^ 2 - 1) else 1) =
            ((x r) ^ 2 - 1) * ((x r') ^ 2 - 1) := by
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ r)]
          simp only [↓reduceIte]
          congr 1
          have hr'mem : r' ∈ Finset.univ.erase r := Finset.mem_erase.mpr ⟨Ne.symm hrr', Finset.mem_univ r'⟩
          rw [← Finset.mul_prod_erase _ _ hr'mem]
          simp only [if_neg (Ne.symm hrr'), ↓reduceIte]
          have hrest : ∏ i ∈ (Finset.univ.erase r).erase r',
              (if i = r then (x i) ^ 2 - 1 else if i = r' then (x i) ^ 2 - 1 else 1) = 1 := by
            refine Finset.prod_eq_one fun i hi => ?_
            have hi1 : i ≠ r' := (Finset.mem_erase.mp hi).1
            have hi2 : i ≠ r := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
            simp [hi1, hi2]
          rw [hrest, mul_one]
        exact h1.symm
      rw [hprod]
      unfold gaussMeasure
      refine Integrable.fin_nat_prod (μ := fun _ => gamma1)
        (f := fun i t => if i = r then (t ^ 2 - 1) else if i = r' then (t ^ 2 - 1) else 1) fun i => ?_
      split_ifs
      · exact integrable_sq_sub_one_gamma1
      · exact integrable_sq_sub_one_gamma1
      · exact integrable_const 1
  -- Compute the two integrals
  have hI1 : ∫ x : Fin d → ℝ, (∑ r : Fin d, ((x r) ^ 2 - 1)) ∂gaussMeasure d = 0 := by
    rw [integral_finsetSum _ fun r _ => hint_coord r]
    refine Finset.sum_eq_zero fun r _ => ?_
    have hmap := (measurePreserving_eval (fun _ : Fin d => gamma1) r).map_eq
    have heq : ∫ x : Fin d → ℝ, ((x r) ^ 2 - 1) ∂gaussMeasure d = ∫ t : ℝ, (t ^ 2 - 1) ∂gamma1 := by
      rw [← hmap, integral_map (measurable_pi_apply r).aemeasurable (by fun_prop)]
      rfl
    rw [heq, integral_sq_sub_one_gamma1]
  have hI2 : ∫ x : Fin d → ℝ, (∑ r : Fin d, ((x r) ^ 2 - 1)) ^ 2 ∂gaussMeasure d = 2 * (d : ℝ) := by
    have hsq : (fun x : Fin d → ℝ => (∑ r : Fin d, ((x r) ^ 2 - 1)) ^ 2) =
        fun x => ∑ r : Fin d, ∑ r' : Fin d, ((x r) ^ 2 - 1) * ((x r') ^ 2 - 1) := by
      ext x; rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ => Finset.mul_sum _ _ _
    rw [hsq, integral_finsetSum _ fun r _ => integrable_finsetSum _ fun r' _ => hint_cross r r']
    have hrow : ∀ r : Fin d,
        ∫ x : Fin d → ℝ, (∑ r' : Fin d, ((x r) ^ 2 - 1) * ((x r') ^ 2 - 1)) ∂gaussMeasure d = 2 := by
      intro r
      rw [integral_finsetSum _ fun r' _ => hint_cross r r']
      have hterm : ∀ r' : Fin d,
          ∫ x : Fin d → ℝ, ((x r) ^ 2 - 1) * ((x r') ^ 2 - 1) ∂gaussMeasure d =
            if r' = r then 2 else 0 := by
        intro r'
        by_cases hrr' : r' = r
        · subst hrr'
          rw [if_pos rfl]
          have hmap := (measurePreserving_eval (fun _ : Fin d => gamma1) r').map_eq
          have heq : ∫ x : Fin d → ℝ, ((x r') ^ 2 - 1) * ((x r') ^ 2 - 1) ∂gaussMeasure d =
              ∫ t : ℝ, (t ^ 2 - 1) ^ 2 ∂gamma1 := by
            rw [← hmap, integral_map (measurable_pi_apply r').aemeasurable (by fun_prop)]
            simp [sq, gaussMeasure]
          rw [heq, integral_sq_sub_one_sq_gamma1]
        · rw [if_neg hrr']
          have hprod : (fun x : Fin d → ℝ => ((x r) ^ 2 - 1) * ((x r') ^ 2 - 1)) =
              fun x => ∏ i : Fin d, if i = r then ((x i) ^ 2 - 1) else if i = r' then ((x i) ^ 2 - 1) else 1 := by
            ext x
            rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ r)]
            simp only [↓reduceIte]
            congr 1
            have hr'mem : r' ∈ Finset.univ.erase r := Finset.mem_erase.mpr ⟨hrr', Finset.mem_univ r'⟩
            rw [← Finset.mul_prod_erase _ _ hr'mem]
            simp only [if_neg hrr', ↓reduceIte]
            have hrest : ∏ i ∈ (Finset.univ.erase r).erase r',
                (if i = r then (x i) ^ 2 - 1 else if i = r' then (x i) ^ 2 - 1 else 1) = 1 := by
              refine Finset.prod_eq_one fun i hi => ?_
              have hi1 : i ≠ r' := (Finset.mem_erase.mp hi).1
              have hi2 : i ≠ r := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
              simp [hi1, hi2]
            rw [hrest, mul_one]
          rw [hprod]
          unfold gaussMeasure
          rw [integral_fin_nat_prod_eq_prod
            (f := fun i t => if i = r then (t ^ 2 - 1) else if i = r' then (t ^ 2 - 1) else 1)]
          refine Finset.prod_eq_zero (Finset.mem_univ r) ?_
          simp [integral_sq_sub_one_gamma1]
      simp [hterm]
    simp [hrow, mul_comm]
  -- Integrability of LHS and RHS of hpt
  have hint_sum : Integrable (fun x : Fin d → ℝ => ∑ r : Fin d, ((x r) ^ 2 - 1)) (gaussMeasure d) :=
    integrable_finsetSum _ fun r _ => hint_coord r
  have hint_sum_sq : Integrable (fun x : Fin d → ℝ => (∑ r : Fin d, ((x r) ^ 2 - 1)) ^ 2) (gaussMeasure d) := by
    have hsq : (fun x : Fin d → ℝ => (∑ r : Fin d, ((x r) ^ 2 - 1)) ^ 2) =
        fun x => ∑ r : Fin d, ∑ r' : Fin d, ((x r) ^ 2 - 1) * ((x r') ^ 2 - 1) := by
      ext x; rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ => Finset.mul_sum _ _ _
    rw [hsq]
    exact integrable_finsetSum _ fun r _ => integrable_finsetSum _ fun r' _ => hint_cross r r'
  have hint_L : Integrable (fun x : Fin d → ℝ =>
      1 + ((∑ r : Fin d, ((x r) ^ 2 - 1)) / (d : ℝ)) / 2 -
        (((∑ r : Fin d, ((x r) ^ 2 - 1)) / (d : ℝ)) ^ 2) / 2) (gaussMeasure d) := by
    refine ((integrable_const (1 : ℝ)).add ((hint_sum.div_const (d : ℝ)).div_const 2)).sub ?_
    have hrew : (fun x : Fin d → ℝ => (((∑ r : Fin d, ((x r) ^ 2 - 1)) / (d : ℝ)) ^ 2) / 2) =
        fun x => (∑ r : Fin d, ((x r) ^ 2 - 1)) ^ 2 / (2 * (d : ℝ) ^ 2) := by
      ext x; ring
    rw [hrew]
    exact hint_sum_sq.div_const _
  have hint_norm : Integrable (fun x : Fin d → ℝ => Real.sqrt (∑ r : Fin d, (x r) ^ 2)) (gaussMeasure d) := by
    have hbound : Integrable (fun x : Fin d → ℝ => 1 + ∑ r : Fin d, (x r) ^ 2) (gaussMeasure d) := by
      refine (integrable_const 1).add (integrable_finsetSum _ fun r _ => ?_)
      have := (hint_coord r).add (integrable_const 1)
      exact this.congr (ae_of_all _ fun x => by simp)
    refine hbound.mono' ?_ (ae_of_all _ fun x => ?_)
    · exact (Real.continuous_sqrt.comp (continuous_finsetSum _ fun r _ =>
        (continuous_apply r).pow 2)).measurable.aestronglyMeasurable
    · rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      have hs : 0 ≤ ∑ r : Fin d, (x r) ^ 2 := Finset.sum_nonneg fun r _ => sq_nonneg _
      nlinarith [sq_nonneg (Real.sqrt (∑ r : Fin d, (x r) ^ 2) - 1), Real.sq_sqrt hs]
  have hle := integral_mono hint_L (hint_norm.div_const (Real.sqrt d)) hpt
  -- Compute LHS integral
  have hL_val : ∫ x : Fin d → ℝ,
      (1 + ((∑ r : Fin d, ((x r) ^ 2 - 1)) / (d : ℝ)) / 2 -
        (((∑ r : Fin d, ((x r) ^ 2 - 1)) / (d : ℝ)) ^ 2) / 2) ∂gaussMeasure d =
      1 - 1 / (d : ℝ) := by
    have h1 : Integrable (fun x : Fin d → ℝ => ((∑ r : Fin d, ((x r) ^ 2 - 1)) / (d : ℝ)) / 2) (gaussMeasure d) :=
      (hint_sum.div_const _).div_const _
    have h1add : Integrable (fun x : Fin d → ℝ => 1 + ((∑ r : Fin d, ((x r) ^ 2 - 1)) / (d : ℝ)) / 2) (gaussMeasure d) :=
      (integrable_const 1).add h1
    have h2 : Integrable (fun x : Fin d → ℝ => (((∑ r : Fin d, ((x r) ^ 2 - 1)) / (d : ℝ)) ^ 2) / 2) (gaussMeasure d) := by
      have hrew : (fun x : Fin d → ℝ => (((∑ r : Fin d, ((x r) ^ 2 - 1)) / (d : ℝ)) ^ 2) / 2) =
          fun x => (∑ r : Fin d, ((x r) ^ 2 - 1)) ^ 2 / (2 * (d : ℝ) ^ 2) := by ext x; ring
      rw [hrew]; exact hint_sum_sq.div_const _
    rw [integral_sub h1add h2, integral_add (integrable_const 1) h1,
      integral_const, probReal_univ, one_smul, integral_div, integral_div, hI1]
    have hrew : (fun x : Fin d → ℝ => (((∑ r : Fin d, ((x r) ^ 2 - 1)) / (d : ℝ)) ^ 2) / 2) =
        fun x => (∑ r : Fin d, ((x r) ^ 2 - 1)) ^ 2 / (2 * (d : ℝ) ^ 2) := by ext x; ring
    rw [hrew, integral_div, hI2]
    field_simp [ne_of_gt hd_pos]
    ring
  rw [hL_val, integral_div] at hle
  exact (le_div_iff₀ hsd_pos).mp hle

/-! ### Part 4: Finite δ-net on the unit sphere and measurable Voronoi map -/

lemma exists_sphere_net (d : ℕ) (hd : 1 ≤ d) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (M : ℕ) (_ : 0 < M) (v : Fin M → EuclideanSpace ℝ (Fin d)),
      (∀ i, ‖v i‖ = 1) ∧
      ∀ w : EuclideanSpace ℝ (Fin d), ‖w‖ = 1 → ∃ i : Fin M, ‖w - v i‖ < δ := by
  let S : Set (EuclideanSpace ℝ (Fin d)) := Metric.sphere 0 1
  have hcomp : IsCompact S := isCompact_sphere 0 1
  have hcov : S ⊆ ⋃ y ∈ S, Metric.ball y δ := fun y hy =>
    Set.mem_biUnion hy (Metric.mem_ball_self hδ)
  obtain ⟨t, htS, ht_fin, htsub⟩ := hcomp.elim_finite_subcover_image (fun y _ => Metric.isOpen_ball) hcov
  let tFin : Finset (EuclideanSpace ℝ (Fin d)) := ht_fin.toFinset
  have hne : tFin.Nonempty := by
    let e0 : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, by omega⟩ 1
    have he0 : e0 ∈ S := by simp [S, e0]
    have hmem := htsub he0
    simp only [Set.mem_iUnion] at hmem
    obtain ⟨y, hy, _⟩ := hmem
    exact ⟨y, ht_fin.mem_toFinset.mpr hy⟩
  let e : Fin tFin.card ≃ tFin := (Fintype.equivFinOfCardEq (Fintype.card_coe tFin)).symm
  refine ⟨tFin.card, Finset.card_pos.mpr hne, fun i => (e i).1, ?_, ?_⟩
  · intro i
    have hmem : (e i).1 ∈ S := htS (ht_fin.mem_toFinset.mp (e i).2)
    simpa [S, Metric.mem_sphere] using hmem
  · intro w hw
    have hwS : w ∈ S := by simpa [S, Metric.mem_sphere] using hw
    have hmem := htsub hwS
    simp only [Set.mem_iUnion] at hmem
    obtain ⟨y, hyt, hball⟩ := hmem
    refine ⟨e.symm ⟨y, ht_fin.mem_toFinset.mpr hyt⟩, ?_⟩
    simpa [Metric.mem_ball, dist_eq_norm] using hball

noncomputable def firstIdx {d : ℕ} (v : ℕ → EuclideanSpace ℝ (Fin d)) (δ : ℝ) :
    ℕ → EuclideanSpace ℝ (Fin d) → ℕ
  | 0, _ => 0
  | k + 1, w => if ‖w - v k‖ < δ then k else firstIdx v δ k w

lemma firstIdx_lt {d : ℕ} (v : ℕ → EuclideanSpace ℝ (Fin d)) (δ : ℝ) :
    ∀ (M : ℕ) (_ : 0 < M) (w : EuclideanSpace ℝ (Fin d)), firstIdx v δ M w < M
  | 0, h, _ => absurd h (Nat.not_lt_zero 0)
  | 1, _, w => by rw [firstIdx]; split_ifs <;> simp [firstIdx]
  | k + 2, _, w => by
    rw [firstIdx]
    split_ifs
    · omega
    · exact Nat.lt_trans (firstIdx_lt v δ (k + 1) (Nat.zero_lt_succ k) w) (Nat.lt_succ_self _)

lemma firstIdx_spec {d : ℕ} (v : ℕ → EuclideanSpace ℝ (Fin d)) (δ : ℝ) :
    ∀ (M : ℕ) (w : EuclideanSpace ℝ (Fin d)),
      (∃ i < M, ‖w - v i‖ < δ) → ‖w - v (firstIdx v δ M w)‖ < δ
  | 0, _, ⟨i, hi, _⟩ => absurd hi (Nat.not_lt_zero i)
  | k + 1, w, ⟨i, hi, hlt⟩ => by
    dsimp [firstIdx]
    split_ifs with hk
    · exact hk
    · have hi' : i < k := by
        by_contra hge
        have heq : i = k := by omega
        subst heq; exact hk hlt
      exact firstIdx_spec v δ k w ⟨i, hi', hlt⟩

lemma measurable_firstIdx {d : ℕ} (v : ℕ → EuclideanSpace ℝ (Fin d)) (δ : ℝ) :
    ∀ M : ℕ, Measurable (firstIdx v δ M)
  | 0 => measurable_const
  | k + 1 => by
    dsimp [firstIdx]
    refine Measurable.ite ?_ measurable_const (measurable_firstIdx v δ k)
    exact measurableSet_lt ((continuous_id.sub continuous_const).norm.measurable) measurable_const

/-! ### Part 5: Main discretization bridge -/

lemma qCert_bridge_for_eps (c : ℝ) (hc : 0 < c) (hqc : gameValueInf qCert ≤ c)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (M d : ℕ) (A : Matrix (Fin M) (Fin M) ℝ) (u : Fin M → EuclideanSpace ℝ (Fin d)),
      (∀ i, ‖u i‖ = 1) ∧
      GrothendieckConstant.optValue A ≤ c ∧
      1 - ε ≤ ∑ i, ∑ j, A i j * ⟪u i, u j⟫_ℝ := by
  -- Choose d ≥ 1 and δ ∈ (0, 1) so that 2 * (1 - δ)^2 * (1 - 1/d)^2 - 1 ≥ 1 - ε
  obtain ⟨d0, hd0⟩ := exists_nat_gt (8 / ε)
  let d : ℕ := max d0 4
  have hd1 : 1 ≤ d := by omega
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hd_gt : 8 / ε < (d : ℝ) := lt_of_lt_of_le hd0 (Nat.cast_le.mpr (le_max_left _ _))
  have hd_inv : 1 / (d : ℝ) < ε / 8 := by
    rw [div_lt_div_iff₀ hd_pos (by norm_num : (0 : ℝ) < 8)]
    have := (div_lt_iff₀ hε).mp hd_gt
    linarith
  let δ : ℝ := min (ε / 8) (1 / 4)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ_le : δ ≤ ε / 8 := min_le_left _ _
  have hδ_lt1 : δ ≤ 1 / 4 := min_le_right _ _
  obtain ⟨M, hM, v, hv_norm, hv_net⟩ := exists_sphere_net d hd1 δ hδ_pos
  -- Extend v to ℕ → EuclideanSpace ℝ (Fin d) for firstIdx
  let vNat : ℕ → EuclideanSpace ℝ (Fin d) := fun k => if hk : k < M then v ⟨k, hk⟩ else v ⟨0, hM⟩
  have hvNat_eq : ∀ (k : ℕ) (hk : k < M), vNat k = v ⟨k, hk⟩ := fun k hk => dif_pos hk
  -- Normalize x ∈ (Fin d → ℝ) onto S^{d-1}
  let toEuc : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) := (EuclideanSpace.equiv (Fin d) ℝ).symm
  have htoEuc_meas : Measurable toEuc :=
    (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.measurable
  let wMap : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) := fun x =>
    if ‖toEuc x‖ = 0 then v ⟨0, hM⟩ else (‖toEuc x‖)⁻¹ • toEuc x
  have hwMap_meas : Measurable wMap := by
    unfold wMap
    refine Measurable.ite ?_ measurable_const ?_
    · exact isClosed_singleton.measurableSet.preimage htoEuc_meas.norm
    · exact htoEuc_meas.norm.inv.smul htoEuc_meas
  have hwMap_norm : ∀ x, ‖wMap x‖ = 1 := by
    intro x
    dsimp only [wMap]
    split_ifs with h0
    · exact hv_norm ⟨0, hM⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0]
  -- Voronoi cell assignment ι : (Fin d → ℝ) → Fin M
  let ι : (Fin d → ℝ) → Fin M := fun x => ⟨firstIdx vNat δ M (wMap x), firstIdx_lt vNat δ M hM (wMap x)⟩
  have hι_meas : Measurable ι := by
    let toFin : ℕ → Fin M := fun k => if hk : k < M then ⟨k, hk⟩ else ⟨0, hM⟩
    have hι_eq : ι = fun x => toFin (firstIdx vNat δ M (wMap x)) := by
      ext x
      dsimp only [ι, toFin]
      rw [dif_pos (firstIdx_lt vNat δ M hM (wMap x))]
    rw [hι_eq]
    exact (measurable_of_countable toFin).comp ((measurable_firstIdx vNat δ M).comp hwMap_meas)
  have hι_dist : ∀ x : Fin d → ℝ, ‖wMap x - v (ι x)‖ < δ := by
    intro x
    have hex : ∃ i < M, ‖wMap x - vNat i‖ < δ := by
      obtain ⟨i, hi⟩ := hv_net (wMap x) (hwMap_norm x)
      exact ⟨i.1, i.2, by rw [hvNat_eq i.1 i.2]; exact hi⟩
    have hspec := firstIdx_spec vNat δ M (wMap x) hex
    have hlt := firstIdx_lt vNat δ M hM (wMap x)
    rw [hvNat_eq _ hlt] at hspec
    exact hspec
  -- Define the M × M discretized matrix A
  let cellInt : Fin M → (Fin d → ℕ) → ℝ := fun i α =>
    ∫ x, (if ι x = i then (1 : ℝ) else 0) * psiVec α x ∂gaussMeasure d
  let A : Matrix (Fin M) (Fin M) ℝ := fun i j =>
    ∑ m ∈ Finset.range 22, qCert m *
      ∑ α ∈ Finset.Nat.antidiagonalTuple d m, cellInt i α * cellInt j α
  -- Key bilinear identity: for ANY a, b : Fin M → ℝ, ∑ i, ∑ j, A i j * a i * b j = gamePayoff qCert (a ∘ ι) (b ∘ ι)
  have hhhat_step : ∀ (a : Fin M → ℝ) (α : Fin d → ℕ),
      hhat (fun x => a (ι x)) α = ∑ i : Fin M, a i * cellInt i α := by
    intro a α
    have hpt : (fun x : Fin d → ℝ => a (ι x) * psiVec α x) =
        fun x => ∑ i : Fin M, a i * ((if ι x = i then (1 : ℝ) else 0) * psiVec α x) := by
      ext x
      rw [Finset.sum_eq_single (ι x)]
      · simp
      · intro i _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hint_i : ∀ i : Fin M, Integrable
        (fun x : Fin d → ℝ => (if ι x = i then (1 : ℝ) else 0) * psiVec α x) (gaussMeasure d) := by
      intro i
      refine ((memLp_psiVec α).integrable one_le_two).norm.mono' ?_ (ae_of_all _ fun x => ?_)
      · have h1 : Measurable (fun x : Fin d → ℝ => if ι x = i then (1 : ℝ) else 0) :=
          Measurable.ite (measurableSet_eq_fun hι_meas measurable_const) measurable_const measurable_const
        exact (h1.mul (measurable_psiVec α)).aestronglyMeasurable
      · split_ifs <;> simp
    unfold hhat
    rw [← integral_gaussMeasure_eq_gaussExp, hpt,
      integral_finsetSum _ fun i _ => (hint_i i).const_mul (a i)]
    refine Finset.sum_congr rfl fun i _ => integral_const_mul _ _
  have hbilin : ∀ a b : Fin M → ℝ,
      ∑ i, ∑ j, A i j * a i * b j = gamePayoff qCert (fun x => a (ι x)) (fun x => b (ι x)) := by
    intro a b
    rw [gamePayoff_qCert_eq_sum]
    calc ∑ i, ∑ j, A i j * a i * b j
        = ∑ i, ∑ j, ∑ m ∈ Finset.range 22, qCert m *
            ∑ α ∈ Finset.Nat.antidiagonalTuple d m, (a i * cellInt i α) * (b j * cellInt j α) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          dsimp only [A]
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [mul_assoc, mul_assoc, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun α _ => by ring
      _ = ∑ m ∈ Finset.range 22, qCert m *
            ∑ α ∈ Finset.Nat.antidiagonalTuple d m,
              (∑ i, a i * cellInt i α) * (∑ j, b j * cellInt j α) := by
          trans ∑ m ∈ Finset.range 22, ∑ i, ∑ j, qCert m *
              ∑ α ∈ Finset.Nat.antidiagonalTuple d m, (a i * cellInt i α) * (b j * cellInt j α)
          · trans ∑ i, ∑ m ∈ Finset.range 22, ∑ j, qCert m *
                ∑ α ∈ Finset.Nat.antidiagonalTuple d m, (a i * cellInt i α) * (b j * cellInt j α)
            · exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
            · exact Finset.sum_comm
          · refine Finset.sum_congr rfl fun m _ => ?_
            simp_rw [← Finset.mul_sum]
            congr 1
            trans ∑ α ∈ Finset.Nat.antidiagonalTuple d m, ∑ i, ∑ j, (a i * cellInt i α) * (b j * cellInt j α)
            · trans ∑ i, ∑ α ∈ Finset.Nat.antidiagonalTuple d m, ∑ j, (a i * cellInt i α) * (b j * cellInt j α)
              · exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
              · exact Finset.sum_comm
            · refine Finset.sum_congr rfl fun α _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ m ∈ Finset.range 22, qCert m * coeff m (fun x => a (ι x)) (fun x => b (ι x)) := by
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [coeff_eq_sum_hhat]
          congr 1
          refine Finset.sum_congr rfl fun α _ => by rw [hhhat_step a α, hhhat_step b α]
  -- Verify OPT(A) ≤ c
  have hopt_le : GrothendieckConstant.optValue A ≤ c := by
    unfold GrothendieckConstant.optValue
    refine csSup_le ?_ ?_
    · exact ⟨∑ i, ∑ j, A i j * 1 * 1, fun _ => 1, fun _ => 1,
        fun _ => Or.inl rfl, fun _ => Or.inl rfl, rfl⟩
    · rintro s ⟨x, y, hx, hy, rfl⟩
      rw [hbilin x y]
      have hfx : GrothendieckLB.IsSignFn (fun z => x (ι z)) :=
        ⟨(measurable_of_finite x).comp hι_meas, fun z => hx (ι z)⟩
      have hgy : GrothendieckLB.IsSignFn (fun z => y (ι z)) :=
        ⟨(measurable_of_finite y).comp hι_meas, fun z => hy (ι z)⟩
      have hle1 : gamePayoff qCert (fun z => x (ι z)) (fun z => y (ι z)) ≤ gameValue d qCert :=
        le_csSup (gameValue_qCert_bddAbove d) ⟨_, _, hfx, hgy, rfl⟩
      exact hle1.trans ((gameValue_le_gameValueInf_qCert d).trans hqc)
  -- Verify SDP lower bound ∑ i, ∑ j, A i j * ⟪v i, v j⟫_ℝ ≥ 1 - ε
  have hsdp_ge : 1 - ε ≤ ∑ i, ∑ j, A i j * ⟪v i, v j⟫_ℝ := by
    let uStep : Fin d → (Fin d → ℝ) → ℝ := fun r x => (v (ι x)) r
    have hinner_exp : ∑ i, ∑ j, A i j * ⟪v i, v j⟫_ℝ =
        ∑ r : Fin d, gamePayoff qCert (uStep r) (uStep r) := by
      have h1 : ∀ i j, A i j * ⟪v i, v j⟫_ℝ = ∑ r : Fin d, A i j * (v i r) * (v j r) := by
        intro i j
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp only [star_trivial, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => by ring
      simp_rw [h1]
      trans ∑ r : Fin d, ∑ i, ∑ j, A i j * (v i r) * (v j r)
      · trans ∑ i, ∑ r : Fin d, ∑ j, A i j * (v i r) * (v j r)
        · exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
        · exact Finset.sum_comm
      · refine Finset.sum_congr rfl fun r _ => hbilin (fun i => v i r) (fun j => v j r)
    rw [hinner_exp]
    -- Apply finite Bessel inequality for each coordinate r
    have huStep_memLp : ∀ r : Fin d, MemLp (uStep r) 2 (gaussMeasure d) := by
      intro r
      refine MemLp.of_bound (((measurable_of_finite fun i : Fin M => (v i) r).comp hι_meas).aestronglyMeasurable)
        1 (ae_of_all _ fun x => ?_)
      have hle : |(v (ι x)) r| ≤ ‖v (ι x)‖ := by
        have := PiLp.norm_apply_le (v (ι x)) r
        simpa [Real.norm_eq_abs] using this
      rw [hv_norm (ι x)] at hle
      simpa [uStep, Real.norm_eq_abs] using hle
    have hcoord_sq_sum : ∑ r : Fin d, ∫ x, (uStep r x) ^ 2 ∂gaussMeasure d = 1 := by
      rw [← integral_finsetSum _ fun r _ => (huStep_memLp r).integrable_sq]
      have hpt1 : (fun x : Fin d → ℝ => ∑ r : Fin d, (uStep r x) ^ 2) = fun _ => (1 : ℝ) := by
        ext x
        have h1 := EuclideanSpace.norm_sq_eq (v (ι x))
        rw [hv_norm (ι x), one_pow] at h1
        simpa [uStep, Real.norm_eq_abs, sq_abs] using h1.symm
      rw [hpt1, integral_const, probReal_univ, one_smul]
    -- Bessel on F = ⋃ m ∈ range 22, antidiagonalTuple d m
    let F : Finset (Fin d → ℕ) := (Finset.range 22).biUnion (Finset.Nat.antidiagonalTuple d)
    have hdisj : Set.PairwiseDisjoint (↑(Finset.range 22) : Set ℕ) (Finset.Nat.antidiagonalTuple d) := by
      intro m1 _ m2 _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro α h1 h2
      exact hne ((Finset.Nat.mem_antidiagonalTuple.mp h1).symm.trans (Finset.Nat.mem_antidiagonalTuple.mp h2))
    have hpayoff_ge : ∀ r : Fin d,
        2 * coeff 1 (uStep r) (uStep r) - ∫ x, (uStep r x) ^ 2 ∂gaussMeasure d ≤
          gamePayoff qCert (uStep r) (uStep r) := by
      intro r
      rw [gamePayoff_qCert_eq_sum]
      have hbes : ∑ m ∈ Finset.range 22, coeff m (uStep r) (uStep r) ≤
          ∫ x, (uStep r x) ^ 2 ∂gaussMeasure d := by
        have hsum_eq : ∑ m ∈ Finset.range 22, coeff m (uStep r) (uStep r) =
            ∑ α ∈ F, (hhat (uStep r) α) ^ 2 := by
          rw [Finset.sum_biUnion hdisj]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [coeff_eq_sum_hhat]
          refine Finset.sum_congr rfl fun α _ => (sq _).symm
        rw [hsum_eq]
        exact bessel_finite (uStep r) (huStep_memLp r) F
      have hnn : ∀ m, 0 ≤ coeff m (uStep r) (uStep r) := fun m => by
        rw [coeff_eq_sum_hhat]
        exact Finset.sum_nonneg fun α _ => mul_self_nonneg _
      have h1mem : (1 : ℕ) ∈ Finset.range 22 := by decide
      have hsplit1 : ∑ m ∈ Finset.range 22, qCert m * coeff m (uStep r) (uStep r) =
          coeff 1 (uStep r) (uStep r) +
            ∑ m ∈ (Finset.range 22).erase 1, qCert m * coeff m (uStep r) (uStep r) := by
        rw [← Finset.add_sum_erase _ _ h1mem]
        have hq1 : qCert 1 = 1 := rfl
        rw [hq1, one_mul]
      have hsplit2 : ∑ m ∈ Finset.range 22, coeff m (uStep r) (uStep r) =
          coeff 1 (uStep r) (uStep r) +
            ∑ m ∈ (Finset.range 22).erase 1, coeff m (uStep r) (uStep r) :=
        (Finset.add_sum_erase _ _ h1mem).symm
      have hrest : -(∑ m ∈ (Finset.range 22).erase 1, coeff m (uStep r) (uStep r)) ≤
          ∑ m ∈ (Finset.range 22).erase 1, qCert m * coeff m (uStep r) (uStep r) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_le_sum fun m _ => ?_
        have hqm := (abs_le.mp (qCert_abs_le_one m)).1
        nlinarith [hnn m]
      linarith
    have hsum_payoff_ge : 2 * (∑ r : Fin d, coeff 1 (uStep r) (uStep r)) - 1 ≤
        ∑ r : Fin d, gamePayoff qCert (uStep r) (uStep r) := by
      have h1 := Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) => hpayoff_ge r
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hcoord_sq_sum] at h1
      exact h1
    -- Lower bound ∑ r, coeff 1 (uStep r) (uStep r) via diagonal degree-1 Hermite coefficients
    let eDeg : Fin d → (Fin d → ℕ) := fun r i => if i = r then 1 else 0
    have heDeg_mem : ∀ r : Fin d, eDeg r ∈ Finset.Nat.antidiagonalTuple d 1 := by
      intro r
      rw [Finset.Nat.mem_antidiagonalTuple]
      simp [eDeg]
    have hpsi_eDeg : ∀ (r : Fin d) (x : Fin d → ℝ), psiVec (eDeg r) x = x r := by
      intro r x
      unfold psiVec
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ r)]
      have h1 : psi (eDeg r r) (x r) = x r := by simp [eDeg, psi]
      have h2 : ∏ i ∈ Finset.univ.erase r, psi (eDeg r i) (x i) = 1 := by
        refine Finset.prod_eq_one fun i hi => ?_
        have hne : i ≠ r := (Finset.mem_erase.mp hi).1
        simp [eDeg, hne, psi, Polynomial.hermite_zero]
      rw [h1, h2, mul_one]
    have hcoeff1_ge : ∀ r : Fin d, (hhat (uStep r) (eDeg r)) ^ 2 ≤ coeff 1 (uStep r) (uStep r) := by
      intro r
      rw [coeff_eq_sum_hhat]
      have hle := Finset.single_le_sum (f := fun α => hhat (uStep r) α * hhat (uStep r) α)
        (fun α _ => mul_self_nonneg _) (heDeg_mem r)
      simpa [sq] using hle
    have hcs_diag : (∑ r : Fin d, hhat (uStep r) (eDeg r)) ^ 2 ≤
        (d : ℝ) * ∑ r : Fin d, (hhat (uStep r) (eDeg r)) ^ 2 := by
      have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin d)))
        (f := fun r => hhat (uStep r) (eDeg r))
      simpa using h
    -- Evaluate ∑ r, hhat (uStep r) (eDeg r) = ∫ x, ⟪v (ι x), toEuc x⟫_ℝ ∂gaussMeasure d
    have hint_ux : ∀ r : Fin d, Integrable (fun x : Fin d → ℝ => uStep r x * x r) (gaussMeasure d) := by
      intro r
      have hxr : MemLp (fun x : Fin d → ℝ => x r) 2 (gaussMeasure d) := by
        have h1 := memLp_psiVec (eDeg r)
        exact h1.ae_eq (ae_of_all _ fun x => hpsi_eDeg r x)
      exact (huStep_memLp r).integrable_mul hxr
    have hdiag_sum : ∑ r : Fin d, hhat (uStep r) (eDeg r) =
        ∫ x : Fin d → ℝ, ⟪v (ι x), toEuc x⟫_ℝ ∂gaussMeasure d := by
      have h1 : ∀ r : Fin d, hhat (uStep r) (eDeg r) = ∫ x : Fin d → ℝ, uStep r x * x r ∂gaussMeasure d := by
        intro r
        unfold hhat
        rw [← integral_gaussMeasure_eq_gaussExp]
        congr 1; ext x; rw [hpsi_eDeg]
      simp_rw [h1]
      rw [← integral_finsetSum _ fun r _ => hint_ux r]
      congr 1; ext x
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, dotProduct]
      refine Finset.sum_congr rfl fun r _ => by
        change (v (ι x)) r * x r = x r * (v (ι x)) r
        ring
    -- Pointwise lower bound: (1 - δ) * ‖toEuc x‖ ≤ ⟪v (ι x), toEuc x⟫_ℝ
    have hinner_pt : ∀ x : Fin d → ℝ,
        (1 - δ) * Real.sqrt (∑ r : Fin d, (x r) ^ 2) ≤ ⟪v (ι x), toEuc x⟫_ℝ := by
      intro x
      have hnorm_eq : ‖toEuc x‖ = Real.sqrt (∑ r : Fin d, (x r) ^ 2) := by
        rw [EuclideanSpace.norm_eq]
        congr 1
        refine Finset.sum_congr rfl fun r _ => ?_
        simp [toEuc, Real.norm_eq_abs, sq_abs]
      rw [← hnorm_eq]
      by_cases hx0 : ‖toEuc x‖ = 0
      · have hx : toEuc x = 0 := norm_eq_zero.mp hx0
        simp [hx]
      · have hw_inner : ⟪wMap x, toEuc x⟫_ℝ = ‖toEuc x‖ := by
          dsimp only [wMap]
          rw [if_neg hx0, real_inner_smul_left, real_inner_self_eq_norm_sq]
          field_simp [hx0]
        have hdiff_le : |⟪wMap x - v (ι x), toEuc x⟫_ℝ| ≤ δ * ‖toEuc x‖ := by
          calc |⟪wMap x - v (ι x), toEuc x⟫_ℝ|
              ≤ ‖wMap x - v (ι x)‖ * ‖toEuc x‖ := abs_real_inner_le_norm _ _
            _ ≤ δ * ‖toEuc x‖ := mul_le_mul_of_nonneg_right (le_of_lt (hι_dist x)) (norm_nonneg _)
        have hsub : ⟪wMap x - v (ι x), toEuc x⟫_ℝ = ‖toEuc x‖ - ⟪v (ι x), toEuc x⟫_ℝ := by
          rw [inner_sub_left, hw_inner]
        have hle := (abs_le.mp hdiff_le).2
        linarith
    have hint_norm : Integrable (fun x : Fin d → ℝ => Real.sqrt (∑ r : Fin d, (x r) ^ 2)) (gaussMeasure d) := by
      have hbound : Integrable (fun x : Fin d → ℝ => 1 + ∑ r : Fin d, (x r) ^ 2) (gaussMeasure d) := by
        refine (integrable_const 1).add (integrable_finsetSum _ fun r _ => ?_)
        have hxr : MemLp (fun x : Fin d → ℝ => x r) 2 (gaussMeasure d) :=
          (memLp_psiVec (eDeg r)).ae_eq (ae_of_all _ fun x => hpsi_eDeg r x)
        exact hxr.integrable_sq
      refine hbound.mono' ?_ (ae_of_all _ fun x => ?_)
      · exact (Real.continuous_sqrt.comp (continuous_finsetSum _ fun r _ =>
          (continuous_apply r).pow 2)).measurable.aestronglyMeasurable
      · rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        have hs : 0 ≤ ∑ r : Fin d, (x r) ^ 2 := Finset.sum_nonneg fun r _ => sq_nonneg _
        nlinarith [sq_nonneg (Real.sqrt (∑ r : Fin d, (x r) ^ 2) - 1), Real.sq_sqrt hs]
    have hint_inner : Integrable (fun x : Fin d → ℝ => ⟪v (ι x), toEuc x⟫_ℝ) (gaussMeasure d) := by
      have hrew : (fun x : Fin d → ℝ => ⟪v (ι x), toEuc x⟫_ℝ) =
          fun x => ∑ r : Fin d, uStep r x * x r := by
        ext x
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp only [star_trivial, dotProduct]
        refine Finset.sum_congr rfl fun r _ => by
          change x r * (v (ι x)) r = (v (ι x)) r * x r
          ring
      rw [hrew]
      exact integrable_finsetSum _ fun r _ => hint_ux r
    have hdiag_ge : (1 - δ) * (1 - 1 / (d : ℝ)) * Real.sqrt d ≤
        ∑ r : Fin d, hhat (uStep r) (eDeg r) := by
      rw [hdiag_sum]
      calc (1 - δ) * (1 - 1 / (d : ℝ)) * Real.sqrt d
          = (1 - δ) * ((1 - 1 / (d : ℝ)) * Real.sqrt d) := by ring
        _ ≤ (1 - δ) * ∫ x : Fin d → ℝ, Real.sqrt (∑ r : Fin d, (x r) ^ 2) ∂gaussMeasure d :=
            mul_le_mul_of_nonneg_left (integral_norm_ge d hd1) (by linarith)
        _ = ∫ x : Fin d → ℝ, (1 - δ) * Real.sqrt (∑ r : Fin d, (x r) ^ 2) ∂gaussMeasure d :=
            (integral_const_mul _ _).symm
        _ ≤ ∫ x : Fin d → ℝ, ⟪v (ι x), toEuc x⟫_ℝ ∂gaussMeasure d :=
            integral_mono (hint_norm.const_mul _) hint_inner hinner_pt
    have h1md : 0 ≤ 1 - 1 / (d : ℝ) := by
      have : (1 : ℝ) ≤ d := by exact_mod_cast hd1
      have : 1 / (d : ℝ) ≤ 1 := by rw [div_le_one hd_pos]; exact this
      linarith
    have hdiag_nn : 0 ≤ (1 - δ) * (1 - 1 / (d : ℝ)) * Real.sqrt d := by
      have : 0 ≤ 1 - δ := by linarith
      positivity
    have hcoeff1_sum_ge : ((1 - δ) * (1 - 1 / (d : ℝ))) ^ 2 ≤
        ∑ r : Fin d, coeff 1 (uStep r) (uStep r) := by
      have hsq_le : ((1 - δ) * (1 - 1 / (d : ℝ)) * Real.sqrt d) ^ 2 ≤
          (∑ r : Fin d, hhat (uStep r) (eDeg r)) ^ 2 :=
        pow_le_pow_left₀ hdiag_nn hdiag_ge 2
      have hsq_lhs : ((1 - δ) * (1 - 1 / (d : ℝ)) * Real.sqrt d) ^ 2 =
          (d : ℝ) * ((1 - δ) * (1 - 1 / (d : ℝ))) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (le_of_lt hd_pos)]; ring
      have hchain : (d : ℝ) * ((1 - δ) * (1 - 1 / (d : ℝ))) ^ 2 ≤
          (d : ℝ) * ∑ r : Fin d, coeff 1 (uStep r) (uStep r) := by
        calc (d : ℝ) * ((1 - δ) * (1 - 1 / (d : ℝ))) ^ 2
            = ((1 - δ) * (1 - 1 / (d : ℝ)) * Real.sqrt d) ^ 2 := hsq_lhs.symm
          _ ≤ (∑ r : Fin d, hhat (uStep r) (eDeg r)) ^ 2 := hsq_le
          _ ≤ (d : ℝ) * ∑ r : Fin d, (hhat (uStep r) (eDeg r)) ^ 2 := hcs_diag
          _ ≤ (d : ℝ) * ∑ r : Fin d, coeff 1 (uStep r) (uStep r) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => hcoeff1_ge r) (le_of_lt hd_pos)
      exact le_of_mul_le_mul_left hchain hd_pos
    -- Finish arithmetic: 2 * ((1 - δ) * (1 - 1/d))^2 - 1 ≥ 1 - ε
    have hprod_ge : 1 - ε / 4 ≤ (1 - δ) * (1 - 1 / (d : ℝ)) := by
      have h1 : 0 ≤ δ * (1 / (d : ℝ)) := by positivity
      nlinarith
    have hsq_ge : 1 - ε / 2 ≤ ((1 - δ) * (1 - 1 / (d : ℝ))) ^ 2 := by
      by_cases hε4 : ε / 4 ≤ 1
      · nlinarith [sq_nonneg (ε / 4)]
      · have h0 : 0 ≤ ((1 - δ) * (1 - 1 / (d : ℝ))) ^ 2 := sq_nonneg _
        linarith
    linarith
  exact ⟨M, d, A, v, hv_norm, hopt_le, hsdp_ge⟩

end QCertBridge

theorem solution (c : ℝ) (hc : 0 < c)
    (hqc : GrothendieckPD.Digits.gameValueInf GrothendieckPD.Digits.qCert ≤ c) :
    c⁻¹ ≤ GrothendieckConstant.grothendieckConst := by
  have hne : {K : ℝ | GrothendieckConstant.IsGrothendieckBound K}.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have h0 : GrothendieckConstant.grothendieckConst = 0 := by
      unfold GrothendieckConstant.grothendieckConst
      rw [hemp, Real.sInf_empty]
    have hlb := GrothendieckConstant.grothendieckConst_bounds.1
    have hpi := Real.pi_pos
    linarith
  unfold GrothendieckConstant.grothendieckConst
  refine le_csInf hne fun K hK => ?_
  -- First show 0 ≤ K (using 1×1 matrix [[1]])
  have hK_nn : 0 ≤ K := by
    let A1 : Matrix (Fin 1) (Fin 1) ℝ := fun _ _ => 1
    have hsdp1 : (1 : ℝ) ≤ GrothendieckConstant.sdpValue A1 := by
      unfold GrothendieckConstant.sdpValue
      have hbdd : BddAbove (GrothendieckConstant.sdpSet A1) := by
        refine ⟨1, ?_⟩
        rintro s ⟨d, u, v, hu, hv, rfl⟩
        simp only [A1, Fin.sum_univ_one, one_mul]
        have hcs := abs_real_inner_le_norm (u 0) (v 0)
        rw [hu 0, hv 0, mul_one] at hcs
        exact (abs_le.mp hcs).2
      refine le_csSup hbdd ?_
      refine ⟨1, fun _ => EuclideanSpace.single 0 1, fun _ => EuclideanSpace.single 0 1,
        fun _ => by simp, fun _ => by simp, ?_⟩
      simp [A1]
    have hopt1 : GrothendieckConstant.optValue A1 ≤ 1 := by
      unfold GrothendieckConstant.optValue
      refine csSup_le ⟨1, fun _ => 1, fun _ => 1, fun _ => Or.inl rfl, fun _ => Or.inl rfl, by simp [A1]⟩ ?_
      rintro s ⟨x, y, hx, hy, rfl⟩
      simp only [A1, Fin.sum_univ_one, one_mul]
      rcases hx 0 with h1 | h1 <;> rcases hy 0 with h2 | h2 <;> norm_num [h1, h2]
    have hle := hK 1 1 A1
    have hopt_ge1 : (1 : ℝ) ≤ GrothendieckConstant.optValue A1 := by
      unfold GrothendieckConstant.optValue
      have hbdd : BddAbove (GrothendieckConstant.optSet A1) := by
        refine ⟨1, ?_⟩
        rintro s ⟨x, y, hx, hy, rfl⟩
        simp only [A1, Fin.sum_univ_one, one_mul]
        rcases hx 0 with h1 | h1 <;> rcases hy 0 with h2 | h2 <;> norm_num [h1, h2]
      refine le_csSup hbdd ⟨fun _ => 1, fun _ => 1, fun _ => Or.inl rfl, fun _ => Or.inl rfl, by simp [A1]⟩
    by_contra hlt
    push Not at hlt
    nlinarith
  -- Show 1 ≤ K * c by showing 1 - ε ≤ K * c for every ε > 0
  have h1_le : 1 ≤ K * c := by
    by_contra hlt
    push Not at hlt
    let ε : ℝ := (1 - K * c) / 2
    have hεdef : ε = (1 - K * c) / 2 := rfl
    have hε : 0 < ε := by linarith
    obtain ⟨M, d, A, u, hu, hopt, hsdp⟩ := QCertBridge.qCert_bridge_for_eps c hc hqc ε hε
    have hbdd_sdp : BddAbove (GrothendieckConstant.sdpSet A) := by
      refine ⟨∑ i, ∑ j, |A i j|, ?_⟩
      rintro s ⟨d', u', v', hu', hv', rfl⟩
      calc ∑ i, ∑ j, A i j * ⟪u' i, v' j⟫_ℝ
          ≤ ∑ i, ∑ j, |A i j * ⟪u' i, v' j⟫_ℝ| :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => le_abs_self _
        _ ≤ ∑ i, ∑ j, |A i j| := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
            rw [abs_mul]
            have hcs := abs_real_inner_le_norm (u' i) (v' j)
            rw [hu' i, hv' j, mul_one] at hcs
            nlinarith [abs_nonneg (A i j), abs_nonneg ⟪u' i, v' j⟫_ℝ]
    have hsdp_val : 1 - ε ≤ GrothendieckConstant.sdpValue A :=
      hsdp.trans (le_csSup hbdd_sdp ⟨d, u, u, hu, hu, rfl⟩)
    have hle := hK M M A
    have hKc : 1 - ε ≤ K * c :=
      hsdp_val.trans (hle.trans (mul_le_mul_of_nonneg_left hopt hK_nn))
    linarith
  exact (inv_le_iff_one_le_mul₀ hc).mpr (by linarith)
