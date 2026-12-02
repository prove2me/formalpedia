-- Prove2me | solution 1 for GrothendieckPD.Digits.lemma_2_5_coeff_integrable
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-02T09:50:00.856159+00:00
-- url     : https://prove2.me/submissions/663c3948-d915-49bf-b02a-e9511a20c60d

import Mathlib
import Definitions.hex_84.hex_2f.Def_GrothendieckPD_Digits_FiniteGames

open MeasureTheory ProbabilityTheory Filter GrothendieckPD.Digits
open scoped BigOperators

namespace Lemma25CoeffIntegrable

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

lemma integrable_hermite_mul_pdf (k : ℕ) :
    Integrable (fun t : ℝ => Polynomial.aeval t (Polynomial.hermite k) * gaussianPDFReal 0 1 t) := by
  have h := (integrable_poly_mul_exp ((Polynomial.hermite k).map (Int.castRingHom ℝ)) (1 / 2) (by norm_num)).const_mul
    (Real.sqrt (2 * Real.pi))⁻¹
  refine h.congr (ae_of_all _ fun t => ?_)
  have hpdf : gaussianPDFReal 0 1 t = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(t ^ 2 / 2)) := by
    unfold gaussianPDFReal; simp [neg_div]
  simp only [hpdf, Polynomial.aeval_def, Polynomial.eval_map]
  have hmap : Int.castRingHom ℝ = algebraMap ℤ ℝ := rfl
  rw [hmap]
  ring_nf

lemma measurable_moment {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (H : Ω → (Fin n → ℝ) → ℝ) (hH : Measurable (Function.uncurry H)) (α : Fin n → ℕ) :
    StronglyMeasurable (fun ω => GrothendieckLB.gaussExp fun x =>
      H ω x * ∏ i, Polynomial.aeval (x i) (Polynomial.hermite (α i))) := by
  unfold GrothendieckLB.gaussExp
  have hmeas_w : Measurable (fun x : Fin n → ℝ =>
      (∏ i, Polynomial.aeval (x i) (Polynomial.hermite (α i))) * ∏ i, gaussianPDFReal 0 1 (x i)) := by
    refine (Finset.measurable_prod _ fun i _ => ?_).mul (Finset.measurable_prod _ fun i _ => ?_)
    · exact (Polynomial.continuous_aeval _).measurable.comp (measurable_pi_apply i)
    · exact (measurable_gaussianPDFReal 0 1).comp (measurable_pi_apply i)
  have hjoint : StronglyMeasurable (fun p : Ω × (Fin n → ℝ) =>
      H p.1 p.2 * (∏ i, Polynomial.aeval (p.2 i) (Polynomial.hermite (α i))) *
        ∏ i, gaussianPDFReal 0 1 (p.2 i)) := by
    have heq : (fun p : Ω × (Fin n → ℝ) =>
        H p.1 p.2 * (∏ i, Polynomial.aeval (p.2 i) (Polynomial.hermite (α i))) *
          ∏ i, gaussianPDFReal 0 1 (p.2 i)) =
        fun p => Function.uncurry H p *
          ((∏ i, Polynomial.aeval (p.2 i) (Polynomial.hermite (α i))) *
            ∏ i, gaussianPDFReal 0 1 (p.2 i)) := by
      ext p; simp [Function.uncurry, mul_assoc]
    rw [heq]
    exact (hH.mul (hmeas_w.comp measurable_snd)).stronglyMeasurable
  exact hjoint.integral_prod_right'

lemma bound_moment {n : ℕ} (f : (Fin n → ℝ) → ℝ) (hf : GrothendieckLB.IsSignFn f) (α : Fin n → ℕ) :
    |GrothendieckLB.gaussExp fun x => f x * ∏ i, Polynomial.aeval (x i) (Polynomial.hermite (α i))| ≤
      ∏ i, ∫ t, |Polynomial.aeval t (Polynomial.hermite (α i))| * gaussianPDFReal 0 1 t := by
  unfold GrothendieckLB.gaussExp
  have hdom : Integrable (fun x : Fin n → ℝ =>
      ∏ i, (|Polynomial.aeval (x i) (Polynomial.hermite (α i))| * gaussianPDFReal 0 1 (x i))) := by
    refine Integrable.fin_nat_prod
      (f := fun i t => |Polynomial.aeval t (Polynomial.hermite (α i))| * gaussianPDFReal 0 1 t)
      (μ := fun _ : Fin n => (volume : Measure ℝ)) fun i => ?_
    refine (integrable_hermite_mul_pdf (α i)).norm.congr (ae_of_all _ fun t => ?_)
    simp [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 t)]
  have hle : ∀ x : Fin n → ℝ,
      ‖f x * (∏ i, Polynomial.aeval (x i) (Polynomial.hermite (α i))) *
          ∏ i, gaussianPDFReal 0 1 (x i)‖ ≤
        ∏ i, (|Polynomial.aeval (x i) (Polynomial.hermite (α i))| * gaussianPDFReal 0 1 (x i)) := by
    intro x
    have hfx : |f x| = 1 := by rcases hf.2 x with h | h <;> simp [h]
    have hpdf : 0 ≤ ∏ i, gaussianPDFReal 0 1 (x i) :=
      Finset.prod_nonneg fun i _ => gaussianPDFReal_nonneg 0 1 (x i)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, hfx, one_mul, abs_of_nonneg hpdf,
      Finset.abs_prod, ← Finset.prod_mul_distrib]
  calc
    |∫ x, f x * (∏ i, Polynomial.aeval (x i) (Polynomial.hermite (α i))) *
        ∏ i, gaussianPDFReal 0 1 (x i)|
        = ‖∫ x, f x * (∏ i, Polynomial.aeval (x i) (Polynomial.hermite (α i))) *
            ∏ i, gaussianPDFReal 0 1 (x i)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ x, ‖f x * (∏ i, Polynomial.aeval (x i) (Polynomial.hermite (α i))) *
            ∏ i, gaussianPDFReal 0 1 (x i)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ (x : Fin n → ℝ), ∏ i, (|Polynomial.aeval (x i) (Polynomial.hermite (α i))| * gaussianPDFReal 0 1 (x i)) := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) hdom (ae_of_all _ hle)
    _ = ∏ i, ∫ t, |Polynomial.aeval t (Polynomial.hermite (α i))| * gaussianPDFReal 0 1 t := by
          rw [show (volume : Measure (Fin n → ℝ)) = Measure.pi (fun _ : Fin n => (volume : Measure ℝ)) from rfl,
            MeasureTheory.integral_fin_nat_prod_eq_prod
              (f := fun i t => |Polynomial.aeval t (Polynomial.hermite (α i))| * gaussianPDFReal 0 1 t)]

end Lemma25CoeffIntegrable

theorem solution :
    ∀ (n m : ℕ) (S : GrothendieckLB.MixedScheme n),
      MeasureTheory.Integrable (fun ω => GrothendieckPD.Digits.coeff m (S.F ω) (S.G ω)) S.μ := by
  intro n m S
  let _ : MeasurableSpace S.Ω := S.mΩ
  let _ : IsProbabilityMeasure S.μ := S.prob
  unfold GrothendieckPD.Digits.coeff GrothendieckLB.pmInner
  refine integrable_finsetSum (Finset.Nat.antidiagonalTuple n m) fun α _ => ?_
  let C : ℝ := ∏ i, ∫ t, |Polynomial.aeval t (Polynomial.hermite (α i))| * gaussianPDFReal 0 1 t
  have hC_nonneg : 0 ≤ C := Finset.prod_nonneg fun i _ =>
    integral_nonneg fun t => mul_nonneg (abs_nonneg _) (gaussianPDFReal_nonneg 0 1 t)
  have hsmF := Lemma25CoeffIntegrable.measurable_moment S.F S.measurable_F α
  have hsmG := Lemma25CoeffIntegrable.measurable_moment S.G S.measurable_G α
  have hsm : AEStronglyMeasurable (fun ω =>
      (GrothendieckLB.gaussExp fun x => S.F ω x * ∏ i, Polynomial.aeval (x i) (Polynomial.hermite (α i))) *
      (GrothendieckLB.gaussExp fun x => S.G ω x * ∏ i, Polynomial.aeval (x i) (Polynomial.hermite (α i))) /
      ∏ i, ((α i).factorial : ℝ)) S.μ :=
    ((hsmF.measurable.mul hsmG.measurable).div_const _).aestronglyMeasurable
  refine (integrable_const (C * C / ∏ i, ((α i).factorial : ℝ))).mono' hsm (ae_of_all _ fun ω => ?_)
  have hF := Lemma25CoeffIntegrable.bound_moment (S.F ω) (S.sign_F ω) α
  have hG := Lemma25CoeffIntegrable.bound_moment (S.G ω) (S.sign_G ω) α
  have hfac_pos : 0 < ∏ i : Fin n, ((α i).factorial : ℝ) :=
    Finset.prod_pos fun i _ => Nat.cast_pos.mpr (Nat.factorial_pos _)
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hfac_pos]
  exact div_le_div_of_nonneg_right (mul_le_mul hF hG (abs_nonneg _) hC_nonneg) hfac_pos.le
