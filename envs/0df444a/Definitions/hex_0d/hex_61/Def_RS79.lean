-- Prove2me | Definitions.hex_0d.hex_61.Def_RS79
-- name    : RS79
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T08:25:20.245135+00:00
-- url     : https://prove2.me/theorems/0d61a3f4-6352-5fdf-8a0f-b6624213b7c1
-- title:
--   RSBounds mobius003 port RS79
-- statement:
--   Mechanical port of 0 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming. RS79: hb′ via field_simp+linarith
-- source:
--   Garald1/RSBounds @  ::

import Mathlib
import Definitions.hex_77.hex_f5.Def_CENTER79
set_option maxHeartbeats 800000

-- ==== TernaryGoldbach.Prelim.PNTMertens ====
/-
Ported from the PrimeNumberTheoremAnd project (https://github.com/AlexKontorovich/PrimeNumberTheoremAnd),
files `PrimeNumberTheoremAnd/EulerMaclaurin.lean` and `PrimeNumberTheoremAnd/IEANTN/Mertens.lean`
(revision of 2026-10-20), licensed under the Apache License 2.0 (see `LICENSE`).  Changes: the
two files are merged; the blueprint
annotations are removed; three integral lemmas are made public; `namespace Mertens` is renamed `TernaryGoldbach.PNTMertens`; the file is
truncated after `sum_mangoldt_div_log_eq` (Mertens' second theorem, von Mangoldt form, with the
constant identified as Euler's `γ`).
-/

/-!
# Mertens' second theorem with Euler's constant (from PNT+)

`TernaryGoldbach.PNTMertens.sum_mangoldt_div_log_eq`:
`∑_{d ≤ x} Λ(d)/(d log d) = log log x + γ + E₂Λ(x)`, and `E₂Λ.eq`:
`E₂Λ(x) = E₁Λ(x)/log x − ∫_x^∞ E₁Λ(t)/(t log² t) dt` for `x ≥ 2`, where
`E₁Λ(x) = ∑_{d ≤ x} Λ(d)/d − log x`.  Used for [H, Lemma C.2.2] in `Prelim/MertensProduct.lean`.
-/


/-! We prove the 1st order Euler-Maclaurin formula by specialising Abel summation and manipulating integrals. -/


section EulerMaclaurin

open Finset Interval MeasureTheory


variable {𝕜 : Type*} [RCLike 𝕜] {f : ℝ → 𝕜} {a b : ℝ}

/-- The 1st Bernoulli function. -/
noncomputable def B1 (x : ℝ) : ℝ := x - ⌊x⌋₊ - 1 / 2

@[fun_prop]
lemma aestronglyMeasurable_B1 : AEStronglyMeasurable B1 := by
  unfold B1
  fun_prop

lemma abs_B1_le_half {x : ℝ} (hx : 0 ≤ x) : |B1 x| ≤ 1 / 2 := by
  unfold B1
  refine abs_le.mpr ⟨?_, ?_⟩
  · grind [Nat.floor_le hx]
  · grind [Nat.lt_succ_floor x]

lemma integral_deriv_mul_add_const (c : 𝕜) (hab : a ≤ b) (h_int : IntervalIntegrable (deriv f) volume a b)
    (hf_diff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t) :
    ∫ t in a..b, (t + c) * deriv f t = (b + c) * f b - (a + c) * f a - ∫ t in a..b, f t := by
  rw [← Set.uIcc_of_le hab] at hf_diff
  have : ∀ t ∈ [[a, b]], HasDerivAt (fun (t : ℝ) ↦ t + c) 1 t := by
    intro t ht
    simp only [hasDerivAt_add_const_iff]
    convert! ContinuousLinearMap.hasDerivAt (RCLike.ofRealCLM (K := 𝕜)) using 1
    simp
  replace hf_diff := fun t ht ↦ (hf_diff t ht).hasDerivAt
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul this hf_diff (by simp) h_int]
  simp

lemma intervalIntegrable_deriv_mul_B1 (ha : 0 ≤ a) (hab : a ≤ b) (h_cont : ContinuousOn (deriv f) [[a, b]]) :
    IntervalIntegrable (fun t ↦ deriv f t * B1 t) volume a b := by
  refine IntervalIntegrable.continuousOn_mul ?_ h_cont
  rw [intervalIntegrable_iff']
  apply MeasureTheory.Measure.integrableOn_of_bounded (by simp) (by fun_prop) (M := 1 / 2)
  filter_upwards [self_mem_ae_restrict (by measurability)] with x hx
  rw [Set.uIcc_of_le hab, Set.mem_Icc] at hx
  norm_cast
  exact abs_B1_le_half (by linarith)

lemma integral_deriv_mul_floor_add_one (ha : 0 ≤ a) (hab : a ≤ b)
    (hf_diff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t) (h_cont : ContinuousOn (deriv f) [[a, b]]) :
    ∫ t in a..b, deriv f t * (⌊t⌋₊ + 1) = (b + 1 / 2) * f b - (a + 1 / 2) * f a - (∫ t in a..b, f t) - ∫ t in a..b, deriv f t * B1 t := by
  calc
  _ = ∫ t in a..b, (deriv f t * (t + 1 / 2) -deriv f t * B1 t) := by
    congr
    ext
    simp only [B1]
    push_cast
    ring
  _ = (∫ t in a..b, deriv f t * (t + 1 / 2)) - ∫ t in a..b, deriv f t * B1 t := by
    exact intervalIntegral.integral_sub (ContinuousOn.intervalIntegrable (by fun_prop)) (intervalIntegrable_deriv_mul_B1 ha hab h_cont)
  _ = _ := by
    conv => lhs; arg 1; arg 1; ext; rw [mul_comm]
    rw [integral_deriv_mul_add_const _ hab h_cont.intervalIntegrable hf_diff]

theorem sum_eq_integral_add_integral_deriv (ha : 0 ≤ a) (hab : a ≤ b)
    (hf_diff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t)
    (h_cont : ContinuousOn (deriv f) [[a, b]]) :
    ∑ k ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, f k =
      f a * B1 a - f b * B1 b + (∫ t in a..b, f t) + ∫ t in a..b, deriv f t * B1 t  := by
  have := sum_mul_eq_sub_sub_integral_mul (fun _ ↦ 1) ha hab hf_diff (Set.uIcc_of_le hab ▸ h_cont).integrableOn_Icc
  simp only [mul_one, sum_const, Nat.card_Icc, tsub_zero, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one] at this
  rw [this, ← intervalIntegral.integral_of_le hab]
  rw [integral_deriv_mul_floor_add_one ha hab hf_diff h_cont]
  unfold B1
  push_cast
  ring



end EulerMaclaurin

theorem Filter.EventuallyEq.iff_eventually {α : Type _} {β : Type _} {l : Filter α} {f g : α → β} : f =ᶠ[l] g ↔ ∀ᶠ (x : α) in l, f x = g x := by rfl


namespace Real

open Filter Asymptotics

theorem inv_log_eq_o_one : (fun x ↦ 1 / log x) =o[atTop] (fun _ ↦ (1:ℝ)) := by
    rw [isLittleO_one_iff]
    convert tendsto_log_atTop.inv_tendsto_atTop using 1
    ext; simp

theorem one_eq_o_log_log : (fun _ ↦ (1:ℝ)) =o[atTop] (fun x ↦ log (log x)) := by
    simp only [isLittleO_one_left_iff, norm_eq_abs]
    exact tendsto_abs_atTop_atTop.comp (tendsto_log_atTop.comp tendsto_log_atTop)

end Real

section Issue1584
open MeasureTheory Set Filter Topology

/-- The integrand `log v * exp (-v)` is integrable on `Ioi 0`. -/
private lemma integrableOn_log_mul_exp_neg :
    IntegrableOn (fun v : ℝ => Real.log v * Real.exp (-v)) (Ioi 0) := by
  rw [← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ), integrableOn_union]
  constructor
  · -- On `Ioc 0 1`: dominate by `|log v|`, which is integrable.
    have hlog : IntegrableOn (fun v : ℝ => Real.log v) (Ioc 0 1) volume := by
      have := (intervalIntegral.intervalIntegrable_log' (a := 0) (b := 1))
      rwa [intervalIntegrable_iff_integrableOn_Ioc_of_le (zero_le_one' ℝ)] at this
    apply Integrable.mono' hlog.norm
    · apply (Measurable.aestronglyMeasurable ?_)
      exact (Real.measurable_log.mul (Real.measurable_exp.comp measurable_neg))
    · filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with v hv
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      have h1 : |Real.exp (-v)| = Real.exp (-v) := abs_of_pos (Real.exp_pos _)
      have h2 : Real.exp (-v) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hv.1])
      rw [h1]
      nlinarith [abs_nonneg (Real.log v), Real.exp_pos (-v)]
  · -- On `Ioi 1`: dominate by `2 * exp (-v/2)`, integrable.
    have hexp : IntegrableOn (fun v : ℝ => (2 : ℝ) * Real.exp ((-1/2) * v)) (Ioi 1) volume := by
      exact (integrableOn_exp_mul_Ioi (by norm_num : (-1/2 : ℝ) < 0) 1).const_mul 2
    apply Integrable.mono' hexp
    · apply (Measurable.aestronglyMeasurable ?_)
      exact (Real.measurable_log.mul (Real.measurable_exp.comp measurable_neg))
    · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with v hv
      have hv1 : (1 : ℝ) ≤ v := le_of_lt hv
      have hvpos : (0 : ℝ) < v := by linarith
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      have hlogabs : |Real.log v| = Real.log v :=
        abs_of_nonneg (Real.log_nonneg hv1)
      have hexpabs : |Real.exp (-v)| = Real.exp (-v) := abs_of_pos (Real.exp_pos _)
      rw [hlogabs, hexpabs]
      -- `log v ≤ v`
      have hlogv : Real.log v ≤ v := (Real.log_le_sub_one_of_pos hvpos).trans (by linarith)
      -- `v ≤ 2 * exp (v/2)`
      have hvexp : v ≤ 2 * Real.exp (v/2) := by
        have := Real.add_one_le_exp (v/2)
        nlinarith [Real.exp_pos (v/2)]
      -- combine: log v * exp(-v) ≤ v * exp(-v) ≤ 2 exp(v/2) exp(-v) = 2 exp(-v/2)
      have hstep : Real.log v * Real.exp (-v) ≤ 2 * Real.exp (v/2) * Real.exp (-v) := by
        apply mul_le_mul_of_nonneg_right (hlogv.trans hvexp) (le_of_lt (Real.exp_pos _))
      have heq : 2 * Real.exp (v/2) * Real.exp (-v) = 2 * Real.exp ((-1/2) * v) := by
        rw [mul_assoc, ← Real.exp_add]
        ring_nf
      rw [heq] at hstep
      exact hstep

/-- Helper: `∫_0^∞ log t · e^{-t} dt = Γ'(1)` (real). -/
private lemma integral_log_mul_exp_neg_eq_deriv_Gamma :
    ∫ t in Ioi (0:ℝ), Real.log t * Real.exp (-t) = deriv Real.Gamma 1 := by
  set I : ℝ := ∫ t in Ioi (0:ℝ), Real.log t * Real.exp (-t) with hI
  -- Step 1: derivative of GammaIntegral at 1.
  have h1 := Complex.hasDerivAt_GammaIntegral (s := (1 : ℂ)) (by norm_num)
  -- Step 2: simplify the integrand to `↑(log t * exp (-t))` and pull out `ofReal`.
  have hval : (∫ t : ℝ in Ioi 0, (↑t : ℂ) ^ ((1 : ℂ) - 1) * (↑(Real.log t) * ↑(Real.exp (-t))))
      = (I : ℂ) := by
    have key : ∀ t : ℝ, (↑t : ℂ) ^ ((1 : ℂ) - 1) * (↑(Real.log t) * ↑(Real.exp (-t)))
        = ((Real.log t * Real.exp (-t) : ℝ) : ℂ) := by
      intro t
      rw [sub_self, Complex.cpow_zero, one_mul, Complex.ofReal_mul]
    simp_rw [key]
    rw [integral_complex_ofReal, hI]
  rw [hval] at h1
  -- Step 3: transfer to Complex.Gamma (agrees with GammaIntegral on `{re > 0}`).
  have h2 : HasDerivAt Complex.Gamma (I : ℂ) 1 := by
    apply h1.congr_of_eventuallyEq
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (0:ℝ) < (1:ℂ).re by norm_num)] with z hz
    exact Complex.Gamma_eq_integral hz
  -- Step 4: transfer ℂ → ℝ.
  have h3 := h2.real_of_complex
  have h4 : HasDerivAt Real.Gamma I 1 := by
    have hcongr : (fun x : ℝ => (Complex.Gamma ↑x).re) = Real.Gamma := by
      funext x
      rw [Complex.Gamma_ofReal, Complex.ofReal_re]
    rw [hcongr, Complex.ofReal_re] at h3
    exact h3
  rw [← h4.deriv]

/-- Core of #1584, stated with explicit qualifiers (outside `namespace Mertens`,
where `Finset` is open and would clash with `Set.Ioi`). -/
private theorem mul_integ_log_log_eq_aux (s : ℝ) (hs : 1 < s) :
    (s - 1) * ∫ x in Ioi (1:ℝ), Real.log (Real.log x) * x ^ (-s) =
      - Real.log (s - 1) + deriv Real.Gamma 1 := by
  have hs0 : 0 < s - 1 := by linarith
  set f : ℝ → ℝ := fun x => (s - 1) * Real.log x with hf_def
  set f' : ℝ → ℝ := fun x => (s - 1) / x with hf'_def
  set g : ℝ → ℝ := fun u => (Real.log u - Real.log (s - 1)) * Real.exp (-u) with hg_def
  -- f 1 = 0
  have hf1 : f 1 = 0 := by simp [hf_def]
  -- ContinuousOn f (Ici 1)
  have hf_cont : ContinuousOn f (Ici 1) := by
    apply ContinuousOn.mul continuousOn_const
    apply Real.continuousOn_log.mono
    intro x hx
    simp only [mem_Ici] at hx
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    linarith
  -- Tendsto f atTop atTop
  have hft : Tendsto f atTop atTop := by
    apply Filter.Tendsto.const_mul_atTop hs0
    exact Real.tendsto_log_atTop
  -- HasDerivWithinAt f (f' x) (Ioi x) x for x ∈ Ioi 1
  have hff' : ∀ x ∈ Ioi (1:ℝ), HasDerivWithinAt f (f' x) (Ioi x) x := by
    intro x hx
    simp only [mem_Ioi] at hx
    have hxne : x ≠ 0 := by linarith
    have := (Real.hasDerivAt_log hxne).const_mul (s - 1)
    have h2 : HasDerivAt f ((s - 1) * x⁻¹) x := this
    have : (s - 1) * x⁻¹ = f' x := by rw [hf'_def]; field_simp
    rw [this] at h2
    exact h2.hasDerivWithinAt
  -- image facts: f strictly mono on Ici 1
  have hmono : StrictMonoOn f (Ici 1) := by
    intro a ha b hb hab
    simp only [mem_Ici] at ha hb
    apply mul_lt_mul_of_pos_left _ hs0
    exact Real.log_lt_log (by linarith) hab
  have himg_Ioi : f '' Ioi 1 = Ioi 0 := by
    ext y
    simp only [Set.mem_image, mem_Ioi]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have : 0 < Real.log x := Real.log_pos hx
      positivity
    · intro hy
      refine ⟨Real.exp (y / (s - 1)), ?_, ?_⟩
      · exact Real.one_lt_exp_iff.mpr (div_pos hy hs0)
      · rw [hf_def]
        simp only [Real.log_exp]
        field_simp
  have himg_Ici : f '' Ici 1 = Ici 0 := by
    ext y
    simp only [Set.mem_image, mem_Ici]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have : 0 ≤ Real.log x := Real.log_nonneg hx
      rw [hf_def]; positivity
    · intro hy
      refine ⟨Real.exp (y / (s - 1)), ?_, ?_⟩
      · exact Real.one_le_exp_iff.mpr (div_nonneg hy hs0.le)
      · rw [hf_def]
        simp only [Real.log_exp]
        field_simp
  -- ContinuousOn g (f '' Ioi 1) = ContinuousOn g (Ioi 0)
  have hg_cont : ContinuousOn g (f '' Ioi 1) := by
    rw [himg_Ioi]
    apply ContinuousOn.mul
    · apply ContinuousOn.sub _ continuousOn_const
      apply Real.continuousOn_log.mono
      intro u hu
      simp only [mem_Ioi] at hu
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      linarith
    · exact (Real.continuous_exp.comp continuous_neg).continuousOn
  -- IntegrableOn g (f '' Ici 1) = IntegrableOn g (Ici 0)
  have hg1 : IntegrableOn g (f '' Ici 1) := by
    rw [himg_Ici, integrableOn_Ici_iff_integrableOn_Ioi]
    have e1 : IntegrableOn (fun u => Real.log u * Real.exp (-u)) (Ioi 0) :=
      integrableOn_log_mul_exp_neg
    have e2 : IntegrableOn (fun u => Real.log (s - 1) * Real.exp (-u)) (Ioi 0) :=
      (integrableOn_exp_neg_Ioi 0).const_mul _
    have : g = fun u => Real.log u * Real.exp (-u) - Real.log (s - 1) * Real.exp (-u) := by
      funext u; rw [hg_def]; ring
    rw [this]
    exact e1.sub e2
  -- IntegrableOn (fun x => (g ∘ f) x * f' x) (Ici 1)
  have hg2 : IntegrableOn (fun x => (g ∘ f) x * f' x) (Ici 1) := by
    -- HasDerivWithinAt f (f' x) (Ici 1) x for x ∈ Ici 1.
    have hff'_Ici : ∀ x ∈ Ici (1:ℝ), HasDerivWithinAt f (f' x) (Ici 1) x := by
      intro x hx
      simp only [mem_Ici] at hx
      have hxne : x ≠ 0 := by linarith
      have hd : HasDerivAt f ((s - 1) * x⁻¹) x := (Real.hasDerivAt_log hxne).const_mul (s - 1)
      have heq : (s - 1) * x⁻¹ = f' x := by rw [hf'_def]; field_simp
      rw [heq] at hd
      exact hd.hasDerivWithinAt
    -- f injective on Ici 1.
    have hinj : InjOn f (Ici 1) := hmono.injOn
    -- transfer hg1 through the integrability change of variables.
    have hiff := integrableOn_image_iff_integrableOn_abs_deriv_smul
      (s := Ici (1:ℝ)) (f := f) (f' := f') measurableSet_Ici hff'_Ici hinj g
    rw [hiff] at hg1
    -- relate to our integrand on Ici 1.
    apply hg1.congr
    filter_upwards [self_mem_ae_restrict measurableSet_Ici] with x hx
    simp only [mem_Ici] at hx
    have hxpos : (0:ℝ) < x := by linarith
    have hf'pos : 0 < f' x := by rw [hf'_def]; positivity
    simp only [smul_eq_mul, Function.comp, abs_of_pos hf'pos]
    ring
  -- Apply change of variables.
  have hcov := integral_comp_mul_deriv_Ioi hf_cont hft hff' hg_cont hg1 hg2
  rw [hf1] at hcov
  -- RHS: ∫ u in Ioi 0, g u = deriv Gamma 1 - log (s-1)
  have hrhs : ∫ u in Ioi (0:ℝ), g u = deriv Real.Gamma 1 - Real.log (s - 1) := by
    have e1 : IntegrableOn (fun u => Real.log u * Real.exp (-u)) (Ioi 0) :=
      integrableOn_log_mul_exp_neg
    have e2 : IntegrableOn (fun u => Real.log (s - 1) * Real.exp (-u)) (Ioi 0) :=
      (integrableOn_exp_neg_Ioi 0).const_mul _
    have hsplit : (fun u => g u)
        = fun u => Real.log u * Real.exp (-u) - Real.log (s - 1) * Real.exp (-u) := by
      funext u; rw [hg_def]; ring
    rw [show (∫ u in Ioi (0:ℝ), g u)
        = ∫ u in Ioi (0:ℝ), (Real.log u * Real.exp (-u) - Real.log (s - 1) * Real.exp (-u))
        from by rw [hsplit]]
    rw [integral_sub e1 e2, integral_log_mul_exp_neg_eq_deriv_Gamma]
    rw [integral_const_mul, integral_exp_neg_Ioi_zero, mul_one]
  -- LHS: ∫ x in Ioi 1, (g∘f) x * f' x = (s-1) * ∫ x in Ioi 1, log(log x) * x^(-s)
  have hlhs : ∫ x in Ioi (1:ℝ), (g ∘ f) x * f' x
      = (s - 1) * ∫ x in Ioi (1:ℝ), Real.log (Real.log x) * x ^ (-s) := by
    have hpt : ∀ x ∈ Ioi (1:ℝ), (g ∘ f) x * f' x
        = (s - 1) * (Real.log (Real.log x) * x ^ (-s)) := by
      intro x hx
      simp only [mem_Ioi] at hx
      have hxpos : (0:ℝ) < x := by linarith
      have hlogpos : 0 < Real.log x := Real.log_pos hx
      have hlogne : Real.log x ≠ 0 := ne_of_gt hlogpos
      have hs1ne : s - 1 ≠ 0 := ne_of_gt hs0
      simp only [Function.comp, hf_def, hg_def, hf'_def]
      -- log ((s-1) * log x) - log (s-1) = log (log x)
      rw [Real.log_mul hs1ne hlogne]
      -- exp (-((s-1) * log x)) = x ^ (-(s-1))
      have hexp : Real.exp (-((s - 1) * Real.log x)) = x ^ (-(s - 1)) := by
        rw [Real.rpow_def_of_pos hxpos]
        ring_nf
      rw [hexp]
      -- x ^ (-(s-1)) * ((s-1)/x) = (s-1) * x^(-s)
      have hx1 : x ^ (-(s - 1)) * ((s - 1) / x) = (s - 1) * x ^ (-s) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one x]
        rw [show x ^ (-(s - 1)) * ((s - 1) * x ^ (-1 : ℝ))
            = (s - 1) * (x ^ (-(s - 1)) * x ^ (-1 : ℝ)) by ring]
        rw [← Real.rpow_add hxpos]
        ring_nf
      rw [show (Real.log (s - 1) + Real.log (Real.log x) - Real.log (s - 1))
          = Real.log (Real.log x) by ring]
      linear_combination Real.log (Real.log x) * hx1
    rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_const_mul]
  rw [hlhs, hrhs] at hcov
  rw [hcov]
  ring

end Issue1584

namespace TernaryGoldbach.PNTMertens

open Real Finset Filter Asymptotics Topology
open ArithmeticFunction hiding log

lemma sum_Ioc_one_eq_sum_Ioc_zero {f : ℕ → ℝ} {x : ℕ} (hx : 1 ≤ x) (hf : f 1 = 0) :
    ∑ n ∈ Ioc 1 x, f n = ∑ n ∈ Ioc 0 x, f n := by
  rw [(by rfl : Ioc 0 x = Icc 1 x), ← add_sum_Ioc_eq_sum_Icc hx]
  simpa

theorem sum_log_eq {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Ioc 0 ⌊ x ⌋₊, log n =
      x * log x - (x - ⌊x⌋₊ - 1 / 2) * log x - x + 1 + ∫ t in 1..x, (t - ⌊t⌋₊ - 1 / 2) / t := by
  rw [← sum_Ioc_one_eq_sum_Ioc_zero (Nat.le_floor (by grind)) (by simp)]
  have : 1 = ⌊(1 : ℝ)⌋₊ := by simp
  nth_rw 1 [this]
  rw [sum_eq_integral_add_integral_deriv (by norm_num) hx (fun _ _ ↦ (by fun_prop (disch := grind)))]
  · simp only [log_one, B1, Nat.floor_one, Nat.cast_one, sub_self, zero_sub,
    RCLike.ofReal_real_eq_id, id_eq, mul_neg, zero_mul, neg_zero, integral_log, mul_zero, sub_zero,
    deriv_log']
    ring_nf
    congr
    ext
    ring
  · simp only [deriv_log', Set.uIcc_of_le hx]
    fun_prop (disch := grind)

theorem sum_log_le {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Ioc 0 ⌊ x ⌋₊, log n ≤ x * log x := by
  calc
  _ ≤ ∑ n ∈ Ioc 0 ⌊ x ⌋₊, log x := by
    refine sum_le_sum fun n hn ↦ ?_
    simp only [mem_Ioc] at hn
    exact log_le_log (by exact_mod_cast hn.1) (Nat.le_floor_iff (by linarith)|>.mp hn.2)
  _ = ⌊x⌋₊ * log x := by simp
  _ ≤ _ := by
    gcongr
    · exact log_nonneg hx
    · exact Nat.floor_le (by linarith)


lemma integral_log_le {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∫ t in a..b, log t ≤ log b * (b - a) := by
  apply le_of_abs_le
  have : ∀ t ∈ Set.uIoc a b, ‖log t‖ ≤ log b := by
    intro t ht
    rw [Set.uIoc_of_le hab, Set.mem_Ioc] at ht
    rw [norm_of_nonneg <| log_nonneg (by linarith)]
    gcongr <;> linarith
  grw [← norm_eq_abs, intervalIntegral.norm_integral_le_of_norm_le_const this,
    abs_of_nonneg (by linarith)]

theorem sum_log_ge {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Ioc 0 ⌊ x ⌋₊, log n ≥ x * log x - 2 * x := by
  have one_le_floor : 1 ≤ ⌊x⌋₊ := by simpa
  calc
  _ = ∑ n ∈ Icc 1 ⌊ x ⌋₊, log n := by rfl
  _ = ∑ n ∈ Ico (1 + 1) (⌊ x ⌋₊ + 1), log n := by
    rw [← add_sum_Ioc_eq_sum_Icc one_le_floor]
    simp
    rfl
  _ = ∑ n ∈ Ico 1 ⌊ x ⌋₊, log ((n + 1 : ℕ)) := by
    rw [← Finset.sum_Ico_add']
  _ ≥ ∫ t in 1..⌊x⌋₊, log t := by
    convert MonotoneOn.integral_le_sum_Ico one_le_floor ?_|>.ge
    · norm_cast
    · exact StrictMonoOn.monotoneOn (strictMonoOn_log.mono fun y hy ↦ (by simp_all; linarith))
  _ = (∫ t in 1..x, log t) - ∫ t in ⌊x⌋₊..x, log t := by
    nth_rw 3 [intervalIntegral.integral_symm]
    rw [sub_neg_eq_add, intervalIntegral.integral_add_adjacent_intervals] <;> exact intervalIntegral.intervalIntegrable_log'
  _ ≥ (∫ t in 1..x, log t) - log x := by
    gcongr
    grw [integral_log_le (by simpa) (Nat.floor_le (by linarith))]
    nth_rw 2 [← mul_one (log x)]
    gcongr
    · exact log_nonneg hx
    · linarith [Nat.lt_floor_add_one x]
  _ ≥ x * log x - x - log x := by simp only [integral_log, log_one, mul_zero, sub_zero, ge_iff_le,
    tsub_le_iff_right, sub_add_cancel, le_add_iff_nonneg_right, zero_le_one]
  _ ≥ _ := by linarith [log_le_self (by linarith : 0 ≤ x)]

theorem sum_log_eq_log_factorial (x : ℝ) :
    ∑ n ∈ Ioc 0 ⌊ x ⌋₊, log n = log (Nat.floor x).factorial := by
    rw [←prod_Ico_id_eq_factorial, ←log_prod, prod_natCast]
    · congr
    intro x hx
    simp at hx ⊢; grind

theorem sum_log_eq_sum_mangoldt {x : ℝ} :
    ∑ n ∈ Ioc 0 ⌊x⌋₊, log n = ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * ⌊x / d⌋₊ := by
  have : ∀ n : ℕ, log n = (Λ * zeta) n := by simp [vonMangoldt_mul_zeta]
  simp_rw [this, sum_Ioc_mul_zeta_eq_sum, ← Nat.floor_div_natCast]

noncomputable abbrev E₁Λ (x : ℝ) : ℝ := ∑ d ∈ Ioc 0 ⌊ x ⌋₊, (Λ d) / d - log x

theorem sum_mangoldt_div_eq (x : ℝ) : ∑ d ∈ Ioc 0 ⌊ x ⌋₊, (Λ d) / d = log x + E₁Λ x := by
    grind

theorem E₁Λ.ge {x : ℝ} (hx : 1 ≤ x) :
    E₁Λ x  ≥ -2 := by
  unfold E₁Λ
  suffices x * ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d / d  ≥ x * (log x - 2) by
    linarith [le_of_mul_le_mul_left this (by linarith)]
  calc
  _ = ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * (x / d) := by
    rw [Finset.mul_sum]
    ring_nf
  _ ≥ ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * ⌊x / d⌋₊ := by
    gcongr
    exact Nat.floor_le <| div_nonneg (by linarith) (by linarith)
  _ ≥ x * log x - 2 * x :=
    sum_log_eq_sum_mangoldt ▸ sum_log_ge hx
  _ = _ := by ring



theorem E₁Λ.le {x : ℝ} (hx : 1 ≤ x) :
    E₁Λ x ≤ log 4 + 4 := by
  unfold E₁Λ
  suffices x * ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d / d ≤ x * (log x + log 4 + 4) by
    linarith [le_of_mul_le_mul_left this (by linarith)]
  calc
  _ = ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * (x / d) := by
    rw [Finset.mul_sum]
    ring_nf
  _ ≤ ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * (⌊x / d⌋₊ + 1) := by
    gcongr
    exact Nat.lt_floor_add_one _|>.le
  _ = (∑ d ∈ Ioc 0 ⌊x⌋₊, log d) + ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d := by
    simp_rw [mul_add, mul_one]
    rw [Finset.sum_add_distrib, sum_log_eq_sum_mangoldt]
  _ ≤ x * log x + (log 4 + 4) * x := by
    gcongr
    · exact sum_log_le hx
    · exact Chebyshev.psi_le_const_mul_self (by linarith)
  _ = _ := by ring

theorem sum_mangoldt_div_eq_log {x : ℝ} (hx : 1 ≤ x) :
    |∑ d ∈ Ioc 0 ⌊ x ⌋₊, (Λ d) / d - log x| ≤ log 4 + 4 := by
  grind [E₁Λ.le hx, E₁Λ.ge hx, log_nonneg]

theorem E₁Λ.bounded' : ∃ c > 0, ∀ x ≥ 1, |E₁Λ x| ≤ c := by
  exact ⟨log 4 + 4, (by positivity), fun x hx ↦ sum_mangoldt_div_eq_log hx⟩



theorem E₁Λ.bounded : E₁Λ =O[atTop] (fun _ ↦ (1:ℝ)) := by
  simp only [isBigO_iff, norm_eq_abs, norm_one, mul_one,
    eventually_atTop]
  exact ⟨log 4 + 4, 1, fun _ hx ↦ sum_mangoldt_div_eq_log hx⟩

theorem one_eq_o_log : (fun _ ↦ (1:ℝ)) =o[atTop] (fun x ↦ log x) := by
    simp only [isLittleO_one_left_iff, norm_eq_abs]
    exact tendsto_abs_atTop_atTop.comp tendsto_log_atTop

theorem sum_mangoldt_div_eq_log' :
    (fun x ↦ ∑ d ∈ Ioc 0 ⌊ x ⌋₊, (Λ d) / d) ~[atTop] (fun x ↦ log x) := by
    apply IsLittleO.isEquivalent (IsBigO.trans_isLittleO _ one_eq_o_log)
    convert! E₁Λ.bounded using 1

noncomputable abbrev E₁p (x : ℝ) : ℝ := ∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, (log p) / p - log x

theorem sum_log_prime_div_eq (x : ℝ) : ∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, (log p) / p = log x + E₁p x := by
    grind

theorem E₁p.le_E₁Λ (x : ℝ) :
    E₁p x ≤ E₁Λ x := by
    unfold E₁p E₁Λ; rw [sum_filter]
    gcongr with p _
    split_ifs with hp
    · simp [vonMangoldt_apply_prime hp]
    have : 0 ≤ Λ p := vonMangoldt_nonneg
    positivity

theorem E₁p.le {x : ℝ} (hx : 1 ≤ x) :
    E₁p x ≤ log 4 + 4 := by
    linarith [E₁Λ.le hx, E₁p.le_E₁Λ x]

noncomputable abbrev E₁ : ℝ := ∑' p : ℕ, if p.Prime then (log p) / (p*(p-1)) else 0

lemma E₁.summand_nonneg (p : ℕ) : 0 ≤ if p.Prime then (log p) / (p*(p-1)) else 0 := by
  split_ifs with h
  · refine div_nonneg (log_natCast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) ?_)
    suffices 1 ≤ (p : ℝ) by linarith
    exact_mod_cast h.one_le
  · rfl

theorem E₁.summable : Summable (fun p : ℕ ↦ if p.Prime then (log p) / (p*(p-1)) else 0) := by
  refine (Real.summable_one_div_nat_rpow.mpr (by norm_num: 1 < (3 : ℝ) / 2)|>.const_div
    4).of_nonneg_of_le E₁.summand_nonneg fun n ↦ ?_
  split_ifs with h
  · grw [Real.log_le_rpow_div (Nat.cast_nonneg _) (by norm_num : 0 < (1 : ℝ) / 2)]
    · have denom : (n : ℝ) * ((n : ℝ) - 1) ≥ n ^ 2/ 2 := by
        rw [sq, mul_div_assoc]
        gcongr
        suffices (n : ℝ) ≥ 2 by linarith
        exact_mod_cast h.two_le
      grw [denom]
      · apply le_of_eq
        rw [← Real.rpow_natCast]
        field_simp
        rw [mul_div_assoc, ← Real.rpow_sub (mod_cast h.pos)]
        norm_num
        rw [Real.rpow_neg (Nat.cast_nonneg _)]
        field
      · exact div_pos (pow_pos (mod_cast h.pos) _) (by norm_num)
    · apply mul_nonneg (Nat.cast_nonneg _)
      suffices 1 ≤ (n : ℝ) by linarith
      exact_mod_cast h.one_le
  · positivity

private lemma antitoneOn_log_div_sq :
    AntitoneOn (fun t ↦ log (t + 2) / (t + 2) ^ 2) (Set.Ici 0) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
  · refine fun t ht ↦ ContinuousAt.continuousWithinAt ?_
    simp at ht
    have : (t + 2) ≠ 0 := by simp; linarith
    fun_prop (disch := grind)
  · refine fun t ht ↦ DifferentiableAt.differentiableWithinAt ?_
    simp at ht
    have : (t + 2) ^ 2 ≠ 0 := by simp; grind
    fun_prop (disch := grind)
  · intro t ht
    simp at ht
    rw [deriv_fun_div (by fun_prop (disch := grind)) (by fun_prop) (by simp; grind), deriv_comp_add_const, deriv_log]
    simp
    field_simp
    simp only [mul_zero, tsub_le_iff_right, zero_add]
    rw [← log_rpow (by linarith), ← log_exp 1, rpow_ofNat]
    gcongr
    nlinarith [exp_one_lt_three]

private lemma log_div_sq_nonneg :
    ∀ t ∈ Set.Ioi 0, 0 ≤ log (t + 2) / (t + 2) ^ 2 := by
  exact fun t ht ↦  div_nonneg (log_nonneg (by simp_all; linarith)) (by positivity)

private lemma log_div_sq_is_deriv :
    ∀ x ∈ Set.Ici 0, HasDerivAt (fun t ↦ (-log (t + 2) - 1) / (t + 2)) (log (x + 2) / (x + 2) ^ 2) x := by
  intro t ht
  simp at ht
  apply HasDerivAt.comp_add_const (f := (fun t ↦ (-log t - 1)/ t)) t 2
  convert! HasDerivAt.fun_div (c' := -1 / (t + 2)) (d' := (1 : ℝ)) _ _  _ using 1
  · field
  · apply HasDerivAt.sub_const
    convert! (hasDerivAt_log (by linarith : t + 2 ≠ 0)).neg using 1
    ring_nf
  · exact hasDerivAt_id _
  · linarith

private lemma tendsto_antideriv_log_div_sq :
    Tendsto (fun t ↦ (-log (t + 2) - 1) / (t + 2)) atTop (nhds 0) := by
  have : Tendsto (fun (t : ℝ) ↦ t + 2) atTop atTop := by exact tendsto_atTop_add_const_right atTop 2 tendsto_id
  apply Tendsto.comp (g := (fun t ↦ (-log t - 1) / t)) _ this
  convert! Tendsto.sub (f := (fun t ↦ -log t / t)) (a := 0) _ tendsto_inv_atTop_zero using 1
  · ring_nf
  · ring_nf
  · convert! (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 (by linarith)).neg using 1
    · ext; ring
    · simp

private lemma integrableOn_log_div_sq :
    MeasureTheory.IntegrableOn (fun t ↦ log (t + 2) / (t + 2) ^ 2) (Set.Ioi 0) := by
  exact MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' log_div_sq_is_deriv log_div_sq_nonneg tendsto_antideriv_log_div_sq

private lemma integral_log_div_sq :
    ∫ t in Set.Ioi 0, log (t + 2) / (t + 2) ^ 2 = (log 2 + 1) / 2 := by
  rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' log_div_sq_is_deriv log_div_sq_nonneg tendsto_antideriv_log_div_sq]
  ring_nf

private lemma summable_log_div_sq :
    Summable (fun (n : ℕ)↦ log (n + 3) / (n + 3) ^ 2) := by
  let g : ℝ → ℝ := (fun n ↦ log (n + 2) / (n + 2) ^ 2)
  suffices Summable (fun (n : ℕ) ↦ g n ) by
    convert! summable_nat_add_iff 1|>.mpr this using 2
    unfold g
    push_cast
    ring_nf
  exact antitoneOn_log_div_sq.summable_of_integrableOn_Ioi_zero integrableOn_log_div_sq log_div_sq_nonneg

private lemma sum_log_div_sq_le :
    ∑' (n : ℕ), log (n + 3) / (n + 3) ^2 ≤ (log 2 + 1) / 2 := by
  let g : ℝ → ℝ := (fun n ↦ log (n + 2) / (n + 2) ^ 2)
  calc
  _ = ∑' (n : ℕ), g (n + 1 : ℕ):= by
    unfold g
    congr
    push_cast
    ring_nf
  _ ≤ ∫ x in Set.Ioi 0, g x := by
    exact antitoneOn_log_div_sq.tsum_add_one_le_integral integrableOn_log_div_sq log_div_sq_nonneg
  _ = _ := by
    exact integral_log_div_sq

theorem E₁.le : E₁ ≤ (5 * log 2 + 3) / 4 := by
  unfold E₁
  calc
  _ = log 2 / 2 + ∑' (n : ℕ), if (n + 3).Prime then log (n + 3) / ((n + 3) * (n + 2)) else 0 := by
    rw [← E₁.summable.sum_add_tsum_nat_add 3, (by rfl : range 3 = {0, 1, 2})]
    simp [Nat.prime_two]
    ring_nf
  _ ≤ log 2 / 2 + ∑' (n : ℕ), (3 / 2) * (log (n + 3) / (n + 3) ^ 2) := by
    gcongr with n
    · convert! summable_nat_add_iff 3|>.mpr E₁.summable using 4
      · norm_cast
      · push_cast; ring
    · exact summable_log_div_sq.mul_left _
    · split_ifs with h
      · grw [(by linarith : (n + 2 : ℝ) ≥ 2 * (n + 3) / 3)]
        · field_simp
          rfl
        · exact log_nonneg (by grind)
      · exact mul_nonneg (by norm_num) (div_nonneg (log_nonneg (by grind)) (by positivity))
  _ = log 2 / 2 + (3 / 2) * ∑' (n : ℕ), log (n + 3) / (n + 3) ^ 2 := by
    rw [tsum_mul_left]
  _ ≤ _ := by
    grw [sum_log_div_sq_le]
    ring_nf
    rfl

theorem E₁.nonneg : E₁ ≥ 0 :=
  tsum_nonneg E₁.summand_nonneg

theorem E₁Λ.le_E₁p_add_E₁ {x : ℝ} (hx : 1 ≤ x) :
    E₁Λ x ≤ E₁p x + E₁ := by
  unfold E₁Λ E₁p
  suffices ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d / d ≤ ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p, log p / p + E₁ by linarith
  simp_rw [vonMangoldt_apply, ite_div, zero_div, ← sum_filter, Chebyshev.sum_PrimePow_eq_sum_sum _ (by linarith)]
  calc
  _ = ∑ k ∈ Icc 1 ⌊log x / log 2⌋₊, ∑ p ∈ Ioc 0 ⌊x ^ (1 / (k : ℝ))⌋₊ with Nat.Prime p, log p / (p ^ k : ℕ) := by
    refine sum_congr rfl fun k hk ↦ sum_congr rfl fun p hp ↦ ?_
    rw [Nat.Prime.pow_minFac (by simp_all) (by simp_all; linarith)]
  _ ≤ ∑ k ∈ Icc 1 ⌊log x / log 2⌋₊, ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p, log p / (p ^ k : ℕ) := by
    gcongr with k hk
    apply rpow_le_self_of_one_le hx
    simp only [mem_Icc] at hk
    exact div_le_one₀ (by norm_cast; linarith)|>.mpr (mod_cast hk.1)
  _ ≤ ∑ k ∈ Icc 1 (max 1 ⌊log x / log 2⌋₊), ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p, log p / (p ^ k : ℕ) := by
    apply sum_le_sum_of_subset_of_nonneg
    · gcongr
      exact le_max_right ..
    · exact fun _ _ _ ↦ sum_nonneg fun _ _ ↦ (by positivity)
  _ = ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p, (log p / p) + ∑ k ∈ Ioc 1 (max 1 ⌊log x / log 2⌋₊), ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p, log p / (p ^ k : ℕ) := by
    rw [← add_sum_Ioc_eq_sum_Icc (le_max_left ..)]
    simp
  _ ≤ _ := by
    gcongr
    rw [sum_comm]
    conv => lhs; arg 2; ext p; arg 2; ext k; rw [← mul_one_div, Nat.cast_pow, ← one_div_pow]
    simp_rw [← mul_sum]
    calc
    _ ≤ ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p, log p / (p * (p - 1)) := by
      gcongr with p hp
      simp only [mem_filter, mem_Ioc] at hp
      conv => rhs; rw [← mul_one_div]
      gcongr
      rw [(by rfl : Ioc 1 (max 1 ⌊log x / log 2⌋₊) = Ico 2 (max 1 ⌊log x / log 2⌋₊  + 1))]
      grw [geom_sum_Ico_le_of_lt_one (by simp)]
      · apply le_of_eq
        have : (p : ℝ) ≠ 0 := by exact_mod_cast hp.1.1.ne.symm
        field
      · simpa using inv_lt_one_of_one_lt₀ (mod_cast hp.2.one_lt)
    _ ≤ _ := by
      rw [sum_filter]
      exact E₁.summable.sum_le_tsum _ fun p hp ↦ E₁.summand_nonneg p

theorem E₁p.ge {x : ℝ} (hx : 1 ≤ x) :
    E₁p x ≥ -2 - E₁ := by
    linarith [E₁Λ.le_E₁p_add_E₁ hx, E₁Λ.ge hx]


theorem sum_log_prime_div_eq_log {x : ℝ} (hx : 1 ≤ x) :
    |∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, (log p) / p - log x| ≤ log 4 + 4 := by
    rw [abs_le']
    refine ⟨ E₁p.le hx, ?_ ⟩
    have : log 2 > 0 := by apply log_pos; norm_num
    have : log 4 = 2 * log 2 := by rw [←Real.log_rpow (by norm_num)]; norm_num
    grind [E₁p.ge hx, E₁.le]

theorem E₁p.bounded : ∃ c > 0, ∀ x ≥ 1, |E₁p x| ≤ c := by
  exact ⟨log 4 + 4, (by positivity), fun _ hx ↦ sum_log_prime_div_eq_log  hx⟩

theorem sum_log_prime_div_eq_log' : E₁p =O[atTop] (fun _ ↦ (1:ℝ)) := by
    simp only [isBigO_iff, norm_eq_abs, one_mem, CStarRing.norm_of_mem_unitary, mul_one,
      eventually_atTop, E₁p]
    exact ⟨ log 4 + 4, 1, fun _ ↦ sum_log_prime_div_eq_log ⟩

theorem sum_log_prime_div_eq_log'' : (fun x ↦ ∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, (log p) / p) ~[atTop] (fun x ↦ log x) := by
    apply IsLittleO.isEquivalent (IsBigO.trans_isLittleO _ one_eq_o_log)
    convert! sum_log_prime_div_eq_log' using 1

noncomputable abbrev γ : ℝ := (∫ t in Set.Ioi 2, E₁Λ t / (t * log t^2)) + 1 - log (log 2)

noncomputable abbrev E₂Λ (x : ℝ) : ℝ := ∑ d ∈ Ioc 0 ⌊ x ⌋₊, (Λ d) / (d * log d) - log (log x) - γ

lemma sum_Ioc_one_eq_sum_Icc_zero {f : ℕ → ℝ} {x : ℕ} (hx : 1 ≤ x) (hf1 : f 1 = 0) (hf0 : f 0 = 0) :
    ∑ n ∈ Ioc 1 x, f n = ∑ n ∈ Icc 0 x, f n := by
  rw [sum_Ioc_one_eq_sum_Ioc_zero hx hf1, ← add_sum_Ioc_eq_sum_Icc (by linarith)]
  simpa

private theorem sum_div_log_eq {x : ℝ} (hx : 2 ≤ x) (f : ℕ → ℝ) :
    ∑ n ∈ Ioc 1 ⌊ x ⌋₊, f n / log n =
      (∑ n ∈ Ioc 1 ⌊ x ⌋₊, f n) / log x + ∫ t in 2..x, (∑ n ∈ Ioc 1 ⌊ t ⌋₊, f n) / (t * log t^2) := by
  let g : ℕ → ℝ := (fun n ↦ if n < 2 then 0 else f n)
  trans ∑ n ∈ Icc 0 ⌊ x ⌋₊, (log n)⁻¹ * g n
  · rw [← sum_Ioc_one_eq_sum_Icc_zero (Nat.le_floor (by grind)) (by simp) (by simp)]
    refine sum_congr rfl fun n hn ↦ ?_
    have : ¬(n ≤ 1) := by simp_all
    simp [g, this]
    field
  rw [sum_mul_eq_sub_integral_mul₁ g (f := (fun n ↦ (log n)⁻¹)) (by simp [g]) (by simp [g])]
  · rw [intervalIntegral.integral_of_le hx, mul_comm, ← div_eq_mul_inv, ← sub_neg_eq_add]
    simp_rw [deriv_inv_log]
    congr 1
    · rw [← sum_Ioc_one_eq_sum_Icc_zero (Nat.le_floor (by grind)) (by simp [g]) (by simp [g])]
      congr 1
      refine sum_congr rfl fun n hn ↦ ?_
      simp only [mem_Ioc] at hn
      have : ¬(n ≤ 1) := by linarith
      simp [g, this]
    · rw [← MeasureTheory.integral_neg]
      refine  MeasureTheory.setIntegral_congr_fun (by measurability) fun t ht ↦ ?_
      simp only [Set.mem_Ioc] at ht
      rw [← sum_Ioc_one_eq_sum_Icc_zero (Nat.le_floor (by grind)) (by simp [g]) (by simp [g])]
      field_simp
      congr 2
      refine sum_congr rfl fun n hn ↦ ?_
      simp only [mem_Ioc] at hn
      have : ¬(n ≤ 1) := by linarith
      simp [g, this]
  · intro t ht
    simp only [Set.mem_Icc] at ht
    have : log t ≠ 0 := by simp; grind
    fun_prop (disch := grind)
  · refine ContinuousOn.integrableOn_Icc fun t ht ↦ ContinuousAt.continuousWithinAt ?_
    simp only [Set.mem_Icc] at ht
    conv => arg 1; ext x; rw [deriv_inv_log]
    have : log t ^2 ≠ 0 := by simp; grind
    fun_prop (disch := grind)

theorem integrable_const_div_mul_log_sq {x : ℝ} (c : ℝ) (hx : 2 ≤ x) :
    MeasureTheory.IntegrableOn (fun x ↦ c / (x * log x ^ 2)) (Set.Ioi x) MeasureTheory.volume := by
  conv => arg 1; ext t; rw [← mul_one_div]
  apply MeasureTheory.Integrable.const_mul
  refine MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' ?_ ?_ tendsto_log_atTop.inv_tendsto_atTop.neg
  · intro t ht
    simp only [Set.mem_Ici] at ht
    have : log t ≠ 0 := by simp; grind
    have : DifferentiableAt ℝ (fun t ↦ -(log t)⁻¹) t := by
      fun_prop (disch := grind)
    convert! this.hasDerivAt using 1
    simp [deriv_inv_log]
    field
  · intro t ht
    simp only [Set.mem_Ioi] at ht
    exact one_div_nonneg.mpr <| mul_nonneg (by linarith) (sq_nonneg _)

attribute [fun_prop] measurable_from_top

theorem integrable_E₁Λ_div_mul_log_sq {x : ℝ} (hx : 2 ≤ x) :
    MeasureTheory.IntegrableOn (fun x ↦ E₁Λ x / (x * log x ^ 2)) (Set.Ioi x) MeasureTheory.volume := by
  obtain ⟨c, hc1, hc2⟩ := E₁Λ.bounded'
  apply MeasureTheory.Integrable.mono (integrable_const_div_mul_log_sq c hx)
  · exact Measurable.aestronglyMeasurable (by fun_prop)
  · filter_upwards [MeasureTheory.ae_restrict_mem (by measurability)] with t ht
    simp only [Set.mem_Ioi] at ht
    simp only [norm_div, norm_eq_abs, norm_mul, norm_pow, sq_abs, abs_of_pos hc1]
    gcongr
    exact hc2 t (by linarith)

private theorem integrable_E₁p_div_mul_log_sq {x : ℝ} (hx : 2 ≤ x) :
    MeasureTheory.IntegrableOn (fun x ↦ E₁p x / (x * log x ^ 2)) (Set.Ioi x) MeasureTheory.volume := by
  obtain ⟨c, hc1, hc2⟩ := E₁p.bounded
  apply MeasureTheory.Integrable.mono (integrable_const_div_mul_log_sq c hx)
  · exact Measurable.aestronglyMeasurable (by fun_prop)
  · filter_upwards [MeasureTheory.ae_restrict_mem (by measurability)] with t ht
    simp only [Set.mem_Ioi] at ht
    simp only [norm_div, norm_eq_abs, norm_mul, norm_pow, sq_abs, abs_of_pos hc1]
    gcongr
    exact hc2 t (by linarith)

lemma deriv_log_log {x : ℝ} (hx : 1 < x) :
    deriv (fun t ↦ log (log t)) x = 1 / (x * log x) := by
  rw [deriv.log (differentiableAt_log (by linarith)) (by simp; grind), deriv_log]
  field

lemma integral_one_div_mul_log {x : ℝ} (hx : 2 ≤ x) :
    ∫ t in 2..x, 1 / (t * log t) = log (log x) - log (log 2) := by
  rw [← intervalIntegral.integral_deriv_eq_sub (f := fun t ↦ log (log t))]
  · refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [deriv_log_log]
    rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
    linarith
  · intro t ht
    rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
    have : log t ≠ 0 := by simp; grind
    fun_prop (disch := grind)
  · refine ContinuousOn.intervalIntegrable ?_
    apply ContinuousOn.congr (f := (fun t ↦ 1 / (t * log t)))
    · refine fun t ht ↦ ContinuousAt.continuousWithinAt ?_
      rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
      have : log t ≠ 0 := by simp; grind
      fun_prop (disch := grind)
    · intro t ht
      rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
      exact deriv_log_log (by linarith)

lemma intervalIntegrable_one_div_mul_log {x : ℝ} (hx : 2 ≤ x) :
    IntervalIntegrable (fun t ↦ 1 / (t * log t)) MeasureTheory.volume 2 x := by
  refine ContinuousOn.intervalIntegrable fun t ht ↦ ContinuousAt.continuousWithinAt ?_
  rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
  have : log t ≠ 0 := by simp; grind
  fun_prop (disch := grind)

theorem E₂Λ.eq {x : ℝ} (hx : 2 ≤ x) :
    E₂Λ x = E₁Λ x / log x - ∫ t in Set.Ioi x, E₁Λ t / (t * log t^2) := by
  unfold E₂Λ
  rw [← sum_Ioc_one_eq_sum_Ioc_zero (Nat.le_floor (by grind)) (by simp)]
  conv => lhs; arg 1; arg 1; arg 2; ext n; rw [(by field : Λ n / (n * log n) = (Λ n / n) / log n)]
  rw [sum_div_log_eq hx]
  rw [sum_Ioc_one_eq_sum_Ioc_zero (Nat.le_floor (by grind)) (by simp), sum_mangoldt_div_eq]
  have : ∫ t in 2..x, (∑ n ∈ Ioc 1 ⌊t⌋₊, Λ n / n) / (t * log t ^ 2) = ∫ t in 2..x, (1 / (t * log t) + E₁Λ t / (t * log t ^ 2)) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
    rw [sum_Ioc_one_eq_sum_Ioc_zero (Nat.le_floor (by grind)) (by simp), sum_mangoldt_div_eq]
    field
  rw [this, intervalIntegral.integral_add]
  · rw [integral_one_div_mul_log hx, add_div, div_self (by simp; grind)]
    unfold γ
    calc
    _ = E₁Λ x / log x + (∫ (x : ℝ) in 2..x, E₁Λ x / (x * log x ^ 2)) -
      ((∫ (t : ℝ) in Set.Ioi 2, E₁Λ t / (t * log t ^ 2))) := by ring
    _ = _ := by
      rw [← intervalIntegral.integral_interval_add_Ioi (integrable_E₁Λ_div_mul_log_sq (by rfl)) (integrable_E₁Λ_div_mul_log_sq hx)]
      ring
  · exact intervalIntegrable_one_div_mul_log hx
  · rw [intervalIntegrable_iff, Set.uIoc_of_le hx]
    exact integrable_E₁Λ_div_mul_log_sq (x := 2) (by rfl)|>.mono (by grind) (by rfl)

theorem integ_div_mul_log_sq {x : ℝ} (c : ℝ) (hx : 2 ≤ x) :
    ∫ t in Set.Ioi x, c / (t * log t^2) = c / log x := by
    convert! MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' (m := 0) (f := fun x ↦ - c / log x) ?_
      (integrable_const_div_mul_log_sq c hx) ?_ using 1
    · grind
    · intro t ht; simp at ht
      convert! HasDerivAt.fun_div (hasDerivAt_const _ (-c)) (hasDerivAt_log (by linarith)) ?_ using 1
      · grind
      simp; grind
    convert! tendsto_log_atTop.inv_tendsto_atTop.const_mul (-c) using 1
    simp

theorem E₂Λ.abs_le {x : ℝ} (hx : 2 ≤ x) :
    |E₂Λ x| ≤ (log 4 + 6) / log x := by
    have : 0 < log x := by apply log_pos; linarith
    rw [E₂Λ.eq hx, abs_le']
    constructor
    · grw [E₁Λ.le (by linarith)]
      have : ∫ t in Set.Ioi x, E₁Λ t / (t * log t^2) ≥ - 2 / log x := calc
        _ ≥ ∫ t in Set.Ioi x, (-2) / (t * log t^2) := by
          apply MeasureTheory.setIntegral_mono_on (integrable_const_div_mul_log_sq (-2) hx)
            (integrable_E₁Λ_div_mul_log_sq hx) (by measurability)
          intro y hy; simp at hy
          have : 1 < y := by linarith
          have : 0 < log y := log_pos this
          gcongr; exact E₁Λ.ge (by linarith)
        _ = _ := integ_div_mul_log_sq (-2) hx
      grw [this]
      grind
    grw [E₁Λ.ge (by linarith)]
    have : ∫ t in Set.Ioi x, E₁Λ t / (t * log t^2) ≤ (log 4 + 4) / log x := calc
        _ ≤ ∫ t in Set.Ioi x, (log 4 + 4) / (t * log t^2) := by
          apply MeasureTheory.setIntegral_mono_on (integrable_E₁Λ_div_mul_log_sq hx)
            (integrable_const_div_mul_log_sq (log 4 + 4) hx) (by measurability)
          intro y hy; simp at hy
          have : 1 < y := by linarith
          have : 0 < log y := log_pos this
          gcongr; exact E₁Λ.le (by linarith)
        _ = _ := integ_div_mul_log_sq (log 4 + 4) hx
    grw [this]
    grind


theorem E₂Λ.bound : E₂Λ =O[atTop] (fun x ↦ 1 / log x) := by
    simp only [one_div, isBigO_iff, norm_eq_abs, norm_inv, eventually_atTop]
    use log 4 + 6, 2
    intro x hx
    convert E₂Λ.abs_le hx using 1
    have : 0 < log x := by apply log_pos; linarith
    grind [abs_of_pos this]

theorem E₂Λ.bound' : E₂Λ =o[atTop] (fun _ ↦ (1:ℝ)) := E₂Λ.bound.trans_isLittleO inv_log_eq_o_one

theorem log_zeta_eq_sum (s : ℝ) (hs : 1 < s) :
    log (riemannZeta (s:ℂ)).re = ∑' n, Λ n / (n^s * log n) := by
  have hsc : (1 : ℝ) < ((s : ℂ)).re := by simpa using hs
  -- (II) Euler log product
  have hep := riemannZeta_eulerProduct_exp_log (s := (s : ℂ)) hsc
  set S : ℂ := ∑' p : Nat.Primes, -Complex.log (1 - (p : ℂ) ^ (-(s : ℂ))) with hS
  -- bridge: prime cpow equals real rpow
  have hcpow : ∀ p : Nat.Primes, (p : ℂ) ^ (-(s : ℂ)) = (((p : ℝ) ^ (-s) : ℝ) : ℂ) := by
    intro p
    rw [Complex.ofReal_cpow (by positivity)]
    push_cast; ring_nf
  -- the real value of each prime term
  set z : Nat.Primes → ℝ := fun p => (p : ℝ) ^ (-s) with hz
  -- z p ∈ (0,1)
  have hz_pos : ∀ p : Nat.Primes, 0 < z p := fun p => by
    have : (0 : ℝ) < (p : ℝ) := by exact_mod_cast p.prop.pos
    positivity
  have hz_lt_one : ∀ p : Nat.Primes, z p < 1 := by
    intro p
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast p.prop.one_lt
    change (p : ℝ) ^ (-s) < 1
    rw [Real.rpow_neg (by positivity), inv_lt_one_iff₀]
    right
    exact (Real.one_lt_rpow_iff_of_pos (by positivity)).mpr (Or.inl ⟨hp1, by linarith⟩)
  -- each summand is the ofReal of a real number
  have hterm : ∀ p : Nat.Primes,
      -Complex.log (1 - (p : ℂ) ^ (-(s : ℂ))) = ((-Real.log (1 - z p) : ℝ) : ℂ) := by
    intro p
    rw [hcpow p]
    have h1z : (0 : ℝ) < 1 - z p := by have := hz_lt_one p; linarith
    rw [show (1 : ℂ) - ((z p : ℝ) : ℂ) = (((1 - z p : ℝ)) : ℂ) by push_cast; ring]
    rw [← Complex.ofReal_log h1z.le]
    push_cast; ring
  -- (III) S is real: S = (Sr : ℂ) with Sr the real sum
  set Sr : ℝ := ∑' p : Nat.Primes, -Real.log (1 - z p) with hSr
  have hSeq : S = (Sr : ℂ) := by
    rw [hS, hSr, Complex.ofReal_tsum]
    exact tsum_congr hterm
  have hSim : S.im = 0 := by rw [hSeq]; exact Complex.ofReal_im _
  have hSre : S.re = Sr := by rw [hSeq]; exact Complex.ofReal_re _
  -- (IV) invert exp: log ζ = S
  have hlog_zeta : Complex.log (riemannZeta (s : ℂ)) = S := by
    rw [← hep, Complex.log_exp (by rw [hSim]; exact neg_lt_zero.mpr Real.pi_pos)
      (by rw [hSim]; exact Real.pi_pos.le)]
  -- relate Real.log ζ.re to S.re = Sr
  have hkey : Real.log (riemannZeta (s : ℂ)).re = Sr := by
    have hζim : (riemannZeta (s : ℂ)).im = 0 := riemannZeta_im_eq_zero_of_one_lt hs
    have hζeq : riemannZeta (s : ℂ) = ((riemannZeta (s : ℂ)).re : ℂ) := by
      apply Complex.ext <;> simp [hζim]
    have : Real.log (riemannZeta (s : ℂ)).re
        = (Complex.log (riemannZeta (s : ℂ))).re := by
      conv_rhs => rw [hζeq]
      rw [Complex.log_ofReal_re]
    rw [this, hlog_zeta, hSre]
  rw [hkey]
  -- now goal: Sr = ∑' n, Λ n / (n^s * log n)
  -- (V) expand each prime term via real Taylor series
  have habs : ∀ p : Nat.Primes, |z p| < 1 := by
    intro p
    rw [abs_of_pos (hz_pos p)]; exact hz_lt_one p
  have htaylor : ∀ p : Nat.Primes,
      HasSum (fun n : ℕ => (z p) ^ (n + 1) / (n + 1)) (-Real.log (1 - z p)) :=
    fun p => hasSum_pow_div_log_of_abs_lt_one (habs p)
  have hSr_double : Sr = ∑' (p : Nat.Primes) (n : ℕ), (z p) ^ (n + 1) / (n + 1) := by
    rw [hSr]
    exact tsum_congr fun p => ((htaylor p).tsum_eq).symm
  -- summability of the prime sum ∑ z p
  have hsummable_z : Summable z := Nat.Primes.summable_rpow.mpr (by linarith)
  -- summability of ∑ p, -log(1 - z p)
  have hsummable_prime : Summable (fun p : Nat.Primes => -Real.log (1 - z p)) := by
    have := Real.summable_log_one_add_of_summable hsummable_z.neg
    convert! this.neg using 1
  -- summability of g over the product
  have hg_nonneg : ∀ pk : Nat.Primes × ℕ, 0 ≤ (z pk.1) ^ (pk.2 + 1) / (pk.2 + 1) := by
    intro pk; positivity [hz_pos pk.1]
  have hsummable_g : Summable (fun pk : Nat.Primes × ℕ => (z pk.1) ^ (pk.2 + 1) / (pk.2 + 1)) := by
    rw [summable_prod_of_nonneg hg_nonneg]
    refine ⟨fun p => (htaylor p).summable, ?_⟩
    refine hsummable_prime.congr (fun p => ?_)
    exact ((htaylor p).tsum_eq).symm
  -- pointwise: F (p^(n+1)) = g (p, n)
  have hpoint : ∀ (p : Nat.Primes) (n : ℕ),
      Λ ((p : ℕ) ^ (n + 1)) /
        ((((p : ℕ) ^ (n + 1) : ℕ) : ℝ) ^ s * Real.log (((p : ℕ) ^ (n + 1) : ℕ) : ℝ))
      = (z p) ^ (n + 1) / (n + 1) := by
    intro p n
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast p.prop.one_lt
    have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos hp1
    rw [vonMangoldt_apply_pow (Nat.succ_ne_zero n), vonMangoldt_apply_prime p.prop]
    have hcast : (((p : ℕ) ^ (n + 1) : ℕ) : ℝ) = (p : ℝ) ^ (n + 1) := by push_cast; ring
    rw [hcast, Real.log_pow]
    rw [show (z p) ^ (n + 1) = ((p : ℝ) ^ (n + 1)) ^ (-s) by
      rw [hz]; rw [← Real.rpow_natCast ((p : ℝ) ^ (-s)) (n + 1),
        ← Real.rpow_natCast ((p : ℝ)) (n + 1), ← Real.rpow_mul (by positivity),
        ← Real.rpow_mul (by positivity)]; ring_nf]
    rw [Real.rpow_neg (by positivity)]
    field_simp
    push_cast
    ring
  -- (VI) reindex via the prime-power equivalence
  set F : ℕ → ℝ := fun n => Λ n / ((n : ℝ) ^ s * Real.log n) with hF
  -- support of F is contained in prime powers
  have hsupp : Function.support F ⊆ {n : ℕ | IsPrimePow n} := by
    intro n hn
    rw [Function.mem_support] at hn
    simp only [Set.mem_ofPred_eq]
    by_contra hpp
    apply hn
    simp only [hF, vonMangoldt_eq_zero_iff.mpr hpp, zero_div]
  -- the product sum equals the subtype sum
  have hprod_eq : (∑' pk : Nat.Primes × ℕ, (z pk.1) ^ (pk.2 + 1) / (pk.2 + 1))
      = ∑' m : {n : ℕ // IsPrimePow n}, F m.val := by
    rw [← Equiv.tsum_eq Nat.Primes.prodNatEquiv (fun m : {n : ℕ // IsPrimePow n} => F m.val)]
    apply tsum_congr
    intro pk
    rw [Nat.Primes.coe_prodNatEquiv_apply, hF]
    exact (hpoint pk.1 pk.2).symm
  -- assemble
  rw [hSr_double, ← hsummable_g.tsum_prod' (fun p => (htaylor p).summable), hprod_eq]
  exact tsum_subtype_eq_of_support_subset hsupp

section
open MeasureTheory Set

-- Helpers for `log_zeta_eq_integ` (#1583): Abel summation / sum-integral interchange.
namespace LogZetaInteg

/-- The summatory coefficient `Λ d / (d log d)`. -/
private noncomputable def c (d : ℕ) : ℝ := Λ d / (d * Real.log d)

/-- The per-index integrand: `c d` times the rpow restricted to `Ici (d:ℝ)`. -/
private noncomputable def f (s : ℝ) (d : ℕ) (x : ℝ) : ℝ :=
    c d * (Set.Ici (d:ℝ)).indicator (fun x => x ^ (-s)) x

@[simp] private lemma c_zero : c 0 = 0 := by simp [c]
@[simp] private lemma c_one : c 1 = 0 := by simp [c, vonMangoldt_apply_one]

/-- `c d ≥ 0` for all `d`. -/
private lemma c_nonneg (d : ℕ) : 0 ≤ c d := by
  unfold c
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd; simp
  · apply div_nonneg vonMangoldt_nonneg
    have : (0:ℝ) ≤ (d:ℝ) := Nat.cast_nonneg d
    have hlog : 0 ≤ Real.log d := Real.log_natCast_nonneg d
    positivity

/-- General comparison majorant: `(log n)^a / n^s` is summable for any real `a` and `s > 1`,
since `(log x)^a = o(x^ε)` for every `ε > 0`. All the summability conditions below reduce to
this by domination. -/
private lemma summable_log_rpow_div_rpow (a : ℝ) {s : ℝ} (hs : 1 < s) :
    Summable (fun n : ℕ => (Real.log n) ^ a / (n:ℝ) ^ s) := by
  have hε : (0:ℝ) < (s - 1) / 2 := by linarith
  refine summable_of_isBigO_nat (g := fun n : ℕ => (n:ℝ) ^ ((s - 1) / 2 - s)) ?_ ?_
  · rw [Real.summable_nat_rpow]; linarith
  · have ho : (fun x : ℝ => (Real.log x) ^ a) =O[atTop] (fun x : ℝ => x ^ ((s - 1) / 2)) :=
      (isLittleO_log_rpow_rpow_atTop a hε).isBigO
    have hmul : (fun x : ℝ => (Real.log x) ^ a / x ^ s)
        =O[atTop] (fun x : ℝ => x ^ ((s - 1) / 2) / x ^ s) := by
      simpa only [div_eq_mul_inv] using ho.mul (isBigO_refl (fun x : ℝ => (x ^ s)⁻¹) atTop)
    have heq : (fun x : ℝ => x ^ ((s - 1) / 2) / x ^ s)
        =ᶠ[atTop] (fun x : ℝ => x ^ ((s - 1) / 2 - s)) := by
      filter_upwards [eventually_gt_atTop 0] with x hx
      rw [← Real.rpow_sub hx]
    exact (hmul.trans_eventuallyEq heq).natCast_atTop

/-- Real summability of `Λ n / n^s` for `s > 1`: dominated by `log n / n^s` via `Λ n ≤ log n`. -/
private lemma summable_vonMangoldt_div_rpow (s : ℝ) (hs : 1 < s) :
    Summable (fun n : ℕ => (Λ n : ℝ) / (n:ℝ) ^ s) := by
  refine Summable.of_nonneg_of_le (fun n => div_nonneg vonMangoldt_nonneg (by positivity)) ?_
    (summable_log_rpow_div_rpow 1 hs)
  intro n
  rw [Real.rpow_one]
  gcongr
  exact vonMangoldt_le_log

/-- Real summability of `Λ n / (n^s * log n)` for `s > 1` (compare with the previous lemma). -/
private lemma summable_c_term (s : ℝ) (hs : 1 < s) :
    Summable (fun d : ℕ => c d * ((d:ℝ) ^ (1 - s) / (s - 1))) := by
  have hs1 : (0:ℝ) < s - 1 := by linarith
  have hlog2 : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  -- Majorise by `(1/(log 2·(s-1)))·(Λ d/d^s)`, summable by `summable_vonMangoldt_div_rpow`.
  refine Summable.of_nonneg_of_le (fun d => ?_) (fun d => ?_)
    ((summable_vonMangoldt_div_rpow s hs).mul_left (1 / (Real.log 2 * (s - 1))))
  · -- `0 ≤ c d * (d^(1-s)/(s-1))`
    refine mul_nonneg (c_nonneg d) (div_nonneg ?_ hs1.le)
    rcases eq_or_ne (d:ℝ) 0 with hd | hd
    · rw [hd, Real.zero_rpow (by linarith : (1 - s) ≠ 0)]
    · positivity
  · -- `c d * (d^(1-s)/(s-1)) ≤ (1/(log 2·(s-1)))·(Λ d/d^s)`
    rcases lt_or_ge d 2 with hd | hd
    · have hc : c d = 0 := by interval_cases d <;> simp
      rw [hc, zero_mul]
      exact mul_nonneg (by positivity) (div_nonneg vonMangoldt_nonneg (by positivity))
    · have hd2 : (2:ℝ) ≤ (d:ℝ) := by exact_mod_cast hd
      have hd0 : (0:ℝ) < (d:ℝ) := by linarith
      have hlogge : Real.log 2 ≤ Real.log d := Real.log_le_log (by norm_num) hd2
      have hds : (0:ℝ) < (d:ℝ) ^ s := Real.rpow_pos_of_pos hd0 s
      have hkey : c d * ((d:ℝ) ^ (1 - s) / (s - 1)) = Λ d / ((d:ℝ) ^ s * Real.log d * (s - 1)) := by
        unfold c
        rw [show (1 - s : ℝ) = -s + 1 by ring, Real.rpow_add hd0, Real.rpow_one, Real.rpow_neg hd0.le]
        field_simp
      -- `Λ d / (d^s·log d·(s-1)) ≤ Λ d / (d^s·log 2·(s-1))` since `log 2 ≤ log d`.
      have hcb : (d:ℝ) ^ s * Real.log 2 * (s - 1) ≤ (d:ℝ) ^ s * Real.log d * (s - 1) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlogge hds.le) hs1.le
      rw [hkey, show (1 / (Real.log 2 * (s - 1))) * ((Λ d : ℝ) / (d:ℝ) ^ s)
          = Λ d / ((d:ℝ) ^ s * Real.log 2 * (s - 1)) from by field_simp]
      exact div_le_div_of_nonneg_left vonMangoldt_nonneg (by positivity) hcb

/-- The integration-by-parts identity (#1583), with explicit qualifiers. -/
theorem log_zeta_eq_integ_aux (s : ℝ) (hs : 1 < s) :
    Real.log (riemannZeta (s:ℂ)).re =
      (s - 1) * ∫ x in Set.Ioi 1, (Real.log (Real.log x) + γ + E₂Λ x) * x ^ (-s) := by
  rw [TernaryGoldbach.PNTMertens.log_zeta_eq_sum s hs]
  symm
  have hstep1 : ∀ x ∈ Set.Ioi (1:ℝ),
      (Real.log (Real.log x) + γ + E₂Λ x) * x ^ (-s)
        = (∑ d ∈ Finset.Ioc 0 ⌊x⌋₊, c d) * x ^ (-s) := by
    intro x hx
    simp only [TernaryGoldbach.PNTMertens.E₂Λ, c]
    ring
  have hstep2 : ∀ x ∈ Set.Ioi (1:ℝ),
      (Real.log (Real.log x) + γ + E₂Λ x) * x ^ (-s) = ∑' d : ℕ, f s d x := by
    intro x hx
    rw [hstep1 x hx]
    simp only [f]
    rw [Finset.sum_mul]
    have hx0 : (0:ℝ) ≤ x := by have := hx; simp only [Set.mem_Ioi] at this; linarith
    rw [tsum_eq_sum (s := Finset.Ioc 0 ⌊x⌋₊) ?_]
    · apply Finset.sum_congr rfl
      intro d hd
      simp only [Finset.mem_Ioc] at hd
      have hdx : (d:ℝ) ≤ x := by
        rw [← Nat.le_floor_iff hx0]; exact hd.2
      rw [Set.indicator_of_mem (by simpa using hdx)]
    · intro d hd
      simp only [Finset.mem_Ioc, not_and, not_le] at hd
      rcases Nat.eq_zero_or_pos d with hd0 | hd0
      · subst hd0; simp
      · have hfloor : ⌊x⌋₊ < d := hd hd0
        have hdx : x < (d:ℝ) := by
          rw [← Nat.floor_lt hx0]; exact hfloor
        rw [Set.indicator_of_notMem (by simpa using not_le.mpr hdx)]
        ring
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hstep2]
  have hperterm : ∀ d : ℕ, ∫ x in Set.Ioi (1:ℝ), f s d x = c d * ((d:ℝ) ^ (1 - s) / (s - 1)) := by
    intro d
    rcases Nat.eq_zero_or_pos d with hd0 | hd0
    · subst hd0; simp [f]
    simp only [f]
    rw [MeasureTheory.integral_const_mul, MeasureTheory.setIntegral_indicator measurableSet_Ici]
    congr 1
    have hdR : (1:ℝ) ≤ (d:ℝ) := by exact_mod_cast hd0
    have hdR0 : (0:ℝ) < (d:ℝ) := by exact_mod_cast hd0
    set A : Set ℝ := Set.Ioi (1:ℝ) ∩ Set.Ici (d:ℝ) with hA
    have hae : A =ᵐ[volume] Set.Ioi (d:ℝ) := by
      have h1 : A =ᵐ[volume] (Set.Ici (1:ℝ) ∩ Set.Ici (d:ℝ) : Set ℝ) :=
        MeasureTheory.ae_eq_set_inter MeasureTheory.Ioi_ae_eq_Ici (ae_eq_refl _)
      rw [Set.Ici_inter_Ici, max_eq_right hdR] at h1
      exact h1.trans MeasureTheory.Ioi_ae_eq_Ici.symm
    rw [MeasureTheory.setIntegral_congr_set hae]
    rw [integral_Ioi_rpow_of_lt (by linarith : (-s:ℝ) < -1) hdR0,
      show (-s + 1 : ℝ) = 1 - s by ring]
    have hs1 : (1 - s) ≠ 0 := by linarith
    have hs2 : (s - 1) ≠ 0 := by linarith
    field_simp
    ring
  have hint : ∀ d : ℕ, MeasureTheory.IntegrableOn (f s d) (Set.Ioi (1:ℝ)) := by
    intro d
    unfold f
    apply MeasureTheory.Integrable.const_mul
    change MeasureTheory.IntegrableOn ((Set.Ici (d:ℝ)).indicator fun x => x ^ (-s))
        (Set.Ioi (1:ℝ)) volume
    rw [MeasureTheory.integrableOn_indicator_iff measurableSet_Ici]
    apply MeasureTheory.IntegrableOn.mono_set
      (integrableOn_Ioi_rpow_of_lt (by linarith : (-s:ℝ) < -1) (by norm_num : (0:ℝ) < 1/2))
    intro x hx
    simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Ioi] at hx ⊢
    linarith [hx.2]
  have hnorm_int : ∀ d : ℕ,
      ∫ x in Set.Ioi (1:ℝ), ‖f s d x‖ = c d * ((d:ℝ) ^ (1 - s) / (s - 1)) := by
    intro d
    rw [← hperterm d]
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    simp only [Set.mem_Ioi] at hx
    have hfnn : 0 ≤ f s d x := by
      simp only [f]
      apply mul_nonneg (c_nonneg d)
      by_cases hxd : (d:ℝ) ≤ x
      · rw [Set.indicator_of_mem (by simpa using hxd)]
        exact le_of_lt (Real.rpow_pos_of_pos (by linarith) _)
      · rw [Set.indicator_of_notMem (by simpa using hxd)]
    change ‖f s d x‖ = f s d x
    rw [Real.norm_eq_abs, abs_of_nonneg hfnn]
  have hinterchange : ∫ x in Set.Ioi (1:ℝ), ∑' d : ℕ, f s d x
      = ∑' d : ℕ, ∫ x in Set.Ioi (1:ℝ), f s d x := by
    refine (MeasureTheory.integral_tsum_of_summable_integral_norm hint ?_).symm
    apply (summable_c_term s hs).congr
    intro d
    exact (hnorm_int d).symm
  rw [hinterchange]
  simp_rw [hperterm]
  rw [← tsum_mul_left]
  apply tsum_congr
  intro d
  rcases Nat.eq_zero_or_pos d with hd0 | hd0
  · subst hd0; simp
  · have hdR : (0:ℝ) < (d:ℝ) := by exact_mod_cast hd0
    have hsub : (d:ℝ) ^ (1 - s) = (d:ℝ) ^ (-s) * (d:ℝ) := by
      rw [show (1 - s : ℝ) = -s + 1 by ring, Real.rpow_add hdR, Real.rpow_one]
    have hs1 : s - 1 ≠ 0 := by linarith
    have hneg : (d:ℝ) ^ (-s) = ((d:ℝ) ^ s)⁻¹ := by
      rw [Real.rpow_neg (le_of_lt hdR)]
    unfold c
    rw [hsub, hneg]
    field_simp

end LogZetaInteg
end

private theorem log_zeta_eq_integ (s : ℝ) (hs : 1 < s) :
    log (riemannZeta (s:ℂ)).re = (s - 1) * ∫ x in .Ioi 1, (log (log x) + γ + E₂Λ x) * x^(-s) :=
  LogZetaInteg.log_zeta_eq_integ_aux s hs

private theorem mul_integ_log_log_eq (s : ℝ) (hs : 1 < s) :
    (s - 1) * ∫ x in .Ioi 1, log (log x) * x^(-s) = - log (s - 1) + deriv Gamma 1 :=
  mul_integ_log_log_eq_aux s hs

private theorem mul_integ_gamma_eq (s) (hs : 1 < s) : (s - 1) * ∫ x in .Ioi 1, γ * x^(-s) = γ := by
  rw [MeasureTheory.integral_const_mul γ (· ^ (-s)), @integral_Ioi_rpow_of_lt (-s), one_rpow] <;>
    grind

-- Integrability helpers for the integral splitting in `log_zeta_eq` (#1319).
-- Each summand of `(log (log x) + γ + E₂Λ x) * x^(-s)` is separately integrable on `Ioi 1`.

/-- Comparison test for `x ^ (-s)` decay: if `f` is measurable and dominated by `B * x ^ a` on
`Set.Ioi c` (with `0 < c` and `a + 1 < s`), then `fun x ↦ f x * x ^ (-s)` is integrable there.
This is the integral analogue of the summability of `O(x ^ a / x ^ s)` series and packages the
decay estimate reused for each tail in `log_zeta_eq`. -/
private theorem integrableOn_Ioi_mul_rpow_neg_of_abs_le
    {c B a s : ℝ} (hc : 0 < c) (has : a + 1 < s) {f : ℝ → ℝ} (hf : Measurable f)
    (hbound : ∀ x ∈ Set.Ioi c, |f x| ≤ B * x ^ a) :
    MeasureTheory.IntegrableOn (fun x => f x * x ^ (-s)) (Set.Ioi c) := by
  have hg : MeasureTheory.IntegrableOn (fun x => B * x ^ (a - s)) (Set.Ioi c) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : a - s < -1) hc).const_mul B
  refine MeasureTheory.Integrable.mono' hg
    (hf.mul (measurable_id.pow_const (-s))).aestronglyMeasurable ?_
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with x hx
  have hxpos : (0:ℝ) < x := hc.trans hx
  have hxs : (0:ℝ) < x ^ (-s) := Real.rpow_pos_of_pos hxpos _
  rw [norm_mul, norm_eq_abs, norm_eq_abs, abs_of_pos hxs]
  calc |f x| * x ^ (-s) ≤ B * x ^ a * x ^ (-s) :=
        mul_le_mul_of_nonneg_right (hbound x hx) hxs.le
    _ = B * x ^ (a - s) := by rw [mul_assoc, ← Real.rpow_add hxpos, sub_eq_add_neg]

/-- `log (log x) * x ^ (-s)` is integrable on `Ioi 1` for `s > 1`
(log-log singularity at `1` is integrable; `x^(-s)` gives decay). -/
private theorem integrableOn_log_log_mul_rpow (s : ℝ) (hs : 1 < s) :
    MeasureTheory.IntegrableOn (fun x => log (log x) * x ^ (-s)) (Set.Ioi 1) := by
  rw [← Set.Ioc_union_Ioi_eq_Ioi (by norm_num : (1:ℝ) ≤ 2)]
  apply MeasureTheory.IntegrableOn.union
  · -- Near `1`: `log (log x)` is integrable (log-log singularity) and `x^(-s) ≤ 1`.
    have hll : MeasureTheory.IntegrableOn (fun x => log (log x)) (Set.Ioc 1 2) := by
      have h : IntervalIntegrable (log ∘ log) MeasureTheory.volume 1 2 := by
        apply MeromorphicOn.intervalIntegrable_log
        intro x hx
        rw [Set.uIcc_of_le (by norm_num : (1:ℝ) ≤ 2)] at hx
        exact (analyticAt_log (by linarith [hx.1] : 0 < x)).meromorphicAt
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp h
    have hmul : MeasureTheory.IntegrableOn (fun x => x ^ (-s) * log (log x)) (Set.Ioc 1 2) := by
      apply hll.bdd_mul (c := 1)
      · fun_prop
      · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with x hx
        rw [norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by linarith [hx.1] : (0:ℝ) ≤ x) _)]
        calc x ^ (-s) ≤ (1:ℝ) ^ (-s) :=
              Real.rpow_le_rpow_of_nonpos (by norm_num) hx.1.le (by linarith)
          _ = 1 := Real.one_rpow _
    simpa [mul_comm] using hmul
  · -- Tail (`Ioi 2`): `|log (log x)| ≤ (1/ε + |log (log 2)|)·x^ε` with `ε = (s-1)/2`, `ε + 1 < s`.
    set ε := (s - 1) / 2 with hε
    have hεpos : 0 < ε := by rw [hε]; linarith
    refine integrableOn_Ioi_mul_rpow_neg_of_abs_le (a := ε) (B := 1 / ε + |log (log 2)|)
      (by norm_num) (by rw [hε]; linarith) (Real.measurable_log.comp Real.measurable_log) ?_
    intro x hx
    simp only [Set.mem_Ioi] at hx
    have hx1 : (1:ℝ) ≤ x ^ ε := Real.one_le_rpow (by linarith) hεpos.le
    have hlogx : 0 < log x := Real.log_pos (by linarith)
    have hlog2 : 0 < log 2 := Real.log_pos (by norm_num)
    have hmono : log 2 ≤ log x := Real.log_le_log (by norm_num) (by linarith)
    have hub : log (log x) ≤ x ^ ε / ε :=
      calc log (log x) ≤ log x := (Real.log_le_sub_one_of_pos hlogx).trans (by linarith)
        _ ≤ x ^ ε / ε := Real.log_le_rpow_div (by linarith) hεpos
    have hlb : log (log 2) ≤ log (log x) := Real.log_le_log hlog2 hmono
    have hxε : 0 ≤ x ^ ε / ε := by positivity
    calc |log (log x)| ≤ x ^ ε / ε + |log (log 2)| := by
          rw [abs_le]
          exact ⟨by linarith [neg_abs_le (log (log 2))],
            by linarith [abs_nonneg (log (log 2))]⟩
      _ ≤ (1 / ε + |log (log 2)|) * x ^ ε := by
          have h2 : |log (log 2)| ≤ |log (log 2)| * x ^ ε := le_mul_of_one_le_right (abs_nonneg _) hx1
          have h1 : x ^ ε / ε = 1 / ε * x ^ ε := by ring
          rw [add_mul]; linarith

/-- `γ * x ^ (-s)` is integrable on `Ioi 1` for `s > 1`. -/
private theorem integrableOn_γ_mul_rpow (s : ℝ) (hs : 1 < s) :
    MeasureTheory.IntegrableOn (fun x => γ * x ^ (-s)) (Set.Ioi 1) := by
  exact (integrableOn_Ioi_rpow_of_lt (by linarith : -s < -1) one_pos).const_mul γ

/-- `E₂Λ x * x ^ (-s)` is integrable on `Ioi 1` for `s > 1`
(`E₂Λ ~ -log(log x)` near `1`, and `E₂Λ = O(1/log x)` at `∞`). -/
private theorem integrableOn_E₂Λ_mul_rpow (s : ℝ) (hs : 1 < s) :
    MeasureTheory.IntegrableOn (fun x => E₂Λ x * x ^ (-s)) (Set.Ioi 1) := by
  rw [← Set.Ioo_union_Ici_eq_Ioi (by norm_num : (1:ℝ) < 2)]
  apply MeasureTheory.IntegrableOn.union
  · -- Near `1`: `⌊x⌋₊ = 1`, the sum is `0`, so `E₂Λ x = -log (log x) - γ`.
    have hsub : Set.Ioo (1:ℝ) 2 ⊆ Set.Ioi 1 := fun x hx => hx.1
    have h1 := (integrableOn_γ_mul_rpow s hs).mono_set hsub
    have h2 := (integrableOn_log_log_mul_rpow s hs).mono_set hsub
    have hb : MeasureTheory.IntegrableOn
        (fun x => -(log (log x) * x ^ (-s)) - γ * x ^ (-s)) (Set.Ioo 1 2) :=
      h2.neg.sub h1
    apply hb.congr_fun _ measurableSet_Ioo
    intro x hx
    simp only [Set.mem_Ioo] at hx
    have hfloor : ⌊ x ⌋₊ = 1 := by
      rw [Nat.floor_eq_iff (by linarith)]
      exact ⟨by push_cast; linarith [hx.1], by push_cast; linarith [hx.2]⟩
    have hsum : (∑ d ∈ Ioc 0 ⌊ x ⌋₊, (Λ d) / ((d:ℝ) * log d)) = 0 := by rw [hfloor]; norm_num
    change -(log (log x) * x ^ (-s)) - γ * x ^ (-s)
        = (∑ d ∈ Ioc 0 ⌊ x ⌋₊, (Λ d) / (d * log d) - log (log x) - γ) * x ^ (-s)
    rw [hsum]; ring
  · -- Tail: `|E₂Λ x| ≤ (log 4 + 6)/log x ≤ (log 4 + 6)/log 2` is bounded (`a = 0`), times decay.
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    refine integrableOn_Ioi_mul_rpow_neg_of_abs_le (a := 0) (B := (log 4 + 6) / log 2)
      (by norm_num) (by linarith) (by fun_prop) ?_
    intro x hx
    simp only [Set.mem_Ioi] at hx
    have hlog2 : 0 < log 2 := Real.log_pos (by norm_num)
    have hc : 0 ≤ log 4 + 6 := by positivity
    rw [Real.rpow_zero, mul_one]
    have hb2 : (log 4 + 6) / log x ≤ (log 4 + 6) / log 2 :=
      div_le_div_of_nonneg_left hc hlog2 (Real.log_le_log (by norm_num) (le_of_lt hx))
    exact (E₂Λ.abs_le (le_of_lt hx)).trans hb2

private theorem log_zeta_eq (s : ℝ) (hs : 1 < s) :
    log (riemannZeta (s:ℂ)).re = - log (s - 1) + deriv Gamma 1 + γ + (s - 1) * ∫ x in Set.Ioi 1, E₂Λ x * x^(-s) := by
  -- Start from the integration-by-parts identity (#1583).
  rw [log_zeta_eq_integ s hs]
  -- Linearity of the integral: split into the three summands (uses the integrability helpers).
  have key : (∫ x in Set.Ioi 1, (log (log x) + γ + E₂Λ x) * x ^ (-s))
      = (∫ x in Set.Ioi 1, log (log x) * x ^ (-s))
        + (∫ x in Set.Ioi 1, γ * x ^ (-s))
        + (∫ x in Set.Ioi 1, E₂Λ x * x ^ (-s)) := by
    rw [← MeasureTheory.integral_add (integrableOn_log_log_mul_rpow s hs)
      (integrableOn_γ_mul_rpow s hs)]
    rw [← MeasureTheory.integral_add (f := fun x => log (log x) * x ^ (-s) + γ * x ^ (-s))
      (g := fun x => E₂Λ x * x ^ (-s))
      ((integrableOn_log_log_mul_rpow s hs).add (integrableOn_γ_mul_rpow s hs))
      (integrableOn_E₂Λ_mul_rpow s hs)]
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
    intro x _
    ring
  -- Apply sublemmas #1584 and #1585, then finish algebraically.
  rw [key, mul_add, mul_add, mul_integ_log_log_eq s hs, mul_integ_gamma_eq s hs]

private lemma zeta_pole_mul_re_tendsto_one :
    Filter.Tendsto (fun s : ℝ => (s - 1) * (riemannZeta (s : ℂ)).re)
      (nhdsWithin 1 (Set.Ioi 1)) (nhds 1) := by
  have hofReal :
      Filter.Tendsto (fun s : ℝ => (s : ℂ)) (nhdsWithin 1 (Set.Ioi 1))
        (nhdsWithin (1 : ℂ) ({1} : Set ℂ)ᶜ) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · exact (Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact Set.mem_compl_singleton_iff.mpr (by
        norm_num
        exact ne_of_gt (Set.mem_Ioi.mp hs))
  have hcomplex :
      Filter.Tendsto (fun s : ℝ => ((s : ℂ) - 1) * riemannZeta (s : ℂ))
        (nhdsWithin 1 (Set.Ioi 1)) (nhds 1) :=
    riemannZeta_residue_one.comp hofReal
  have hreal :
      Filter.Tendsto
        (fun s : ℝ => (((s : ℂ) - 1) * riemannZeta (s : ℂ)).re)
        (nhdsWithin 1 (Set.Ioi 1)) (nhds (1 : ℝ)) :=
    (Complex.continuous_re.tendsto (1 : ℂ)).comp hcomplex
  simpa [Complex.ofReal_sub, Complex.ofReal_mul] using hreal

private theorem log_zeta_limit :
    Filter.Tendsto
      (fun s : ℝ => Real.log (riemannZeta (s : ℂ)).re + Real.log (s - 1))
      (nhdsWithin 1 (Set.Ioi 1)) (nhds 0) := by
  have hlog :
      Filter.Tendsto
        (fun s : ℝ => Real.log ((s - 1) * (riemannZeta (s : ℂ)).re))
        (nhdsWithin 1 (Set.Ioi 1)) (nhds (Real.log 1)) :=
    (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp
      zeta_pole_mul_re_tendsto_one
  have hEq :
      (fun s : ℝ => Real.log (riemannZeta (s : ℂ)).re + Real.log (s - 1))
        =ᶠ[nhdsWithin 1 (Set.Ioi 1)]
      fun s : ℝ => Real.log ((s - 1) * (riemannZeta (s : ℂ)).re) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hspos : 0 < s - 1 := sub_pos.mpr (Set.mem_Ioi.mp hs)
    have hzpos : 0 < (riemannZeta (s : ℂ)).re :=
      riemannZeta_re_pos_of_one_lt (Set.mem_Ioi.mp hs)
    rw [Real.log_mul hspos.ne' hzpos.ne']
    ring
  simpa using hlog.congr' (hEq.mono fun s hs => hs.symm)

-- Helpers for `deriv_gamma_add_γ_eq_zero` (#1320): take `s → 1⁺` in `log_zeta_eq`.
section
open MeasureTheory Set

/-- `E₂Λ` is measurable: its Mangoldt-sum part factors through `⌊·⌋₊` and the rest is
continuous/measurable. -/
private lemma measurable_E₂Λ : Measurable E₂Λ := by fun_prop

/-- On `(1,2)` the Mangoldt sum is empty (`⌊x⌋₊ = 1`), so `E₂Λ x = - log (log x) - γ`. -/
private lemma E₂Λ_eq_on_Ioo {x : ℝ} (hx : x ∈ Set.Ioo (1 : ℝ) 2) :
    E₂Λ x = - log (log x) - γ := by
  obtain ⟨h1, h2⟩ := hx
  have hf : ⌊x⌋₊ = 1 := by
    rw [Nat.floor_eq_iff (by linarith)]
    exact ⟨by exact_mod_cast h1.le, by exact_mod_cast h2⟩
  unfold E₂Λ
  rw [hf]
  simp

/-- Domination of `|E₂Λ|` near `1`: for `x ∈ (1,2)`, `|E₂Λ x| ≤ |log (x-1)| + log 2 + |γ|`,
the RHS being integrable on `(1,2)` (the `log (x-1)` is integrable across the singularity at `1`). -/
private lemma abs_E₂Λ_le_on_Ioo {x : ℝ} (hx : x ∈ Set.Ioo (1 : ℝ) 2) :
    |E₂Λ x| ≤ |log (x - 1)| + log 2 + |γ| := by
  obtain ⟨hx1, hx2⟩ := hx
  have hloglog : |log (log x)| ≤ |log (x - 1)| + log 2 := by
    have hxpos : (0:ℝ) < x := by linarith
    have hlogx_pos : 0 < log x := Real.log_pos hx1
    have hxm1 : 0 < x - 1 := by linarith
    have hub : log x ≤ x - 1 := by have := Real.log_le_sub_one_of_pos hxpos; linarith
    have hlb2 : (x - 1) / 2 ≤ log x := by
      have h := Real.log_le_sub_one_of_pos (x := 1 / x) (by positivity)
      rw [Real.log_div one_ne_zero (by positivity), Real.log_one] at h
      simp only [zero_sub] at h
      have h12 : (x - 1) / 2 ≤ 1 - 1 / x := by
        rw [← sub_nonneg]
        have e : (1 - 1 / x) - (x - 1) / 2 = (3 * x - 2 - x ^ 2) / (2 * x) := by field_simp; ring
        rw [e]; exact div_nonneg (by nlinarith [hx1, hx2]) (by positivity)
      linarith
    have hupper : log (log x) ≤ log (x - 1) := Real.log_le_log hlogx_pos hub
    have hlower : log (x - 1) - log 2 ≤ log (log x) := by
      have := Real.log_le_log (show (0:ℝ) < (x - 1) / 2 by positivity) hlb2
      rwa [Real.log_div (by linarith) (by norm_num)] at this
    have h2 : (0:ℝ) ≤ log 2 := Real.log_nonneg (by norm_num)
    rw [abs_le]
    exact ⟨by have := neg_abs_le (log (x - 1)); linarith,
          by have := le_abs_self (log (x - 1)); linarith⟩
  rw [E₂Λ_eq_on_Ioo ⟨hx1, hx2⟩]
  have htri : |(- log (log x) - γ)| ≤ |log (log x)| + |γ| := by
    have h := abs_sub (-log (log x)) γ
    rwa [abs_neg] at h
  linarith

/-- Constant bound on `|E₂Λ|` for `2 ≤ x`, sharpening `E₂Λ.abs_le` via `log 2 ≤ log x`. -/
private lemma abs_E₂Λ_le_const {x : ℝ} (hx : 2 ≤ x) :
    |E₂Λ x| ≤ (log 4 + 6) / log 2 :=
  (E₂Λ.abs_le hx).trans <| div_le_div_of_nonneg_left (by positivity)
    (Real.log_pos (by norm_num)) (Real.log_le_log (by norm_num) hx)

/-- The near-1 dominating function `|log (x-1)| + log 2 + |γ|` is integrable on `(1,2)`
(it dominates `|E₂Λ|` there, handling the log-log singularity at `1`). -/
private lemma integrableOn_log_sub_one_bound :
    IntegrableOn (fun x => |log (x - 1)| + log 2 + |γ|) (Set.Ioo 1 2) volume := by
  have hlog : IntegrableOn (fun x => |log (x - 1)|) (Set.Ioo 1 2) volume := by
    have h0 : IntervalIntegrable (fun x => log x) volume 0 1 :=
      intervalIntegral.intervalIntegrable_log'
    have h1 : IntervalIntegrable (fun x => log (x - 1)) volume (0 + 1) (1 + 1) :=
      h0.comp_sub_right 1
    norm_num at h1
    exact (h1.1.mono_set Set.Ioo_subset_Ioc_self).abs
  have hc : IntegrableOn (fun _ : ℝ => log 2 + |γ|) (Set.Ioo (1 : ℝ) 2) volume :=
    integrableOn_const (measure_Ioo_lt_top).ne (by finiteness)
  have hsum : IntegrableOn (fun x => |log (x - 1)| + (log 2 + |γ|)) (Set.Ioo 1 2) volume :=
    hlog.add hc
  exact hsum.congr_fun (fun x _ => by ring) measurableSet_Ioo

/-- `E₂Λ` is integrable on every bounded interval `(1, X)` (`X ≥ 2`): log-log singularity near
`1` plus boundedness on `[2, X]`. -/
private lemma integrableOn_E₂Λ_Ioo {X : ℝ} (_hX : 2 ≤ X) :
    IntegrableOn E₂Λ (Set.Ioo 1 X) volume := by
  have hsub : Set.Ioo (1 : ℝ) X ⊆ Set.Ioo 1 2 ∪ Set.Icc 2 X := by
    intro x hx; simp only [Set.mem_Ioo, Set.mem_union, Set.mem_Icc] at *
    rcases lt_or_ge x 2 with h | h
    · exact Or.inl ⟨hx.1, h⟩
    · exact Or.inr ⟨h, hx.2.le⟩
  apply IntegrableOn.mono_set _ hsub
  apply IntegrableOn.union
  · have hg := integrableOn_log_sub_one_bound
    refine Integrable.mono' hg measurable_E₂Λ.aestronglyMeasurable ?_
    filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with x hx
    rw [Real.norm_eq_abs]; exact abs_E₂Λ_le_on_Ioo hx
  · refine Integrable.mono' (g := fun _ => (log 4 + 6) / log 2) ?_
      measurable_E₂Λ.aestronglyMeasurable ?_
    · exact integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top) (by finiteness)
    · filter_upwards [self_mem_ae_restrict measurableSet_Icc] with x hx
      rw [Real.norm_eq_abs]; exact abs_E₂Λ_le_const hx.1

/-- The error integral, scaled by `(s-1)`, vanishes as `s → 1⁺` (uses `E₂Λ =o(1)`). -/
private lemma sub_one_mul_integral_E₂Λ_tendsto :
    Filter.Tendsto (fun s : ℝ => (s - 1) * ∫ x in Set.Ioi 1, E₂Λ x * x ^ (-s))
      (nhdsWithin 1 (Set.Ioi 1)) (nhds 0) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  -- Choose `X ≥ 2` so that `|E₂Λ x| ≤ ε/2` for `x ≥ X` (from `E₂Λ =o(1)`).
  obtain ⟨X₀, hX₀⟩ : ∃ X, ∀ x ≥ X, |E₂Λ x| ≤ ε / 2 := by
    have := E₂Λ.bound'.def (by positivity : (0:ℝ) < ε / 2)
    simp only [Real.norm_eq_abs, abs_one, mul_one] at this
    rw [Filter.eventually_atTop] at this; exact this
  set X := max X₀ 2 with hXdef
  have hX2 : 2 ≤ X := le_max_right _ _
  have hXge : ∀ x ≥ X, |E₂Λ x| ≤ ε / 2 := fun x hx => hX₀ x (le_trans (le_max_left _ _) hx)
  -- `B` is the (finite) mass of `|E₂Λ|` on `(1, X)`.
  set B := ∫ x in Set.Ioo 1 X, |E₂Λ x| with hBdef
  have hB0 : 0 ≤ B := setIntegral_nonneg measurableSet_Ioo (fun x _ => abs_nonneg _)
  refine ⟨min 1 (ε / 2 / (B + 1)), by positivity, ?_⟩
  intro s hs hdist
  simp only [Set.mem_Ioi] at hs
  rw [Real.dist_eq] at hdist
  have hs1 : s - 1 < min 1 (ε / 2 / (B + 1)) := by
    rw [abs_of_pos (by linarith)] at hdist; exact hdist
  have hsm1 : 0 < s - 1 := by linarith
  -- `|E₂Λ|·x^(-s)` is integrable on `(1,∞)` and its subintervals.
  have hintAbs : IntegrableOn (fun x => |E₂Λ x| * x ^ (-s)) (Set.Ioi 1) volume := by
    have h2 : IntegrableOn (fun x => |E₂Λ x * x ^ (-s)|) (Set.Ioi 1) volume :=
      (integrableOn_E₂Λ_mul_rpow s hs).abs
    refine h2.congr_fun ?_ measurableSet_Ioi
    intro x hx; simp only [Set.mem_Ioi] at hx
    change |E₂Λ x * x ^ (-s)| = |E₂Λ x| * x ^ (-s)
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
  have hintAbsIoc : IntegrableOn (fun x => |E₂Λ x| * x ^ (-s)) (Set.Ioc 1 X) volume :=
    hintAbs.mono_set Set.Ioc_subset_Ioi_self
  have hintAbsIoiX : IntegrableOn (fun x => |E₂Λ x| * x ^ (-s)) (Set.Ioi X) volume :=
    hintAbs.mono_set (Set.Ioi_subset_Ioi (by linarith))
  -- Split `∫_{(1,∞)} = ∫_{(1,X]} + ∫_{(X,∞)}`.
  have hsplit : ∫ x in Set.Ioi 1, |E₂Λ x| * x ^ (-s) =
      (∫ x in Set.Ioc 1 X, |E₂Λ x| * x ^ (-s)) + ∫ x in Set.Ioi X, |E₂Λ x| * x ^ (-s) := by
    have hu : Set.Ioi (1:ℝ) = Set.Ioc 1 X ∪ Set.Ioi X :=
      (Set.Ioc_union_Ioi_eq_Ioi (by linarith)).symm
    rw [hu, setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hintAbs.mono_set (by rw [hu]; exact Set.subset_union_left))
      (hintAbs.mono_set (by rw [hu]; exact Set.subset_union_right))]
  -- Piece 1: on `(1,X]`, `x^(-s) ≤ 1`, so the integral is `≤ B`.
  have hp1 : ∫ x in Set.Ioc 1 X, |E₂Λ x| * x ^ (-s) ≤ B := by
    rw [hBdef]
    have ha : IntegrableOn (fun x => |E₂Λ x|) (Set.Ioo 1 X) volume := (integrableOn_E₂Λ_Ioo hX2).abs
    have habsIoc : IntegrableOn (fun x => |E₂Λ x|) (Set.Ioc 1 X) volume :=
      ha.congr_set_ae (Ioo_ae_eq_Ioc).symm
    rw [← integral_Ioc_eq_integral_Ioo]
    apply setIntegral_mono_on hintAbsIoc habsIoc measurableSet_Ioc
    intro x hx
    have hx1 : (1:ℝ) ≤ x := by have := hx.1; linarith
    have hle1 : x ^ (-s) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith)
    calc |E₂Λ x| * x ^ (-s) ≤ |E₂Λ x| * 1 := by gcongr
      _ = |E₂Λ x| := mul_one _
  -- Piece 2: on `(X,∞)`, `|E₂Λ| ≤ ε/2`, and `∫_{(X,∞)} x^(-s) = X^(1-s)/(s-1)`.
  have hp2 : ∫ x in Set.Ioi X, |E₂Λ x| * x ^ (-s) ≤ (ε / 2) * (X ^ (1 - s) / (s - 1)) := by
    have hrpow_int : IntegrableOn (fun x : ℝ => x ^ (-s)) (Set.Ioi X) volume :=
      integrableOn_Ioi_rpow_of_lt (by linarith) (by linarith : (0:ℝ) < X)
    have hval : ∫ x in Set.Ioi X, x ^ (-s) = X ^ (1 - s) / (s - 1) := by
      rw [integral_Ioi_rpow_of_lt (by linarith) (by linarith : (0:ℝ) < X),
        show -s + 1 = 1 - s by ring, show (1:ℝ) - s = -(s - 1) by ring]
      rw [div_neg, neg_div, neg_neg]
    rw [← hval, ← integral_const_mul]
    apply setIntegral_mono_on hintAbsIoiX (hrpow_int.const_mul (ε / 2)) measurableSet_Ioi
    intro x hx
    have hxpos : (0:ℝ) < x := by simp only [Set.mem_Ioi] at hx; linarith
    have hnn : 0 ≤ x ^ (-s) := Real.rpow_nonneg hxpos.le _
    have hb : |E₂Λ x| ≤ ε / 2 := hXge x (by simp only [Set.mem_Ioi] at hx; linarith)
    gcongr
  have hXpow : X ^ (1 - s) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
  -- Assemble: `(s-1)·∫|E₂Λ|·x^(-s) ≤ (s-1)·B + ε/2`.
  have hbound : (s - 1) * ∫ x in Set.Ioi 1, |E₂Λ x| * x ^ (-s) ≤ (s - 1) * B + ε / 2 := by
    rw [hsplit, mul_add]
    have ht2 : (s - 1) * ∫ x in Set.Ioi X, |E₂Λ x| * x ^ (-s) ≤ ε / 2 := by
      calc (s - 1) * ∫ x in Set.Ioi X, |E₂Λ x| * x ^ (-s)
          ≤ (s - 1) * ((ε / 2) * (X ^ (1 - s) / (s - 1))) :=
            mul_le_mul_of_nonneg_left hp2 hsm1.le
        _ = (ε / 2) * X ^ (1 - s) := by
              have hne : s - 1 ≠ 0 := by linarith
              field_simp
        _ ≤ (ε / 2) * 1 := by gcongr
        _ = ε / 2 := mul_one _
    have ht1 : (s - 1) * ∫ x in Set.Ioc 1 X, |E₂Λ x| * x ^ (-s) ≤ (s - 1) * B :=
      mul_le_mul_of_nonneg_left hp1 hsm1.le
    linarith
  -- `|(s-1)·∫ E₂Λ·x^(-s)| ≤ (s-1)·∫|E₂Λ|·x^(-s)`.
  have habs_le : |(s - 1) * ∫ x in Set.Ioi 1, E₂Λ x * x ^ (-s)|
      ≤ (s - 1) * ∫ x in Set.Ioi 1, |E₂Λ x| * x ^ (-s) := by
    rw [abs_mul, abs_of_pos hsm1]
    gcongr
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
    simp only [Set.mem_Ioi] at hx
    change ‖E₂Λ x * x ^ (-s)‖ = |E₂Λ x| * x ^ (-s)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
  rw [Real.dist_eq, sub_zero]
  -- `(s-1)·B + ε/2 < ε` since `s - 1 < ε/2/(B+1)`.
  have hfin : (s - 1) * B + ε / 2 < ε := by
    have hlt : s - 1 < ε / 2 / (B + 1) := lt_of_lt_of_le hs1 (min_le_right _ _)
    have hBp : 0 < B + 1 := by linarith
    have h1 : (s - 1) * B ≤ (s - 1) * (B + 1) := by nlinarith
    have h2 : (s - 1) * (B + 1) < (ε / 2 / (B + 1)) * (B + 1) := mul_lt_mul_of_pos_right hlt hBp
    have h3 : (ε / 2 / (B + 1)) * (B + 1) = ε / 2 := by field_simp
    linarith
  calc |(s - 1) * ∫ x in Set.Ioi 1, E₂Λ x * x ^ (-s)|
      ≤ (s - 1) * ∫ x in Set.Ioi 1, |E₂Λ x| * x ^ (-s) := habs_le
    _ ≤ (s - 1) * B + ε / 2 := hbound
    _ < ε := hfin

end

theorem deriv_gamma_add_γ_eq_zero : deriv Gamma 1 + γ = 0 := by
  -- For `s > 1`, `log_zeta_eq` rearranges to a constant identity.
  have key : ∀ s : ℝ, 1 < s →
      (Real.log (riemannZeta (s:ℂ)).re + Real.log (s - 1))
        - (s - 1) * ∫ x in Set.Ioi 1, E₂Λ x * x ^ (-s) = deriv Gamma 1 + γ := by
    intro s hs
    have h := log_zeta_eq s hs
    linarith
  -- The LHS is eventually constant, so its limit is that constant.
  have hconst : Filter.Tendsto
      (fun s : ℝ => (Real.log (riemannZeta (s:ℂ)).re + Real.log (s - 1))
        - (s - 1) * ∫ x in Set.Ioi 1, E₂Λ x * x ^ (-s))
      (nhdsWithin 1 (Set.Ioi 1)) (nhds (deriv Gamma 1 + γ)) := by
    refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (key s hs).symm
  -- But the same function tends to `0 - 0` by the two limit lemmas.
  have hlim := log_zeta_limit.sub sub_one_mul_integral_E₂Λ_tendsto
  rw [sub_zero] at hlim
  exact tendsto_nhds_unique hconst hlim

theorem γ.eq_eulerMascheroni : γ = eulerMascheroniConstant := by
  linarith [Real.eulerMascheroniConstant_eq_neg_deriv, deriv_gamma_add_γ_eq_zero]

theorem sum_mangoldt_div_log_eq (x : ℝ) : ∑ d ∈ Ioc 0 ⌊ x ⌋₊, (Λ d) / (d * log d) = log (log x) + eulerMascheroniConstant + E₂Λ x := by
    grind [γ.eq_eulerMascheroni]

end TernaryGoldbach.PNTMertens

-- ==== RSBounds.BacklundRightArc ====

/-!
# Convexity and quadrature for Backlund's right semicircle

Backlund (1918), p. 373, uses the convexity of
`θ ↦ log ζ(5/4 + 1.32 cos θ)` to bound its integral by trapezoids.
The logarithmic Dirichlet series is reused from the existing Mertens module;
all coefficients are nonnegative. The quadrature theorem below only requires
convexity and continuity, not numerical differentiation or a remainder bound.
-/

open Real Complex Set Filter MeasureTheory Finset ArithmeticFunction
open scoped Topology BigOperators

namespace TernaryGoldbach.RSBounds.BacklundRightArc

noncomputable def logZeta (σ : ℝ) : ℝ := Real.log ‖riemannZeta (σ : ℂ)‖
noncomputable def logCoeff (n : ℕ) : ℝ := Λ n / Real.log n

lemma logCoeff_nonneg (n : ℕ) : 0 ≤ logCoeff n :=
  div_nonneg vonMangoldt_nonneg (Real.log_natCast_nonneg n)

lemma logCoeff_le_one (n : ℕ) : logCoeff n ≤ 1 := by
  by_cases hn : n ≤ 1
  · interval_cases n <;> norm_num [logCoeff]
  have hl : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  exact (div_le_one hl).mpr vonMangoldt_le_log

lemma summable_logCoeff {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun n : ℕ => logCoeff n * (n : ℝ) ^ (-σ)) := by
  apply Summable.of_nonneg_of_le (fun n => mul_nonneg (logCoeff_nonneg n) (Real.rpow_nonneg (Nat.cast_nonneg n) _))
    (fun n => ?_) (Real.summable_nat_rpow.mpr (show -σ < -1 by linarith))
  exact mul_le_of_le_one_left (Real.rpow_nonneg (Nat.cast_nonneg n) _) (logCoeff_le_one n)

lemma logZeta_eq_tsum {σ : ℝ} (hσ : 1 < σ) :
    logZeta σ = ∑' n : ℕ, logCoeff n * (n : ℝ) ^ (-σ) := by
  have he : riemannZeta (σ : ℂ) = ((riemannZeta (σ : ℂ)).re : ℂ) := by
    apply Complex.ext <;> simp [riemannZeta_im_eq_zero_of_one_lt hσ]
  unfold logZeta
  rw [he, Complex.norm_of_nonneg (riemannZeta_re_pos_of_one_lt hσ).le,
    TernaryGoldbach.PNTMertens.log_zeta_eq_sum σ hσ]
  apply tsum_congr
  intro n
  rw [logCoeff, Real.rpow_neg (Nat.cast_nonneg n)]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

lemma logZeta_nonneg {σ : ℝ} (hσ : 1 < σ) : 0 ≤ logZeta σ := by
  rw [logZeta_eq_tsum hσ]
  exact tsum_nonneg (fun n => mul_nonneg (logCoeff_nonneg n) (Real.rpow_nonneg (Nat.cast_nonneg n) _))

lemma convexOn_logZeta : ConvexOn ℝ (Ioi 1) logZeta := by
  refine ⟨convex_Ioi 1, ?_⟩
  intro x hx y hy a b ha hb hab
  have hz : 1 < a • x + b • y := (convex_Ioi 1) hx hy ha hb hab
  rw [logZeta_eq_tsum hx, logZeta_eq_tsum hy, logZeta_eq_tsum hz]
  simp only [smul_eq_mul]
  rw [← tsum_mul_left, ← tsum_mul_left,
    ← Summable.tsum_add ((summable_logCoeff hx).mul_left a) ((summable_logCoeff hy).mul_left b)]
  apply (summable_logCoeff hz).tsum_le_tsum _
    (((summable_logCoeff hx).mul_left a).add ((summable_logCoeff hy).mul_left b))
  intro n
  by_cases hn : n = 0
  · simp [hn, logCoeff]
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hh := convexOn_exp.2 (mem_univ (-x * Real.log n))
    (mem_univ (-y * Real.log n)) ha hb hab
  simp only [smul_eq_mul] at hh ⊢
  rw [Real.rpow_def_of_pos hn0, Real.rpow_def_of_pos hn0, Real.rpow_def_of_pos hn0]
  have he : Real.log (n : ℝ) * -(a * x + b * y) =
      a * (-x * Real.log n) + b * (-y * Real.log n) := by ring
  rw [he, show Real.log (n : ℝ) * -x = -x * Real.log n by ring,
    show Real.log (n : ℝ) * -y = -y * Real.log n by ring]
  have hm := mul_le_mul_of_nonneg_left hh (logCoeff_nonneg n)
  nlinarith [hm]

lemma antitoneOn_logZeta : AntitoneOn logZeta (Ioi 1) := by
  intro x hx y hy hxy
  rw [logZeta_eq_tsum hx, logZeta_eq_tsum hy]
  apply (summable_logCoeff hy).tsum_le_tsum _ (summable_logCoeff hx)
  intro n
  by_cases hn : n = 0
  · simp [hn, logCoeff]
  apply mul_le_mul_of_nonneg_left _ (logCoeff_nonneg n)
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hn)) (by linarith)

lemma continuousOn_logZeta : ContinuousOn logZeta (Ioi 1) := by
  intro σ hσ
  change 1 < σ at hσ
  unfold logZeta
  apply ContinuousWithinAt.log
  · apply ContinuousWithinAt.norm
    exact ((differentiableAt_riemannZeta (by
      intro he
      have hh := congrArg Complex.re he
      simp only [Complex.ofReal_re, Complex.one_re] at hh
      linarith [hσ])).continuousAt.comp Complex.continuous_ofReal.continuousAt).continuousWithinAt
  · exact norm_ne_zero_iff.mpr (riemannZeta_ne_zero_of_one_lt_re (by simpa using hσ))

noncomputable def arcFunction (θ : ℝ) : ℝ := logZeta (5 / 4 + (33 / 25) * Real.cos θ)

lemma arc_sigma_gt_one {θ : ℝ} (hθ : θ ∈ Icc 0 (Real.pi / 2)) :
    1 < 5 / 4 + (33 / 25) * Real.cos θ := by
  have hc := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩
  linarith

lemma arcFunction_nonneg {θ : ℝ} (hθ : θ ∈ Icc 0 (Real.pi / 2)) : 0 ≤ arcFunction θ :=
  logZeta_nonneg (arc_sigma_gt_one hθ)

lemma convexOn_arcFunction : ConvexOn ℝ (Icc 0 (Real.pi / 2)) arcFunction := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro x hx y hy a b ha hb hab
  have hz : a • x + b • y ∈ Icc 0 (Real.pi / 2) := (convex_Icc _ _) hx hy ha hb hab
  have hc := strictConcaveOn_cos_Icc.concaveOn.2
    (show x ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) by constructor <;> linarith [hx.1, hx.2, Real.pi_pos])
    (show y ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) by constructor <;> linarith [hy.1, hy.2, Real.pi_pos])
    ha hb hab
  have hsx := arc_sigma_gt_one hx
  have hsy := arc_sigma_gt_one hy
  have hsz := arc_sigma_gt_one hz
  have hsmix : 1 < a * (5 / 4 + (33 / 25) * Real.cos x) +
      b * (5 / 4 + (33 / 25) * Real.cos y) := by
    have hh := (convex_Ioi (1 : ℝ)) hsx hsy ha hb hab
    simpa only [smul_eq_mul, Set.mem_Ioi] using hh
  have hsm : a * (5 / 4 + (33 / 25) * Real.cos x) +
      b * (5 / 4 + (33 / 25) * Real.cos y) ≤
      5 / 4 + (33 / 25) * Real.cos (a • x + b • y) := by
    simp only [smul_eq_mul] at hc ⊢
    nlinarith
  have ha1 := antitoneOn_logZeta hsmix hsz hsm
  have ha2 := convexOn_logZeta.2 hsx hsy ha hb hab
  simpa only [arcFunction, smul_eq_mul] using ha1.trans ha2

lemma continuousOn_arcFunction : ContinuousOn arcFunction (Icc 0 (Real.pi / 2)) :=
  continuousOn_logZeta.comp (by fun_prop) (fun _ hx => arc_sigma_gt_one hx)

/-- The convex trapezoid bound on a single unit interval. -/
lemma integral_unit_le_trapezoid {f : ℝ → ℝ} {a : ℝ}
    (hf : ConvexOn ℝ (Icc a (a + 1)) f) (hc : ContinuousOn f (Icc a (a + 1))) :
    (∫ x in a..a + 1, f x) ≤ (f a + f (a + 1)) / 2 := by
  let L : ℝ → ℝ := fun x => (a + 1 - x) * f a + (x - a) * f (a + 1)
  have hL : Continuous L := by dsimp [L]; fun_prop
  have hpoint : ∀ x ∈ Icc a (a + 1), f x ≤ L x := by
    intro x hx
    have hh := hf.2 (show a ∈ Icc a (a + 1) by constructor <;> linarith)
      (show a + 1 ∈ Icc a (a + 1) by constructor <;> linarith)
      (show 0 ≤ a + 1 - x by linarith [hx.2]) (show 0 ≤ x - a by linarith [hx.1])
      (show (a + 1 - x) + (x - a) = 1 by ring)
    simpa only [smul_eq_mul, show (a + 1 - x) * a + (x - a) * (a + 1) = x by ring] using hh
  have hi := intervalIntegral.integral_mono_on (μ := volume) (by linarith : a ≤ a + 1)
    (hc.intervalIntegrable_of_Icc (by linarith)) (hL.intervalIntegrable a (a + 1)) hpoint
  have he : (∫ x in a..a + 1, L x) = (f a + f (a + 1)) / 2 := by
    dsimp [L]
    rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop) (by apply Continuous.intervalIntegrable; fun_prop),
      intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop) (by apply Continuous.intervalIntegrable; fun_prop),
      intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop) (by apply Continuous.intervalIntegrable; fun_prop),
      intervalIntegral.integral_const, intervalIntegral.integral_const,
      integral_id]
    simp only [smul_eq_mul]
    ring
  exact hi.trans_eq he

/-- Uniform trapezoids bound the integral of any continuous convex function. -/
lemma integral_nat_le_trapezoids {f : ℝ → ℝ} {N : ℕ}
    (hf : ConvexOn ℝ (Icc 0 (N : ℝ)) f) (hc : ContinuousOn f (Icc 0 (N : ℝ))) :
    (∫ x in (0 : ℝ)..N, f x) ≤
      ∑ i ∈ Finset.range N, (f i + f ((i : ℝ) + 1)) / 2 := by
  have hi (i : ℕ) (hi : i < N) : Icc (i : ℝ) (i + 1) ⊆ Icc 0 (N : ℝ) := by
    apply Set.Icc_subset_Icc (Nat.cast_nonneg i)
    exact_mod_cast (show i + 1 ≤ N by omega)
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (f := f) (μ := volume)
    (a := fun i : ℕ => (i : ℝ)) (n := N) (fun i hi' =>
      (hc.mono (by simpa only [Nat.cast_add, Nat.cast_one] using hi i hi')).intervalIntegrable_of_Icc
        (by exact_mod_cast Nat.le_succ i))
  simp only [Nat.cast_zero] at hsum
  rw [← hsum]
  apply Finset.sum_le_sum
  intro i hi'
  simpa only [Nat.cast_add, Nat.cast_one] using integral_unit_le_trapezoid
    (hf.subset (hi i (Finset.mem_range.mp hi')) (convex_Icc _ _))
    (hc.mono (hi i (Finset.mem_range.mp hi')))

/-- The sixteen-panel trapezoidal upper bound, normalized as in Backlund. -/
lemma right_arc_le_samples :
    (∫ θ in (0 : ℝ)..Real.pi / 2, arcFunction θ) / (2 * Real.pi) ≤
      (∑ i ∈ Finset.range 16,
        (arcFunction (Real.pi / 32 * i) + arcFunction (Real.pi / 32 * ((i : ℝ) + 1))) / 2) / 64 := by
  let F : ℝ → ℝ := fun x => arcFunction (Real.pi / 32 * x)
  have hmem {x : ℝ} (hx : x ∈ Icc 0 (16 : ℝ)) : Real.pi / 32 * x ∈ Icc 0 (Real.pi / 2) := by
    rcases hx with ⟨hx0, hx16⟩
    constructor
    · exact mul_nonneg (by positivity) hx0
    · nlinarith [mul_le_mul_of_nonneg_left hx16 Real.pi_pos.le]
  have hF : ConvexOn ℝ (Icc 0 (16 : ℝ)) F := by
    refine ⟨convex_Icc _ _, ?_⟩
    intro x hx y hy a b ha hb hab
    have hh := convexOn_arcFunction.2 (hmem hx) (hmem hy) ha hb hab
    simpa only [F, smul_eq_mul, mul_add, mul_assoc, mul_left_comm] using hh
  have hc : ContinuousOn F (Icc 0 (16 : ℝ)) :=
    continuousOn_arcFunction.comp (by fun_prop) (fun _ hx => hmem hx)
  have hi := integral_nat_le_trapezoids (N := 16) hF hc
  have he := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 16) arcFunction (Real.pi / 32)
  norm_num only [smul_eq_mul, mul_zero, show Real.pi / 32 * 16 = Real.pi / 2 by ring] at he
  rw [← he]
  rw [show (Real.pi / 32) * (∫ x in (0 : ℝ)..16, F x) / (2 * Real.pi)
        = (∫ x in (0 : ℝ)..16, F x) / 64 by
      field_simp [Real.pi_ne_zero]
      ring]
  exact div_le_div_of_nonneg_right hi (by norm_num)

end TernaryGoldbach.RSBounds.BacklundRightArc

-- ==== RSBounds.BacklundRightArcNumericsBase ====

/-! Rational certificates for cosine lower bounds and real zeta upper bounds. -/

open Real Complex Finset MeasureTheory
open TernaryGoldbach.RSBounds.CenterNumerics

namespace TernaryGoldbach.RSBounds.BacklundRightArc

def cosDoubleCheck (D : ℕ) (a : ℤ) : List ℤ → Bool
  | [] => true
  | b :: bs => decide (0 ≤ a ∧ b * D ≤ 2 * a ^ 2 - (D : ℤ) ^ 2) && cosDoubleCheck D b bs

def cosEnd (a : ℤ) : List ℤ → ℤ
  | [] => a
  | b :: bs => cosEnd b bs

lemma cosDoubleCheck_sound {D : ℕ} (hD : 0 < D) {a : ℤ} {θ : ℝ} {bs : List ℤ}
    (ha : (a : ℝ) / D ≤ Real.cos θ) (hc : cosDoubleCheck D a bs = true) :
    ((cosEnd a bs : ℤ) : ℝ) / D ≤ Real.cos ((2 : ℝ) ^ bs.length * θ) := by
  have hD0 : (0 : ℝ) < D := by exact_mod_cast hD
  induction bs generalizing a θ with
  | nil => simpa [cosEnd] using ha
  | cons b bs ih =>
    simp only [cosDoubleCheck, Bool.and_eq_true, decide_eq_true_eq] at hc
    have ha0 : (0 : ℝ) ≤ a := by exact_mod_cast hc.1.1
    have hb : (b : ℝ) * D ≤ 2 * (a : ℝ) ^ 2 - (D : ℝ) ^ 2 := by exact_mod_cast hc.1.2
    have hb' : (b : ℝ) / D ≤ 2 * ((a : ℝ) / D) ^ 2 - 1 := by
      have hD : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD0
      field_simp [hD.ne']
      linarith [hb]
    have hnext : (b : ℝ) / D ≤ Real.cos (2 * θ) := by
      rw [Real.cos_two_mul]
      have hsq : ((a : ℝ) / D) ^ 2 ≤ Real.cos θ ^ 2 :=
        pow_le_pow_left₀ (div_nonneg ha0 hD0.le) ha 2
      linarith
    have hh := ih hnext hc.2
    simpa only [cosEnd, List.length_cons, pow_succ, mul_assoc] using hh

lemma cos_initial_lower {θ X c : ℝ} (hθ : 0 ≤ θ) (hθX : θ ≤ X)
    (hc : c ≤ 1 - X ^ 2 / 2) : c ≤ Real.cos θ := by
  have hs : θ ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ hθ hθX 2
  linarith [Real.one_sub_sq_div_two_le_cos (x := θ)]

lemma sigma_sample_lower_of_cos_cert {i p : ℕ} {a : ℤ} {bs : List ℤ}
    (hlen : bs.length = 8) (hc : cosDoubleCheck 1000000000000 a bs = true)
    (hinit : (a : ℝ) / 1000000000000 ≤
      1 - ((3.141593 : ℝ) * i / 8192) ^ 2 / 2)
    (hfinal : (p : ℝ) / 64 ≤ 5 / 4 + (33 / 25) *
      ((cosEnd a bs : ℤ) : ℝ) / 1000000000000) :
    (p : ℝ) / 64 ≤ 5 / 4 + (33 / 25) * Real.cos (Real.pi / 32 * i) := by
  have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have hθ : Real.pi * i / 8192 ≤ (3.141593 : ℝ) * i / 8192 := by
    gcongr
    exact Real.pi_lt_d6.le
  have hs := cos_initial_lower (show 0 ≤ Real.pi * i / 8192 by positivity) hθ hinit
  have he := cosDoubleCheck_sound (by norm_num : 0 < 1000000000000) hs hc
  rw [hlen, show (2 : ℝ) ^ 8 * (Real.pi * i / 8192) = Real.pi / 32 * i by ring] at he
  nlinarith

/-- Turn finite integer root checks and the integral-test tail into a
logarithmic zeta bound. The final comparison is against a positive Taylor
polynomial for the exponential, so no floating-point evaluation is trusted. -/
lemma logZeta_le_of_root_cert {p : ℕ} (hp : 64 < p) {bs : List ℕ}
    (hlen : bs.length = 16) (hc : rootCheck p 64 100000000 1 bs = true)
    {bTail : ℕ} (hTail : 100000000 ^ 64 ≤ bTail ^ 64 * 16 ^ (p - 64))
    {B : ℝ} (hB : 0 ≤ B)
    (hnum : ((bs.sum + 16 : ℕ) : ℝ) / 100000000 +
      ((bTail : ℝ) / 100000000) / ((p : ℝ) / 64 - 1) ≤
      ∑ i ∈ Finset.range 16, B ^ i / (i.factorial : ℝ)) :
    logZeta ((p : ℝ) / 64) ≤ B := by
  have hpR : (64 : ℝ) < p := by exact_mod_cast hp
  have hs : 1 < (p : ℝ) / 64 := by linarith
  have hpart := (rootCheck_sound (by norm_num : 0 < 1) (by norm_num : 0 < 64)
    (by norm_num : 0 < 100000000) hc).2
  rw [hlen] at hpart
  have ht := zeta_tail_upper hs (N := 16) (by norm_num)
  have hroot := root_upper (n := 16) (p := p - 64) (k := 64)
    (D := 100000000) (b := bTail) (by norm_num) (by norm_num) (by norm_num) hTail
  have he : 1 - (p : ℝ) / 64 = -((p - 64 : ℕ) : ℝ) / 64 := by
    rw [Nat.cast_sub hp.le]
    push_cast
    ring
  rw [he] at ht
  have hz : ‖riemannZeta (((p : ℝ) / 64 : ℝ) : ℂ)‖ ≤ Real.exp B := by
    refine ht.trans ((add_le_add hpart (div_le_div_of_nonneg_right hroot (by linarith))).trans ?_)
    exact hnum.trans (Real.sum_le_exp_of_nonneg hB 16)
  unfold logZeta
  have hn : 0 < ‖riemannZeta (((p : ℝ) / 64 : ℝ) : ℂ)‖ :=
    norm_pos_iff.mpr (riemannZeta_ne_zero_of_one_lt_re (by simpa using hs))
  simpa only [Real.log_exp] using Real.log_le_log hn hz

end TernaryGoldbach.RSBounds.BacklundRightArc

-- ==== RSBounds.BacklundRightArcNumerics ====

/-! Generated rational certificates for 17 quadrature nodes.
All roots, cosine recurrences, and exponential Taylor comparisons are checked
by the Lean kernel. The generating Python calculation is not trusted. -/
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

open Finset
namespace TernaryGoldbach.RSBounds.BacklundRightArc

private def roots_0 : List ℕ := [100000000, 16928194, 5989309, 2865637, 1617667, 1013882, 683024, 485100, 358718, 273841, 214501, 171631, 139804, 115623, 96887, 82118]

private theorem log_sample_0 : logZeta (164 / 64) ≤ (276700 : ℝ) / 1000000 := by
  apply logZeta_le_of_root_cert (p := 164) (bs := roots_0) (bTail := 1313901)
  · norm_num
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · norm_num
  · norm_num [roots_0, Finset.sum_range_succ]

private theorem sigma_sample_0 : (164 : ℝ) / 64 ≤
    5 / 4 + (33 / 25) * Real.cos (Real.pi / 32 * 0) := by
  have h := sigma_sample_lower_of_cos_cert (i := 0) (p := 164)
    (a := 1000000000000) (bs := [1000000000000, 1000000000000, 1000000000000, 1000000000000, 1000000000000, 1000000000000, 1000000000000, 1000000000000])
    (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num [cosEnd])
  simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] using h

private def roots_1 : List ℕ := [100000000, 16928194, 5989309, 2865637, 1617667, 1013882, 683024, 485100, 358718, 273841, 214501, 171631, 139804, 115623, 96887, 82118]

private theorem log_sample_1 : logZeta (164 / 64) ≤ (276700 : ℝ) / 1000000 := by
  apply logZeta_le_of_root_cert (p := 164) (bs := roots_1) (bTail := 1313901)
  · norm_num
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · norm_num
  · norm_num [roots_1, Finset.sum_range_succ]

private theorem sigma_sample_1 : (164 : ℝ) / 64 ≤
    5 / 4 + (33 / 25) * Real.cos (Real.pi / 32 * 1) := by
  have h := sigma_sample_lower_of_cos_cert (i := 1) (p := 164)
    (a := 999999926465) (bs := [999999705860, 999998823440, 999995293762, 999981175092, 999924701076, 999698815643, 998795443996, 995184677894])
    (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num [cosEnd])
  simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] using h

private def roots_2 : List ℕ := [100000000, 17298873, 6198503, 2992510, 1701109, 1072271, 725847, 517670, 384214, 294272, 231193, 185490, 151471, 125563, 105443, 89551]

private theorem log_sample_2 : logZeta (162 / 64) ≤ (285253 : ℝ) / 1000000 := by
  apply logZeta_le_of_root_cert (p := 162) (bs := roots_2) (bTail := 1432819)
  · norm_num
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · norm_num
  · norm_num [roots_2, Finset.sum_range_succ]

private theorem sigma_sample_2 : (162 : ℝ) / 64 ≤
    5 / 4 + (33 / 25) * Real.cos (Real.pi / 32 * 2) := by
  have h := sigma_sample_lower_of_cos_cert (i := 2) (p := 162)
    (a := 999999705862) (bs := [999998823448, 999995293794, 999981175220, 999924701588, 999698817691, 998795452185, 995184710610, 980785216463])
    (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num [cosEnd])
  simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] using h

private def roots_3 : List ℕ := [100000000, 17677669, 6415002, 3125000, 1788854, 1134023, 771356, 552427, 411522, 316227, 249182, 200468, 164112, 136357, 114755, 97656]

private theorem log_sample_3 : logZeta (160 / 64) ≤ (294135 : ℝ) / 1000000 := by
  apply logZeta_le_of_root_cert (p := 160) (bs := roots_3) (bTail := 1562500)
  · norm_num
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · norm_num
  · norm_num [roots_3, Finset.sum_range_succ]

private theorem sigma_sample_3 : (160 : ℝ) / 64 ≤
    5 / 4 + (33 / 25) * Real.cos (Real.pi / 32 * 3) := by
  have h := sigma_sample_lower_of_cos_cert (i := 3) (p := 160)
    (a := 999999338191) (bs := [999997352764, 999989411070, 999957644504, 999830581603, 999322383817, 997290453595, 989176497663, 956940287057])
    (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num [cosEnd])
  simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] using h

private def roots_4 : List ℕ := [100000000, 18064760, 6639064, 3263355, 1881125, 1199331, 819717, 589517, 440771, 339820, 268572, 216656, 177808, 148080, 124889, 106494]

private theorem log_sample_4 : logZeta (158 / 64) ≤ (303361 : ℝ) / 1000000 := by
  apply logZeta_le_of_root_cert (p := 158) (bs := roots_4) (bTail := 1703919)
  · norm_num
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · norm_num
  · norm_num [roots_4, Finset.sum_range_succ]

private theorem sigma_sample_4 : (158 : ℝ) / 64 ≤
    5 / 4 + (33 / 25) * Real.cos (Real.pi / 32 * 4) := by
  have h := sigma_sample_lower_of_cos_cert (i := 4) (p := 158)
    (a := 999998823451) (bs := [999995293806, 999981175268, 999924701780, 999698818459, 998795455256, 995184722880, 980785265307, 923879473286])
    (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num [cosEnd])
  simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] using h

private def roots_5 : List ℕ := [100000000, 18864555, 7110939, 3558714, 2080192, 1341447, 925726, 671335, 505654, 392418, 311995, 253058, 208724, 174634, 147921, 126644]

private theorem log_sample_5 : logZeta (154 / 64) ≤ (322917 : ℝ) / 1000000 := by
  apply logZeta_le_of_root_cert (p := 154) (bs := roots_5) (bTail := 2026312)
  · norm_num
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · norm_num
  · norm_num [roots_5, Finset.sum_range_succ]

private theorem sigma_sample_5 : (154 : ℝ) / 64 ≤
    5 / 4 + (33 / 25) * Real.cos (Real.pi / 32 * 5) := by
  have h := sigma_sample_lower_of_cos_cert (i := 5) (p := 154)
    (a := 999998161642) (bs := [999992646574, 999970586404, 999882347346, 999529417068, 998118111168, 992479527683, 970031225739, 881921157817])
    (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num [cosEnd])
  simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] using h

private def roots_6 : List ℕ := [100000000, 19699760, 7616352, 3880805, 2300324, 1500403, 1045445, 764509, 580088, 453158, 362439, 295575, 245016, 205950, 175200, 150606]

private theorem log_sample_6 : logZeta (150 / 64) ≤ (344080 : ℝ) / 1000000 := by
  apply logZeta_le_of_root_cert (p := 150) (bs := roots_6) (bTail := 2409705)
  · norm_num
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · norm_num
  · norm_num [roots_6, Finset.sum_range_succ]

private theorem sigma_sample_6 : (150 : ℝ) / 64 ≤
    5 / 4 + (33 / 25) * Real.cos (Real.pi / 32 * 6) := by
  have h := sigma_sample_lower_of_cos_cert (i := 6) (p := 150)
    (a := 999997352765) (bs := [999989411074, 999957644520, 999830581667, 999322384073, 997290454618, 989176501744, 956940303204, 831469487792])
    (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num [cosEnd])
  simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] using h

private def roots_7 : List ℕ := [100000000, 20795957, 8298931, 4324718, 2608531, 1725842, 1217095, 899366, 688722, 542469, 437113, 358905, 299379, 253106, 216480, 187031]

private theorem log_sample_7 : logZeta (145 / 64) ≤ (373068 : ℝ) / 1000000 := by
  apply logZeta_le_of_root_cert (p := 145) (bs := roots_7) (bTail := 2992511)
  · norm_num
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · norm_num
  · norm_num [roots_7, Finset.sum_range_succ]

private theorem sigma_sample_7 : (145 : ℝ) / 64 ≤
    5 / 4 + (33 / 25) * Real.cos (Real.pi / 32 * 7) := by
  have h := sigma_sample_lower_of_cos_cert (i := 7) (p := 145)
    (a := 999996396819) (bs := [999985587301, 999942349619, 999769405123, 999077726839, 996312608531, 985277627835, 941544007824, 773010237338])
    (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num [cosEnd])
  simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] using h

private def roots_8 : List ℕ := [100000000, 22192206, 9199246, 4924940, 3033363, 2041515, 1460671, 1092952, 846261, 673170, 547299, 453057, 380762, 324155, 279046, 242550]

private theorem log_sample_8 : logZeta (139 / 64) ≤ (412130 : ℝ) / 1000000 := by
  apply logZeta_le_of_root_cert (p := 139) (bs := roots_8) (bTail := 3880806)
  · norm_num
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · norm_num
  · norm_num [roots_8, Finset.sum_range_succ]

private theorem sigma_sample_8 : (139 : ℝ) / 64 ≤
    5 / 4 + (33 / 25) * Real.cos (Real.pi / 32 * 8) := by
  have h := sigma_sample_lower_of_cos_cert (i := 8) (p := 139)
    (a := 999995293804) (bs := [999981175260, 999924701748, 999698818331, 998795454744, 995184720834, 980785257162, 923879441332, 707106444231])
    (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num [cosEnd])
  simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] using h

private def roots_9 : List ℕ := [100000000, 23682199, 10197234, 5608465, 3527385, 2414929, 1752994, 1328208, 1039835, 835362, 685260, 571908, 484268, 415147, 359695, 314548]

private theorem log_sample_9 : logZeta (133 / 64) ≤ (456702 : ℝ) / 1000000 := by
  apply logZeta_le_of_root_cert (p := 133) (bs := roots_9) (bTail := 5032783)
  · norm_num
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · norm_num
  · norm_num [roots_9, Finset.sum_range_succ]

private theorem sigma_sample_9 : (133 : ℝ) / 64 ≤
    5 / 4 + (33 / 25) * Real.cos (Real.pi / 32 * 9) := by
  have h := sigma_sample_lower_of_cos_cert (i := 9) (p := 133)
    (a := 999994043721) (bs := [999976174954, 999904700951, 999618821967, 998475578461, 993906961566, 975702096498, 903989162221, 634392810826])
    (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num [cosEnd])
  simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] using h

private def roots_10 : List ℕ := [100000000, 25547428, 11499197, 6526711, 4206324, 2937749, 2168768, 1667406, 1322315, 1074607, 890754, 750519, 641097, 554064, 483693, 425979]

private theorem log_sample_10 : logZeta (126 / 64) ≤ (517200 : ℝ) / 1000000 := by
  apply logZeta_le_of_root_cert (p := 126) (bs := roots_10) (bTail := 6815674)
  · norm_num
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · norm_num
  · norm_num [roots_10, Finset.sum_range_succ]

private theorem sigma_sample_10 : (126 : ℝ) / 64 ≤
    5 / 4 + (33 / 25) * Real.cos (Real.pi / 32 * 10) := by
  have h := sigma_sample_lower_of_cos_cert (i := 10) (p := 126)
    (a := 999992646570) (bs := [999970586388, 999882347282, 999529416812, 998118110145, 992479523598, 970031209522, 881921094893, 555569635234])
    (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num [cosEnd])
  simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] using h

private def roots_11 : List ℕ := [100000000, 27559564, 12967392, 7595295, 5015943, 3573756, 2683155, 2093230, 1681532, 1382372, 1157871, 984911, 848714, 739465, 650437, 576885]

private theorem log_sample_11 : logZeta (119 / 64) ≤ (589182 : ℝ) / 1000000 := by
  apply logZeta_le_of_root_cert (p := 119) (bs := roots_11) (bTail := 9230164)
  · norm_num
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · norm_num
  · norm_num [roots_11, Finset.sum_range_succ]

private theorem sigma_sample_11 : (119 : ℝ) / 64 ≤
    5 / 4 + (33 / 25) * Real.cos (Real.pi / 32 * 11) := by
  have h := sigma_sample_lower_of_cos_cert (i := 11) (p := 119)
    (a := 999991102349) (bs := [999964409554, 999857640749, 999430603528, 997723062536, 990902619032, 963776000808, 857728359466, 471395877264])
    (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num [cosEnd])
  simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] using h

private def roots_12 : List ℕ := [100000000, 29730177, 14623044, 8838834, 5981395, 4347457, 3319544, 2627801, 2138334, 1778279, 1505091, 1292506, 1123567, 986906, 874662, 781250]

private theorem log_sample_12 : logZeta (112 / 64) ≤ (676082 : ℝ) / 1000000 := by
  apply logZeta_le_of_root_cert (p := 112) (bs := roots_12) (bTail := 12500000)
  · norm_num
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · norm_num
  · norm_num [roots_12, Finset.sum_range_succ]

private theorem sigma_sample_12 : (112 : ℝ) / 64 ≤
    5 / 4 + (33 / 25) * Real.cos (Real.pi / 32 * 12) := by
  have h := sigma_sample_lower_of_cos_cert (i := 12) (p := 112)
    (a := 999989411060) (bs := [999957644464, 999830581443, 999322383177, 997290451037, 989176487459, 956940246683, 831469271443, 382682298707])
    (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num [cosEnd])
  simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] using h

private def roots_13 : List ℕ := [100000000, 32420988, 16775596, 10511205, 7314316, 5438814, 4233657, 3407836, 2814206, 2371373, 2031126, 1763317, 1548253, 1372593, 1227020, 1104854]

private theorem log_sample_13 : logZeta (104 / 64) ≤ (800295 : ℝ) / 1000000 := by
  apply logZeta_le_of_root_cert (p := 104) (bs := roots_13) (bTail := 17677670)
  · norm_num
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · norm_num
  · norm_num [roots_13, Finset.sum_range_succ]

private theorem sigma_sample_13 : (104 : ℝ) / 64 ≤
    5 / 4 + (33 / 25) * Real.cos (Real.pi / 32 * 13) := by
  have h := sigma_sample_lower_of_cos_cert (i := 13) (p := 104)
    (a := 999987572703) (bs := [999950291120, 999801169421, 999204756751, 996820291827, 987301388396, 949528063057, 803207085065, 290283242997])
    (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num [cosEnd])
  simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] using h

private def roots_14 : List ℕ := [100000000, 35355339, 19245008, 12500000, 8944271, 6804138, 5399492, 4419417, 3703703, 3162277, 2741012, 2405626, 2133462, 1909008, 1721325, 1562500]

private theorem log_sample_14 : logZeta (96 / 64) ≤ (963201 : ℝ) / 1000000 := by
  apply logZeta_le_of_root_cert (p := 96) (bs := roots_14) (bTail := 25000000)
  · norm_num
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · norm_num
  · norm_num [roots_14, Finset.sum_range_succ]

private theorem sigma_sample_14 : (96 : ℝ) / 64 ≤
    5 / 4 + (33 / 25) * Real.cos (Real.pi / 32 * 14) := by
  have h := sigma_sample_lower_of_cos_cert (i := 14) (p := 96)
    (a := 999985587277) (bs := [999942349523, 999769404739, 999077725304, 996312602397, 985277603390, 941543911483, 773009874501, 195088532152])
    (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num [cosEnd])
  simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] using h

private def roots_15 : List ℕ := [100000000, 38555270, 22077926, 14865088, 10937454, 8512204, 6886367, 5731275, 4874348, 4216965, 3699006, 3281903, 2939868, 2655057, 2414763, 2209708]

private theorem log_sample_15 : logZeta (88 / 64) ≤ (1188266 : ℝ) / 1000000 := by
  apply logZeta_le_of_root_cert (p := 88) (bs := roots_15) (bTail := 35355340)
  · norm_num
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · norm_num
  · norm_num [roots_15, Finset.sum_range_succ]

private theorem sigma_sample_15 : (88 : ℝ) / 64 ≤
    5 / 4 + (33 / 25) * Real.cos (Real.pi / 32 * 15) := by
  have h := sigma_sample_lower_of_cos_cert (i := 15) (p := 88)
    (a := 999983454782) (bs := [999933819675, 999735287459, 998941289981, 995767401657, 983105436405, 932992598178, 740950376509, 98014920897])
    (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num [cosEnd])
  simpa only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] using h

private def roots_16 : List ℕ := [100000000, 42044820, 25327856, 17677669, 13374806, 10649051, 8782687, 7432544, 6415002, 5623413, 4991822, 4477374, 4051079, 3692665, 3387551, 3125000]

private theorem log_sample_16 : logZeta (80 / 64) ≤ (1528345 : ℝ) / 1000000 := by
  apply logZeta_le_of_root_cert (p := 80) (bs := roots_16) (bTail := 50000000)
  · norm_num
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · norm_num
  · norm_num [roots_16, Finset.sum_range_succ]

private theorem sigma_sample_16 : (80 : ℝ) / 64 ≤
    5 / 4 + (33 / 25) * Real.cos (Real.pi / 32 * 16) := by
  rw [show Real.pi / 32 * 16 = Real.pi / 2 by ring, Real.cos_pi_div_two]
  norm_num

noncomputable def sampleP : ℕ → ℕ
  | 0 => 164
  | 1 => 164
  | 2 => 162
  | 3 => 160
  | 4 => 158
  | 5 => 154
  | 6 => 150
  | 7 => 145
  | 8 => 139
  | 9 => 133
  | 10 => 126
  | 11 => 119
  | 12 => 112
  | 13 => 104
  | 14 => 96
  | 15 => 88
  | 16 => 80
  | _ => 80

noncomputable def sampleB : ℕ → ℝ
  | 0 => 276700 / 1000000
  | 1 => 276700 / 1000000
  | 2 => 285253 / 1000000
  | 3 => 294135 / 1000000
  | 4 => 303361 / 1000000
  | 5 => 322917 / 1000000
  | 6 => 344080 / 1000000
  | 7 => 373068 / 1000000
  | 8 => 412130 / 1000000
  | 9 => 456702 / 1000000
  | 10 => 517200 / 1000000
  | 11 => 589182 / 1000000
  | 12 => 676082 / 1000000
  | 13 => 800295 / 1000000
  | 14 => 963201 / 1000000
  | 15 => 1188266 / 1000000
  | 16 => 1528345 / 1000000
  | _ => 0

lemma sampleP_gt_one (i : ℕ) (hi : i ≤ 16) : 1 < (sampleP i : ℝ) / 64 := by
  interval_cases i <;> norm_num [sampleP]

lemma sample_log_bound (i : ℕ) (hi : i ≤ 16) : logZeta ((sampleP i : ℝ) / 64) ≤ sampleB i := by
  interval_cases i
  · exact log_sample_0
  · exact log_sample_1
  · exact log_sample_2
  · exact log_sample_3
  · exact log_sample_4
  · exact log_sample_5
  · exact log_sample_6
  · exact log_sample_7
  · exact log_sample_8
  · exact log_sample_9
  · exact log_sample_10
  · exact log_sample_11
  · exact log_sample_12
  · exact log_sample_13
  · exact log_sample_14
  · exact log_sample_15
  · exact log_sample_16

lemma sample_sigma_lower (i : ℕ) (hi : i ≤ 16) : (sampleP i : ℝ) / 64 ≤
    5 / 4 + (33 / 25) * Real.cos (Real.pi / 32 * i) := by
  interval_cases i
  · simpa only [sampleP, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] using sigma_sample_0
  · simpa only [sampleP, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] using sigma_sample_1
  · simpa only [sampleP, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] using sigma_sample_2
  · simpa only [sampleP, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] using sigma_sample_3
  · simpa only [sampleP, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] using sigma_sample_4
  · simpa only [sampleP, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] using sigma_sample_5
  · simpa only [sampleP, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] using sigma_sample_6
  · simpa only [sampleP, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] using sigma_sample_7
  · simpa only [sampleP, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] using sigma_sample_8
  · simpa only [sampleP, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] using sigma_sample_9
  · simpa only [sampleP, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] using sigma_sample_10
  · simpa only [sampleP, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] using sigma_sample_11
  · simpa only [sampleP, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] using sigma_sample_12
  · simpa only [sampleP, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] using sigma_sample_13
  · simpa only [sampleP, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] using sigma_sample_14
  · simpa only [sampleP, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] using sigma_sample_15
  · simpa only [sampleP, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] using sigma_sample_16

lemma sample_arc_bound (i : ℕ) (hi : i ≤ 16) :
    arcFunction (Real.pi / 32 * i) ≤ sampleB i := by
  have hiR : (i : ℝ) ≤ 16 := by exact_mod_cast hi
  have hmem : Real.pi / 32 * i ∈ Set.Icc 0 (Real.pi / 2) := by
    constructor
    · positivity
    · nlinarith [mul_le_mul_of_nonneg_left hiR Real.pi_pos.le]
  exact (antitoneOn_logZeta (sampleP_gt_one i hi) (arc_sigma_gt_one hmem)
    (sample_sigma_lower i hi)).trans (sample_log_bound i hi)

/-- A certified bound stronger than the printed 0.1367 in Backlund (1918), p. 373. -/
theorem right_arc_integral_lt :
    (∫ θ in (0 : ℝ)..Real.pi / 2, arcFunction θ) / (2 * Real.pi) < 0.1361 := by
  have hs : (∑ i ∈ Finset.range 16,
      (arcFunction (Real.pi / 32 * i) + arcFunction (Real.pi / 32 * ((i : ℝ) + 1))) / 2) ≤
      ∑ i ∈ Finset.range 16, (sampleB i + sampleB (i + 1)) / 2 := by
    apply Finset.sum_le_sum
    intro i hi
    have hi' : i < 16 := Finset.mem_range.mp hi
    have h0 := sample_arc_bound i (by omega)
    have h1 := sample_arc_bound (i + 1) (by omega)
    push_cast at h1
    linarith
  have hn : (∑ i ∈ Finset.range 16, (sampleB i + sampleB (i + 1)) / 2) / 64 < (0.1361 : ℝ) := by
    norm_num [sampleB, Finset.sum_range_succ]
  exact (right_arc_le_samples.trans (div_le_div_of_nonneg_right hs (by norm_num))).trans_lt hn

end TernaryGoldbach.RSBounds.BacklundRightArc

-- ==== RSBounds.BacklundAngularCoefficients ====

/-! Exact angular coefficients in Backlund's circle integral, with radius 1.32. -/

open Real MeasureTheory

namespace TernaryGoldbach.RSBounds.BacklundAngularCoefficients

noncomputable def radius : ℝ := 33 / 25
noncomputable def q : ℝ := Real.log (44 / 25)
noncomputable def alpha : ℝ := Real.arccos (-(25 / 132))
noncomputable def beta : ℝ := Real.arccos (-(125 / 132))
noncomputable def slopeA : ℝ :=
  (radius * Real.sin alpha - (Real.pi - alpha) / 4 +
    radius * Real.sin beta - 5 * (Real.pi - beta) / 4) / (4 * Real.pi * q)
noncomputable def slopeB : ℝ := 1 / (4 * q)
noncomputable def intercept (C : ℝ) : ℝ :=
  C / q - slopeA * Real.log (2 * Real.pi) + Real.log (3.426 : ℝ) / (2 * q) + 1 / 2

lemma q_pos : 0 < q := Real.log_pos (by norm_num)

lemma first_cos_integral :
    (∫ θ in alpha..Real.pi, (radius * Real.cos θ + 1 / 4)) =
      -radius * Real.sin alpha + (Real.pi - alpha) / 4 := by
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop) (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_const_mul, integral_cos, Real.sin_pi,
    intervalIntegral.integral_const]
  simp only [smul_eq_mul]
  ring

lemma second_cos_integral :
    (∫ θ in beta..Real.pi, (radius * Real.cos θ + 5 / 4)) =
      -radius * Real.sin beta + 5 * (Real.pi - beta) / 4 := by
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop) (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_const_mul, integral_cos, Real.sin_pi,
    intervalIntegral.integral_const]
  simp only [smul_eq_mul]
  ring

/-- Exact assembly of the four angular sectors before inserting scalar
estimates. `J` is the right-arc integral divided by `2π`, and `V` the strip
correction. No numerical integral bound is assumed by this identity. -/
lemma angular_integrals_eq (J L H V : ℝ) :
    (2 * Real.pi * J + Real.pi / 2 * H -
      L / 2 * (∫ θ in alpha..Real.pi, (radius * Real.cos θ + 1 / 4)) -
      L / 2 * (∫ θ in beta..Real.pi, (radius * Real.cos θ + 5 / 4)) +
      (beta - alpha) * V) / (2 * Real.pi * q) =
      J / q + slopeA * L + slopeB * H + (beta - alpha) * V / (2 * Real.pi * q) := by
  rw [first_cos_integral, second_cos_integral]
  unfold slopeA slopeB
  field_simp [q_pos.ne', Real.pi_ne_zero]
  ring

end TernaryGoldbach.RSBounds.BacklundAngularCoefficients

-- ==== RSBounds.BacklundCircleMajorantDef ====

/-! The actual piecewise majorant used on Rosser's circle of radius 1.32. -/

namespace TernaryGoldbach.RSBounds.BacklundCircleMajorant

noncomputable def radius : ℝ := 33 / 25

/-- The two positive-part terms encode the critical and left strip slopes.
The correction `V` is needed only for `0 ≤ σ < 1`. -/
noncomputable def scalar (H L V σ : ℝ) : ℝ :=
  if 5 / 4 ≤ σ then Real.log ‖riemannZeta (σ : ℂ)‖
  else H + L / 2 * (max (1 - σ) 0 + max (-σ) 0) +
    if 0 ≤ σ ∧ σ < 1 then V else 0

noncomputable def heightLog (T : ℝ) : ℝ := Real.log (Real.log (T + radius))
noncomputable def powerLog (T : ℝ) : ℝ := Real.log ((T + radius) / (2 * Real.pi))
noncomputable def stripLog (T : ℝ) : ℝ :=
  Real.log ((T - radius) ^ 2 / ((T - radius) ^ 2 - 4))

noncomputable def majorant (T : ℝ) (z : ℂ) : ℝ :=
  scalar (heightLog T) (powerLog T) (stripLog T) z.re

end TernaryGoldbach.RSBounds.BacklundCircleMajorant

-- ==== RSBounds.BacklundAngularAssembly ====

/-!
# Integration of the actual piecewise circle majorant

All four sector formulas are proved from cosine monotonicity. Endpoint jumps
are handled by equality on open intervals, so no continuity across artificial
sector boundaries is assumed.
-/

open Real Set MeasureTheory
open TernaryGoldbach.RSBounds.BacklundRightArc
open TernaryGoldbach.RSBounds.BacklundAngularCoefficients
open TernaryGoldbach.RSBounds.BacklundCircleMajorant (scalar)

namespace TernaryGoldbach.RSBounds.BacklundAngularAssembly

noncomputable def sigma (θ : ℝ) : ℝ := 5 / 4 + radius * Real.cos θ
noncomputable def arc (H L V θ : ℝ) : ℝ := scalar H L V (sigma θ)

lemma half_pi_le_alpha : Real.pi / 2 ≤ alpha := by
  have h := Real.arccos_le_arccos (show -(25 / 132 : ℝ) ≤ 0 by norm_num)
  simpa only [Real.arccos_zero, alpha] using h

lemma alpha_le_beta : alpha ≤ beta :=
  Real.arccos_le_arccos (by norm_num : -(125 / 132 : ℝ) ≤ -(25 / 132))

lemma beta_le_pi : beta ≤ Real.pi := Real.arccos_le_pi _
lemma alpha_le_pi : alpha ≤ Real.pi := alpha_le_beta.trans beta_le_pi
lemma alpha_nonneg : 0 ≤ alpha := Real.arccos_nonneg _
lemma beta_nonneg : 0 ≤ beta := Real.arccos_nonneg _
lemma cos_alpha : Real.cos alpha = -(25 / 132 : ℝ) :=
  Real.cos_arccos (by norm_num) (by norm_num)
lemma cos_beta : Real.cos beta = -(125 / 132 : ℝ) :=
  Real.cos_arccos (by norm_num) (by norm_num)

lemma sigma_gt_one {θ : ℝ} (h0 : 0 ≤ θ) (hα : θ < alpha) : 1 < sigma θ := by
  have h := Real.cos_lt_cos_of_nonneg_of_le_pi h0 alpha_le_pi hα
  rw [cos_alpha] at h
  dsimp [sigma, radius]
  linarith

lemma sigma_lt_one {θ : ℝ} (hπ : θ ≤ Real.pi) (hα : alpha < θ) : sigma θ < 1 := by
  have h := Real.cos_lt_cos_of_nonneg_of_le_pi alpha_nonneg hπ hα
  rw [cos_alpha] at h
  dsimp [sigma, radius]
  linarith

lemma sigma_pos {θ : ℝ} (h0 : 0 ≤ θ) (hβ : θ < beta) : 0 < sigma θ := by
  have h := Real.cos_lt_cos_of_nonneg_of_le_pi h0 beta_le_pi hβ
  rw [cos_beta] at h
  dsimp [sigma, radius]
  linarith

lemma sigma_neg {θ : ℝ} (hπ : θ ≤ Real.pi) (hβ : beta < θ) : sigma θ < 0 := by
  have h := Real.cos_lt_cos_of_nonneg_of_le_pi beta_nonneg hπ hβ
  rw [cos_beta] at h
  dsimp [sigma, radius]
  linarith

lemma sigma_lt_five_fourths {θ : ℝ} (hπ : θ ≤ Real.pi) (hθ : Real.pi / 2 < θ) :
    sigma θ < 5 / 4 := by
  have h := Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity : 0 ≤ Real.pi / 2) hπ hθ
  rw [Real.cos_pi_div_two] at h
  dsimp [sigma, radius]
  linarith

lemma sector_one (H L V : ℝ) {θ : ℝ} (hθ : θ ∈ Ioo 0 (Real.pi / 2)) :
    arc H L V θ = arcFunction θ := by
  have hcos : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hθ.1], hθ.2.le⟩
  have hs : 5 / 4 ≤ sigma θ := by dsimp [sigma, radius]; linarith
  simp only [arc, scalar, if_pos hs]
  rfl

lemma sector_two (H L V : ℝ) {θ : ℝ} (hθ : θ ∈ Ioo (Real.pi / 2) alpha) :
    arc H L V θ = H := by
  have h0 : 0 ≤ θ := by linarith [Real.pi_pos, hθ.1]
  have hπ : θ ≤ Real.pi := hθ.2.le.trans alpha_le_pi
  have hs1 := sigma_gt_one h0 hθ.2
  have hs54 := sigma_lt_five_fourths hπ hθ.1
  have hstrip : ¬(0 ≤ sigma θ ∧ sigma θ < 1) := by intro h; linarith [h.2]
  simp only [arc, scalar, if_neg (not_le.mpr hs54),
    max_eq_right (by linarith : 1 - sigma θ ≤ 0),
    max_eq_right (by linarith : -sigma θ ≤ 0), if_neg hstrip,
    add_zero, zero_add, mul_zero]

lemma sector_three (H L V : ℝ) {θ : ℝ} (hθ : θ ∈ Ioo alpha beta) :
    arc H L V θ = H - L / 2 * (radius * Real.cos θ + 1 / 4) + V := by
  have h0 : 0 ≤ θ := alpha_nonneg.trans hθ.1.le
  have hπ : θ ≤ Real.pi := hθ.2.le.trans beta_le_pi
  have hs0 := sigma_pos h0 hθ.2
  have hs1 := sigma_lt_one hπ hθ.1
  have hs54 : sigma θ < 5 / 4 := by linarith
  have hstrip : 0 ≤ sigma θ ∧ sigma θ < 1 := ⟨hs0.le, hs1⟩
  simp only [arc, scalar, if_neg (not_le.mpr hs54),
    max_eq_left (by linarith : 0 ≤ 1 - sigma θ),
    max_eq_right (by linarith : -sigma θ ≤ 0), if_pos hstrip, add_zero]
  dsimp [sigma]
  ring

lemma sector_four (H L V : ℝ) {θ : ℝ} (hθ : θ ∈ Ioo beta Real.pi) :
    arc H L V θ = H - L / 2 * (radius * Real.cos θ + 1 / 4) -
      L / 2 * (radius * Real.cos θ + 5 / 4) := by
  have hs0 := sigma_neg hθ.2.le hθ.1
  have hs54 : sigma θ < 5 / 4 := by linarith
  have hstrip : ¬(0 ≤ sigma θ ∧ sigma θ < 1) := by intro h; linarith [h.1]
  simp only [arc, scalar, if_neg (not_le.mpr hs54),
    max_eq_left (by linarith : 0 ≤ 1 - sigma θ),
    max_eq_left (by linarith : 0 ≤ -sigma θ), if_neg hstrip, add_zero]
  dsimp [sigma]
  ring

lemma sector_integrable (H L V : ℝ) :
    IntervalIntegrable (arc H L V) volume 0 (Real.pi / 2) ∧
    IntervalIntegrable (arc H L V) volume (Real.pi / 2) alpha ∧
    IntervalIntegrable (arc H L V) volume alpha beta ∧
    IntervalIntegrable (arc H L V) volume beta Real.pi := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply (continuousOn_arcFunction.intervalIntegrable_of_Icc (by positivity)).congr_uIoo
    rw [uIoo_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)]
    exact fun θ hθ => (sector_one H L V hθ).symm
  · apply (intervalIntegrable_const (c := H)).congr_uIoo
    rw [uIoo_of_le half_pi_le_alpha]
    exact fun θ hθ => (sector_two H L V hθ).symm
  · have h : Continuous (fun θ => H - L / 2 * (radius * Real.cos θ + 1 / 4) + V) := by fun_prop
    apply (h.intervalIntegrable alpha beta).congr_uIoo
    rw [uIoo_of_le alpha_le_beta]
    exact fun θ hθ => (sector_three H L V hθ).symm
  · have h : Continuous (fun θ => H - L / 2 * (radius * Real.cos θ + 1 / 4) -
        L / 2 * (radius * Real.cos θ + 5 / 4)) := by fun_prop
    apply (h.intervalIntegrable beta Real.pi).congr_uIoo
    rw [uIoo_of_le beta_le_pi]
    exact fun θ hθ => (sector_four H L V hθ).symm

lemma intervalIntegrable_scalar_arc (H L V : ℝ) :
    IntervalIntegrable (arc H L V) volume 0 Real.pi := by
  obtain ⟨h1, h2, h3, h4⟩ := sector_integrable H L V
  exact ((h1.trans h2).trans h3).trans h4

lemma scalar_arc_integral_raw (H L V : ℝ) :
    (∫ θ in (0 : ℝ)..Real.pi, arc H L V θ) =
      (∫ θ in (0 : ℝ)..Real.pi / 2, arcFunction θ) + Real.pi / 2 * H -
      L / 2 * (∫ θ in alpha..Real.pi, (radius * Real.cos θ + 1 / 4)) -
      L / 2 * (∫ θ in beta..Real.pi, (radius * Real.cos θ + 5 / 4)) + (beta - alpha) * V := by
  obtain ⟨h1, h2, h3, h4⟩ := sector_integrable H L V
  have he1 := intervalIntegral.integral_congr_Ioo_of_le (μ := volume) (by positivity : (0 : ℝ) ≤ Real.pi / 2)
    (fun θ hθ => sector_one H L V hθ)
  have he2 := intervalIntegral.integral_congr_Ioo_of_le (μ := volume) half_pi_le_alpha
    (fun θ hθ => sector_two H L V hθ)
  have he3 := intervalIntegral.integral_congr_Ioo_of_le (μ := volume) alpha_le_beta
    (fun θ hθ => sector_three H L V hθ)
  have he4 := intervalIntegral.integral_congr_Ioo_of_le (μ := volume) beta_le_pi
    (fun θ hθ => sector_four H L V hθ)
  have hc1 : Continuous (fun θ => radius * Real.cos θ + 1 / 4) := by fun_prop
  have hc2 : Continuous (fun θ => radius * Real.cos θ + 5 / 4) := by fun_prop
  have hj := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (hc1.intervalIntegrable alpha beta)
    (hc1.intervalIntegrable beta Real.pi)
  rw [← intervalIntegral.integral_add_adjacent_intervals ((h1.trans h2).trans h3) h4,
    ← intervalIntegral.integral_add_adjacent_intervals (h1.trans h2) h3,
    ← intervalIntegral.integral_add_adjacent_intervals h1 h2,
    he1, he2, he3, he4]
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop) intervalIntegrable_const,
    intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop)]
  simp only [intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul]
  rw [← hj]
  ring

/-- Exact upper-semicircle integral of the actual scalar majorant. -/
lemma scalar_arc_integral_eq (H L V : ℝ) :
    (∫ θ in (0 : ℝ)..Real.pi, arc H L V θ) / (2 * Real.pi * q) =
      ((∫ θ in (0 : ℝ)..Real.pi / 2, arcFunction θ) / (2 * Real.pi)) / q +
      slopeA * L + slopeB * H + (beta - alpha) * V / (2 * Real.pi * q) := by
  rw [scalar_arc_integral_raw]
  convert angular_integrals_eq
    ((∫ θ in (0 : ℝ)..Real.pi / 2, arcFunction θ) / (2 * Real.pi)) L H V using 1 <;>
    field_simp [Real.pi_ne_zero, q_pos.ne'] <;> ring

/-- The actual majorant integral with the numerical right-arc estimate inserted. -/
lemma scalar_arc_integral_le (H L V : ℝ) :
    (∫ θ in (0 : ℝ)..Real.pi, arc H L V θ) / (2 * Real.pi * q) ≤
      (0.1361 : ℝ) / q + slopeA * L + slopeB * H +
        (beta - alpha) * V / (2 * Real.pi * q) := by
  rw [scalar_arc_integral_eq]
  have h := div_le_div_of_nonneg_right right_arc_integral_lt.le q_pos.le
  linarith

end TernaryGoldbach.RSBounds.BacklundAngularAssembly

-- ==== RSBounds.BacklundAngularNumerics ====

/-! Kernel-checked scalar bounds for Backlund's angular coefficients. -/
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
open Real Finset
open TernaryGoldbach.RSBounds.BacklundRightArc
namespace TernaryGoldbach.RSBounds.BacklundAngularCoefficients

private lemma cos_gamma_lo : (25 / 132 : ℝ) ≤ Real.cos (6901 / 5000 : ℝ) := by
  have hs : (9999990916480827 : ℝ) / 10000000000000000 ≤ Real.cos ((6901 / 5000 : ℝ) / 1024) :=
    cos_initial_lower (by norm_num) le_rfl (by norm_num)
  have he := cosDoubleCheck_sound (by norm_num : 0 < 10000000000000000) hs
    (by decide +kernel : cosDoubleCheck 10000000000000000 9999990916480827 [9999963665939810, 9999854664023272, 9999418660317597, 9997674708861553, 9990699916841987, 9962816965677297, 9851544378317476, 9410585327591732, 7711823241576957, 1894443541865304] = true)
  norm_num [cosEnd] at he
  linarith

private lemma cos_gamma_hi : Real.cos (13803 / 10000 : ℝ) ≤ (25 / 132 : ℝ) := by
  have hs : (9999985207781639 : ℝ) / 10000000000000000 ≤ Real.cos ((Real.pi - (13803 / 10000 : ℝ)) / 1024) := by
    apply cos_initial_lower (show 0 ≤ (Real.pi - (13803 / 10000 : ℝ)) / 1024 by linarith [Real.pi_gt_three])
      (show (Real.pi - (13803 / 10000 : ℝ)) / 1024 ≤ (3.141593 - (13803 / 10000 : ℝ)) / 1024 by linarith [Real.pi_lt_d6])
    norm_num
  have he := cosDoubleCheck_sound (by norm_num : 0 < 10000000000000000) hs
    (by decide +kernel : cosDoubleCheck 10000000000000000 9999985207781639 [9999940831170317, 9999763325381458, 9999053312728807, 9996213430158585, 9984856588256572, 9939472217610134, 9758621592928742, 9046139078795019, 6366526446580478, -1893468200998271] = true)
  norm_num only [cosEnd, List.length_cons, List.length_nil, Nat.reduceAdd] at he
  rw [show (1024 : ℝ) * ((Real.pi - (13803 / 10000 : ℝ)) / 1024) = Real.pi - (13803 / 10000 : ℝ) by ring,
    Real.cos_pi_sub] at he
  norm_num at he
  linarith

private lemma cos_delta_lo : (125 / 132 : ℝ) ≤ Real.cos (3271 / 10000 : ℝ) := by
  have hs : (9999999489810895 : ℝ) / 10000000000000000 ≤ Real.cos ((3271 / 10000 : ℝ) / 1024) :=
    cos_initial_lower (by norm_num) le_rfl (by norm_num)
  have he := cosDoubleCheck_sound (by norm_num : 0 < 10000000000000000) hs
    (by decide +kernel : cosDoubleCheck 10000000000000000 9999999489810895 [9999997959243632, 9999991836975360, 9999967347914766, 9999869391872295, 9999477570900876, 9997910338189936, 9991642226097040, 9966582874865082, 9866554840310784, 9469780883372032] = true)
  norm_num [cosEnd] at he
  linarith

private lemma cos_delta_hi : Real.cos (409 / 1250 : ℝ) ≤ (125 / 132 : ℝ) := by
  have hs : (9999962230644424 : ℝ) / 10000000000000000 ≤ Real.cos ((Real.pi - (409 / 1250 : ℝ)) / 1024) := by
    apply cos_initial_lower (show 0 ≤ (Real.pi - (409 / 1250 : ℝ)) / 1024 by linarith [Real.pi_gt_three])
      (show (Real.pi - (409 / 1250 : ℝ)) / 1024 ≤ (3.141593 - (409 / 1250 : ℝ)) / 1024 by linarith [Real.pi_lt_d6])
    norm_num
  have he := cosDoubleCheck_sound (by norm_num : 0 < 10000000000000000) hs
    (by decide +kernel : cosDoubleCheck 10000000000000000 9999962230644424 [9999848922863000, 9999395696016860, 9997582857104100, 9990332596932355, 9961349079465834, 9845695096594963, 9387542387022819, 7625190413630017, 1628705768823021, -9469463503720523] = true)
  norm_num only [cosEnd, List.length_cons, List.length_nil, Nat.reduceAdd] at he
  rw [show (1024 : ℝ) * ((Real.pi - (409 / 1250 : ℝ)) / 1024) = Real.pi - (409 / 1250 : ℝ) by ring,
    Real.cos_pi_sub] at he
  norm_num at he
  linarith

lemma gamma_bounds : (1.3802 : ℝ) ≤ Real.arccos (25 / 132) ∧
    Real.arccos (25 / 132) ≤ 1.3803 := by
  constructor
  · have h := Real.arccos_le_arccos cos_gamma_lo
    rw [Real.arccos_cos (by norm_num) (by linarith [Real.pi_gt_three])] at h
    convert h using 1 <;> norm_num
  · have h := Real.arccos_le_arccos cos_gamma_hi
    rw [Real.arccos_cos (by norm_num) (by linarith [Real.pi_gt_three])] at h
    convert h using 1 <;> norm_num

lemma delta_bounds : (0.3271 : ℝ) ≤ Real.arccos (125 / 132) ∧
    Real.arccos (125 / 132) ≤ 0.3272 := by
  constructor
  · have h := Real.arccos_le_arccos cos_delta_lo
    rw [Real.arccos_cos (by norm_num) (by linarith [Real.pi_gt_three])] at h
    convert h using 1 <;> norm_num
  · have h := Real.arccos_le_arccos cos_delta_hi
    rw [Real.arccos_cos (by norm_num) (by linarith [Real.pi_gt_three])] at h
    convert h using 1 <;> norm_num

lemma q_bounds : (0.5653 : ℝ) ≤ q ∧ q ≤ 0.5654 := by
  unfold q
  constructor
  · apply (Real.le_log_iff_exp_le (by norm_num)).mpr
    have h := Real.exp_bound' (x := (0.5653 : ℝ)) (by norm_num) (by norm_num) (n := 12) (by norm_num)
    norm_num [Finset.sum_range_succ] at h
    linarith
  · apply (Real.log_le_iff_le_exp (by norm_num)).mpr
    have h := Real.sum_le_exp_of_nonneg (x := (0.5654 : ℝ)) (by norm_num) 12
    norm_num [Finset.sum_range_succ] at h
    linarith

lemma log_two_pi_lower : (1.8378 : ℝ) ≤ Real.log (2 * Real.pi) := by
  apply (Real.le_log_iff_exp_le (by positivity)).mpr
  have h := Real.exp_bound' (x := (0.9189 : ℝ)) (by norm_num) (by norm_num) (n := 14) (by norm_num)
  norm_num [Finset.sum_range_succ] at h
  have h1 : Real.exp (0.9189 : ℝ) ≤ 2.5066 := by linarith
  have h2 := pow_le_pow_left₀ (Real.exp_nonneg (0.9189 : ℝ)) h1 2
  rw [← Real.exp_nat_mul] at h2
  norm_num at h2
  nlinarith [Real.pi_gt_d6]

lemma log_center_upper : Real.log (3.426 : ℝ) ≤ 1.2315 := by
  apply (Real.log_le_iff_le_exp (by norm_num)).mpr
  have h := Real.sum_le_exp_of_nonneg (x := (1.2315 : ℝ)) (by norm_num) 16
  norm_num [Finset.sum_range_succ] at h
  linarith

lemma first_sine_bounds : (5.1844 : ℝ) / 4 ≤ radius * Real.sin alpha ∧
    radius * Real.sin alpha ≤ 5.1845 / 4 := by
  have hcos : Real.cos alpha = -(25 / 132 : ℝ) := Real.cos_arccos (by norm_num) (by norm_num)
  have hs0 : 0 ≤ radius * Real.sin alpha := mul_nonneg (by norm_num [radius])
    (Real.sin_nonneg_of_mem_Icc ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩)
  have hs := Real.sin_sq_add_cos_sq alpha
  rw [hcos] at hs
  constructor
  · apply (sq_le_sq₀ (by norm_num) hs0).mp
    unfold radius
    nlinarith
  · apply (sq_le_sq₀ hs0 (by norm_num)).mp
    unfold radius
    nlinarith

lemma second_sine_bounds : (1.6965 : ℝ) / 4 ≤ radius * Real.sin beta ∧
    radius * Real.sin beta ≤ 1.6966 / 4 := by
  have hcos : Real.cos beta = -(125 / 132 : ℝ) := Real.cos_arccos (by norm_num) (by norm_num)
  have hs0 : 0 ≤ radius * Real.sin beta := mul_nonneg (by norm_num [radius])
    (Real.sin_nonneg_of_mem_Icc ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩)
  have hs := Real.sin_sq_add_cos_sq beta
  rw [hcos] at hs
  constructor
  · apply (sq_le_sq₀ (by norm_num) hs0).mp
    unfold radius
    nlinarith
  · apply (sq_le_sq₀ hs0 (by norm_num)).mp
    unfold radius
    nlinarith

lemma slopeA_bounds : (0.1359 : ℝ) ≤ slopeA ∧ slopeA ≤ 0.1361 := by
  have hq0 : 0 < q := q_pos
  have hα : Real.pi - alpha = Real.arccos (25 / 132) := by unfold alpha; rw [Real.arccos_neg]; ring
  have hβ : Real.pi - beta = Real.arccos (125 / 132) := by unfold beta; rw [Real.arccos_neg]; ring
  have hdenpos : 0 < 4 * Real.pi * q := by positivity [q_pos]
  have hdenlo : 4 * (3.141592 : ℝ) * 0.5653 ≤ 4 * Real.pi * q := by
    gcongr
    · exact Real.pi_gt_d6.le
    · exact q_bounds.1
  have hdenhi : 4 * Real.pi * q ≤ 4 * (3.141593 : ℝ) * 0.5654 := by
    gcongr
    · exact Real.pi_lt_d6.le
    · exact q_bounds.2
  unfold slopeA
  rw [hα, hβ]
  constructor
  · apply (le_div_iff₀ hdenpos).mpr
    nlinarith [first_sine_bounds.1, second_sine_bounds.1, gamma_bounds.2, delta_bounds.2]
  · apply (div_le_iff₀ hdenpos).mpr
    nlinarith [first_sine_bounds.2, second_sine_bounds.2, gamma_bounds.1, delta_bounds.1]

lemma slopeB_le : slopeB ≤ (0.4423 : ℝ) := by
  unfold slopeB
  apply (div_le_iff₀ (by positivity [q_pos])).mpr
  nlinarith [q_bounds.1]

lemma intercept_le_strong : intercept 0.1361 ≤ (1.5803 : ℝ) := by
  have hq0 : 0 < q := q_pos
  have hA0 : 0 ≤ slopeA := by linarith [slopeA_bounds.1]
  have hlog0 : 0 ≤ Real.log (3.426 : ℝ) := Real.log_nonneg (by norm_num)
  have h1 : (0.1361 : ℝ) / q ≤ 0.1361 / 0.5653 := by
    gcongr
    exact q_bounds.1
  have h2 : Real.log (3.426 : ℝ) / (2 * q) ≤ 1.2315 / (2 * 0.5653) := by
    gcongr
    · exact log_center_upper
    · exact q_bounds.1
  have h3 : (0.1359 : ℝ) * 1.8378 ≤ slopeA * Real.log (2 * Real.pi) := by
    gcongr
    · exact slopeA_bounds.1
    · exact log_two_pi_lower
  unfold intercept
  linarith

lemma intercept_le : intercept 0.1361 ≤ (1.581 : ℝ) := by
  linarith [intercept_le_strong]

end TernaryGoldbach.RSBounds.BacklundAngularCoefficients

-- ==== TernaryGoldbach.Prelim.RamareHarm ====

/-!
# Logarithm and harmonic-sum bounds for the proof of Ramaré's (12.12)

* `log(1 + 1/a)` between partial sums of the artanh series (`log_one_add_inv_ge`,
  `log_one_add_inv_le`, `log_one_add_inv_bounds`);
* `1/(2(n+1)) ≤ H_n − log n − γ ≤ 1/(2n)` for `n ≥ 1` (`harm_bounds`).
-/

open Real Finset Filter Topology

namespace TernaryGoldbach.Prelim.RamPf

/-- The artanh series for `log(1 + 1/a)`. -/
theorem hasSum_log {a : ℝ} (ha : 0 < a) :
    HasSum (fun k : ℕ => (2 : ℝ) * (1 / (2 * k + 1)) * (1 / (2 * a + 1)) ^ (2 * k + 1))
      (Real.log (1 + a⁻¹)) := Real.hasSum_log_one_add_inv ha

theorem log_term_nonneg {a : ℝ} (ha : 0 < a) (k : ℕ) :
    0 ≤ (2 : ℝ) * (1 / (2 * k + 1)) * (1 / (2 * a + 1)) ^ (2 * k + 1) := by positivity

/-- `log(1 + 1/a) ≥ 2/(2a + 1)`. -/
theorem log_one_add_inv_ge {a : ℝ} (ha : 0 < a) : 2 / (2 * a + 1) ≤ Real.log (1 + a⁻¹) := by
  have := le_hasSum (hasSum_log ha) 0 (fun k _ => log_term_nonneg ha k)
  simp only [Nat.cast_zero, mul_zero, zero_add, div_one, mul_one, pow_one] at this
  rw [div_eq_mul_one_div]; exact this

/-- `K` terms of the series and a geometric tail:
`∑_{k<K} t_k ≤ log(1 + 1/a) ≤ ∑_{k<K} t_k + (2/(2K+1)) y^{2K+1}/(1 − y²)`, `y = 1/(2a+1)`. -/
theorem log_one_add_inv_bounds {a : ℝ} (ha : 0 < a) (K : ℕ) :
    ∑ k ∈ range K, (2 : ℝ) * (1 / (2 * k + 1)) * (1 / (2 * a + 1)) ^ (2 * k + 1) ≤
        Real.log (1 + a⁻¹) ∧
      Real.log (1 + a⁻¹) ≤ ∑ k ∈ range K, (2 : ℝ) * (1 / (2 * k + 1)) * (1 / (2 * a + 1)) ^ (2 * k + 1) +
        2 / (2 * K + 1) * (1 / (2 * a + 1)) ^ (2 * K + 1) / (1 - (1 / (2 * a + 1)) ^ 2) := by
  have h := hasSum_log ha
  refine ⟨sum_le_hasSum _ (fun k _ => log_term_nonneg ha k) h, ?_⟩
  set y : ℝ := 1 / (2 * a + 1) with hy
  have hy0 : 0 < y := by positivity
  have hy1 : y < 1 := by rw [hy, div_lt_one (by linarith)]; linarith
  have hy2 : y ^ 2 < 1 := by nlinarith
  set f : ℕ → ℝ := fun k => (2 : ℝ) * (1 / (2 * k + 1)) * y ^ (2 * k + 1) with hf
  have htail := (hasSum_nat_add_iff' K).2 h
  -- `f (k + K) ≤ (2/(2K+1)) y^{2K+1} (y²)^k`
  have hg : HasSum (fun k : ℕ => 2 / (2 * K + 1) * y ^ (2 * K + 1) * (y ^ 2) ^ k)
      (2 / (2 * K + 1) * y ^ (2 * K + 1) / (1 - y ^ 2)) := by
    have := (hasSum_geometric_of_lt_one (by positivity) hy2).mul_left (2 / (2 * K + 1) * y ^ (2 * K + 1))
    rwa [← div_eq_mul_inv] at this
  have hle : ∀ k, f (k + K) ≤ 2 / (2 * K + 1) * y ^ (2 * K + 1) * (y ^ 2) ^ k := by
    intro k
    simp only [hf]
    have e : y ^ (2 * (↑(k + K) : ℕ) + 1) = y ^ (2 * K + 1) * (y ^ 2) ^ k := by
      rw [← pow_mul, ← pow_add]; congr 1; ring
    rw [show (2 : ℝ) * ((k + K : ℕ) : ℝ) + 1 = 2 * (k + K : ℕ) + 1 from rfl]
    have e2 : y ^ (2 * (k + K) + 1) = y ^ (2 * K + 1) * (y ^ 2) ^ k := by
      rw [← pow_mul, ← pow_add]; congr 1; ring
    rw [e2]
    have hk : (2 : ℝ) * (1 / (2 * ((k + K : ℕ) : ℝ) + 1)) ≤ 2 / (2 * K + 1) := by
      rw [mul_one_div]
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      push_cast; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    have hp : 0 ≤ y ^ (2 * K + 1) * (y ^ 2) ^ k := by positivity
    calc (2 : ℝ) * (1 / (2 * ((k + K : ℕ) : ℝ) + 1)) * (y ^ (2 * K + 1) * (y ^ 2) ^ k)
        ≤ 2 / (2 * K + 1) * (y ^ (2 * K + 1) * (y ^ 2) ^ k) := mul_le_mul_of_nonneg_right hk hp
      _ = _ := by ring
  have hT := hasSum_le hle htail hg
  linarith

/-- `log(1 + 1/a) ≤ 2/(2a+1) + 1/(6a(a+1)(2a+1))`. -/
theorem log_one_add_inv_le {a : ℝ} (ha : 0 < a) :
    Real.log (1 + a⁻¹) ≤ 2 / (2 * a + 1) + 1 / (6 * a * (a + 1) * (2 * a + 1)) := by
  have h := (log_one_add_inv_bounds ha 1).2
  simp only [range_one, sum_singleton, Nat.cast_zero, mul_zero, zero_add, div_one, mul_one,
    pow_one, Nat.cast_one] at h
  refine h.trans (le_of_eq ?_)
  have h1 : (2 * a + 1) ≠ 0 := by positivity
  have h3 : (1 : ℝ) - (1 / (2 * a + 1)) ^ 2 = 4 * a * (a + 1) / (2 * a + 1) ^ 2 := by
    field_simp; ring
  have h4 : (2 : ℝ) / (2 + 1) * (1 / (2 * a + 1)) ^ (2 + 1) / (4 * a * (a + 1) / (2 * a + 1) ^ 2) =
      1 / (6 * a * (a + 1) * (2 * a + 1)) := by
    have : a + 1 ≠ 0 := by positivity
    rw [show (2 : ℕ) + 1 = 3 from rfl, div_pow, one_pow]
    field_simp; ring
  rw [h3, h4, mul_one_div]

/-! ### `H_n − log n − γ` -/

/-- `d_k = log(k+1) − log k − 1/(k+1)`. -/
theorem dk_bounds {k : ℕ} (hk : 1 ≤ k) :
    1 / (2 * ((k : ℝ) + 1)) - 1 / (2 * ((k : ℝ) + 2)) ≤
        Real.log ((k : ℝ) + 1) - Real.log k - 1 / ((k : ℝ) + 1) ∧
      Real.log ((k : ℝ) + 1) - Real.log k - 1 / ((k : ℝ) + 1) ≤
        1 / (2 * (k : ℝ)) - 1 / (2 * ((k : ℝ) + 1)) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hlog : Real.log ((k : ℝ) + 1) - Real.log k = Real.log (1 + (k : ℝ)⁻¹) := by
    rw [← Real.log_div (by positivity) hk0.ne']; congr 1; field_simp
  rw [hlog]
  have hl := log_one_add_inv_ge hk0
  have hu := log_one_add_inv_le hk0
  constructor
  · have : 1 / (2 * ((k : ℝ) + 1)) - 1 / (2 * ((k : ℝ) + 2)) ≤ 2 / (2 * k + 1) - 1 / ((k : ℝ) + 1) := by
      rw [div_sub_div _ _ (by positivity) (by positivity), div_sub_div _ _ (by positivity) (by positivity),
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [hk0]
    linarith
  · have : 2 / (2 * (k : ℝ) + 1) + 1 / (6 * k * (k + 1) * (2 * k + 1)) - 1 / ((k : ℝ) + 1) ≤
        1 / (2 * (k : ℝ)) - 1 / (2 * ((k : ℝ) + 1)) := by
      have e1 : 2 / (2 * (k : ℝ) + 1) + 1 / (6 * k * (k + 1) * (2 * k + 1)) - 1 / ((k : ℝ) + 1) =
          (6 * k + 1) / (6 * k * (k + 1) * (2 * k + 1)) := by field_simp; ring
      have e2 : 1 / (2 * (k : ℝ)) - 1 / (2 * ((k : ℝ) + 1)) = 3 * (2 * k + 1) / (6 * k * (k + 1) * (2 * k + 1)) := by
        field_simp; ring
      rw [e1, e2]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    linarith

/-- `H_n − log n − (H_M − log M) = ∑_{n ≤ k < M} d_k`. -/
theorem harm_diff (n : ℕ) : ∀ M, n ≤ M →
    ((harmonic n : ℚ) : ℝ) - Real.log n - (((harmonic M : ℚ) : ℝ) - Real.log M) =
      ∑ k ∈ Ico n M, (Real.log ((k : ℝ) + 1) - Real.log k - 1 / ((k : ℝ) + 1)) := by
  intro M hM
  induction M, hM using Nat.le_induction with
  | base => simp
  | succ M hnM ih =>
    rw [sum_Ico_succ_top hnM, ← ih, harmonic_succ]
    push_cast
    ring

theorem harm_bounds {n : ℕ} (hn : 1 ≤ n) :
    1 / (2 * ((n : ℝ) + 1)) ≤ ((harmonic n : ℚ) : ℝ) - Real.log n - eulerMascheroniConstant ∧
      ((harmonic n : ℚ) : ℝ) - Real.log n - eulerMascheroniConstant ≤ 1 / (2 * (n : ℝ)) := by
  set u : ℕ → ℝ := fun M => ((harmonic n : ℚ) : ℝ) - Real.log n - eulerMascheroniSeq' M with hu
  have hlim : Tendsto u atTop (𝓝 (((harmonic n : ℚ) : ℝ) - Real.log n - eulerMascheroniConstant)) :=
    tendsto_const_nhds.sub tendsto_eulerMascheroniSeq'
  have hseq : ∀ M, 1 ≤ M → eulerMascheroniSeq' M = ((harmonic M : ℚ) : ℝ) - Real.log M := by
    intro M hM; rw [eulerMascheroniSeq', if_neg (by omega)]
  -- the telescoped bounds for `M ≥ n`
  have hlow : ∀ M, n ≤ M → 1 / (2 * ((n : ℝ) + 1)) - 1 / (2 * ((M : ℝ) + 1)) ≤ u M := by
    intro M hM
    simp only [hu]
    rw [hseq M (le_trans hn hM), harm_diff n M hM]
    have hsum : ∑ k ∈ Ico n M, (1 / (2 * ((k : ℝ) + 1)) - 1 / (2 * ((k : ℝ) + 2))) =
        1 / (2 * ((n : ℝ) + 1)) - 1 / (2 * ((M : ℝ) + 1)) := by
      induction M, hM using Nat.le_induction with
      | base => simp
      | succ M hnM ih => rw [sum_Ico_succ_top hnM, ih]; push_cast; ring
    rw [← hsum]
    exact sum_le_sum fun k hk => (dk_bounds (le_trans hn (mem_Ico.1 hk).1)).1
  have hup : ∀ M, n ≤ M → u M ≤ 1 / (2 * (n : ℝ)) - 1 / (2 * (M : ℝ)) := by
    intro M hM
    simp only [hu]
    rw [hseq M (le_trans hn hM), harm_diff n M hM]
    have hsum : ∑ k ∈ Ico n M, (1 / (2 * (k : ℝ)) - 1 / (2 * ((k : ℝ) + 1))) =
        1 / (2 * (n : ℝ)) - 1 / (2 * (M : ℝ)) := by
      induction M, hM using Nat.le_induction with
      | base => simp
      | succ M hnM ih => rw [sum_Ico_succ_top hnM, ih]; push_cast; ring
    rw [← hsum]
    exact sum_le_sum fun k hk => (dk_bounds (le_trans hn (mem_Ico.1 hk).1)).2
  have hz1 : Tendsto (fun M : ℕ => 1 / (2 * ((M : ℝ) + 1))) atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat).const_mul (1 / 2 : ℝ)
    simp only [mul_zero] at this
    refine this.congr fun M => ?_
    field_simp
  have hz2 : Tendsto (fun M : ℕ => 1 / (2 * (M : ℝ))) atTop (𝓝 0) := by
    have := (tendsto_one_div_atTop_nhds_zero_nat).const_mul (1 / 2 : ℝ)
    simp only [mul_zero] at this
    refine this.congr fun M => ?_
    field_simp
  constructor
  · have h1 : Tendsto (fun M => u M + 1 / (2 * ((M : ℝ) + 1))) atTop
        (𝓝 (((harmonic n : ℚ) : ℝ) - Real.log n - eulerMascheroniConstant + 0)) := hlim.add hz1
    rw [add_zero] at h1
    exact ge_of_tendsto h1 (eventually_atTop.2 ⟨n, fun M hM => by linarith [hlow M hM]⟩)
  · have h1 : Tendsto (fun M => u M + 1 / (2 * (M : ℝ))) atTop
        (𝓝 (((harmonic n : ℚ) : ℝ) - Real.log n - eulerMascheroniConstant + 0)) := hlim.add hz2
    rw [add_zero] at h1
    exact le_of_tendsto h1 (eventually_atTop.2 ⟨n, fun M hM => by linarith [hup M hM]⟩)

end TernaryGoldbach.Prelim.RamPf

-- ==== TernaryGoldbach.Prelim.LogWalk ====

/-!
# Building blocks for kernel walks over `log n`

* `incrLo n ≤ 10³⁰ log(1 + 1/n) ≤ incrHi n` (`incr_bounds`), from 12 terms of the artanh series
  (`Real.hasSum_log_one_add_inv`) and a geometric tail;
* `isPr`: trial division by `2 ≤ d ≤ 147`, equivalent to primality below `147²` (`isPr_iff`);
* `floor_div_bounds`: `⌊a/b⌋ ≤ a/b ≤ ⌊a/b⌋ + 1`.

Used by `RamareWalk.lean` and `SmallMertensLower.lean`.
-/

open Finset Real

namespace TernaryGoldbach.Prelim.LogWalk

open TernaryGoldbach.Prelim.RamPf (log_one_add_inv_bounds)

/-- `∑_{j<k} ⌊2·10³⁰/((2j+1)(2n+1)^{2j+1})⌋`. -/
def incrAux : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, n => incrAux k n + 2 * 10 ^ 30 / ((2 * k + 1) * (2 * n + 1) ^ (2 * k + 1))

def incrLo (n : ℕ) : ℕ := incrAux 12 n
def incrHi (n : ℕ) : ℕ := incrAux 12 n + 12 + 3 * 10 ^ 30 / (25 * (2 * n + 1) ^ 25) + 1

theorem incrAux_le (n : ℕ) : ∀ k, (incrAux k n : ℝ) ≤
    10 ^ 30 * ∑ j ∈ range k, (2 : ℝ) * (1 / (2 * j + 1)) * (1 / (2 * (n : ℝ) + 1)) ^ (2 * j + 1)
  | 0 => by simp [incrAux]
  | k + 1 => by
    rw [incrAux, sum_range_succ, mul_add, Nat.cast_add]
    refine add_le_add (incrAux_le n k) ?_
    have := Nat.cast_div_le (α := ℝ) (m := 2 * 10 ^ 30) (n := (2 * k + 1) * (2 * n + 1) ^ (2 * k + 1))
    refine this.trans (le_of_eq ?_)
    rw [one_div_pow]
    push_cast
    field_simp
    norm_num

theorem le_incrAux (n : ℕ) : ∀ k, 10 ^ 30 * ∑ j ∈ range k,
    (2 : ℝ) * (1 / (2 * j + 1)) * (1 / (2 * (n : ℝ) + 1)) ^ (2 * j + 1) ≤ (incrAux k n : ℝ) + k
  | 0 => by simp [incrAux]
  | k + 1 => by
    rw [incrAux, sum_range_succ, mul_add, Nat.cast_add, Nat.cast_succ]
    have h1 := le_incrAux n k
    have hpos : 0 < (2 * k + 1) * (2 * n + 1) ^ (2 * k + 1) := by positivity
    have h2 := Nat.lt_div_mul_add (a := 2 * 10 ^ 30) hpos
    have h3 : ((2 * 10 ^ 30 : ℕ) : ℝ) < ((2 * 10 ^ 30 / ((2 * k + 1) * (2 * n + 1) ^ (2 * k + 1)) : ℕ) : ℝ) *
        (((2 * k + 1) * (2 * n + 1) ^ (2 * k + 1) : ℕ) : ℝ) + (((2 * k + 1) * (2 * n + 1) ^ (2 * k + 1) : ℕ) : ℝ) := by
      exact_mod_cast h2
    have hq : (0 : ℝ) < (((2 * k + 1) * (2 * n + 1) ^ (2 * k + 1) : ℕ) : ℝ) := by exact_mod_cast hpos
    have h4 : (10 : ℝ) ^ 30 * (2 * (1 / (2 * (k : ℝ) + 1)) * (1 / (2 * (n : ℝ) + 1)) ^ (2 * k + 1)) ≤
        ((2 * 10 ^ 30 / ((2 * k + 1) * (2 * n + 1) ^ (2 * k + 1)) : ℕ) : ℝ) + 1 := by
      have e : (10 : ℝ) ^ 30 * (2 * (1 / (2 * (k : ℝ) + 1)) * (1 / (2 * (n : ℝ) + 1)) ^ (2 * k + 1)) =
          ((2 * 10 ^ 30 : ℕ) : ℝ) / (((2 * k + 1) * (2 * n + 1) ^ (2 * k + 1) : ℕ) : ℝ) := by
        rw [one_div_pow]; push_cast; field_simp; norm_num
      rw [e, div_le_iff₀ hq]; linarith
    linarith

/-- **`incrLo/D ≤ log(1 + 1/n) ≤ incrHi/D`** for `n ≥ 1`. -/
theorem incr_bounds {n : ℕ} (hn : 1 ≤ n) :
    (incrLo n : ℝ) ≤ 10 ^ 30 * Real.log (1 + (n : ℝ)⁻¹) ∧
      10 ^ 30 * Real.log (1 + (n : ℝ)⁻¹) ≤ (incrHi n : ℝ) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨h1, h2⟩ := log_one_add_inv_bounds hn0 12
  refine ⟨(incrAux_le n 12).trans (by nlinarith), ?_⟩
  have h3 := le_incrAux n 12
  -- the tail `(2/25) y^{25}/(1 − y²) ≤ 3/(25 (2n+1)^{25})`
  set y : ℝ := 1 / (2 * (n : ℝ) + 1) with hy
  have hy0 : 0 < y := by positivity
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hy3 : y ≤ 1 / 3 := by
    rw [hy, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have htail : 2 / (2 * ((12 : ℕ) : ℝ) + 1) * y ^ (2 * 12 + 1) / (1 - y ^ 2) ≤ 3 / 25 * y ^ 25 := by
    have h1y : 8 / 9 ≤ 1 - y ^ 2 := by nlinarith
    rw [div_le_iff₀ (by linarith)]
    push_cast
    have : 0 ≤ y ^ 25 := by positivity
    nlinarith
  have hfl : (10 : ℝ) ^ 30 * (3 / 25 * y ^ 25) ≤ ((3 * 10 ^ 30 / (25 * (2 * n + 1) ^ 25) : ℕ) : ℝ) + 1 := by
    have hpos : 0 < 25 * (2 * n + 1) ^ 25 := by positivity
    have h2 := Nat.lt_div_mul_add (a := 3 * 10 ^ 30) hpos
    have hq : (0 : ℝ) < ((25 * (2 * n + 1) ^ 25 : ℕ) : ℝ) := by exact_mod_cast hpos
    have h3' : ((3 * 10 ^ 30 : ℕ) : ℝ) < ((3 * 10 ^ 30 / (25 * (2 * n + 1) ^ 25) : ℕ) : ℝ) *
        ((25 * (2 * n + 1) ^ 25 : ℕ) : ℝ) + ((25 * (2 * n + 1) ^ 25 : ℕ) : ℝ) := by exact_mod_cast h2
    have e : (10 : ℝ) ^ 30 * (3 / 25 * y ^ 25) = ((3 * 10 ^ 30 : ℕ) : ℝ) / ((25 * (2 * n + 1) ^ 25 : ℕ) : ℝ) := by
      rw [hy, one_div_pow]; push_cast; field_simp; norm_num
    rw [e, div_le_iff₀ hq]; linarith
  unfold incrHi
  push_cast
  push_cast at h3
  nlinarith

/-- Trial division by `2 ≤ d ≤ 147` with `d² ≤ p`. -/
def isPr (p : ℕ) : Bool :=
  2 ≤ p && (List.range' 2 146).all (fun d => p < d * d || p % d != 0)

theorem isPr_iff {p : ℕ} (hp : p < 21609) : isPr p = true ↔ p.Prime := by
  unfold isPr
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range'_1,
    Bool.or_eq_true, bne_iff_ne, ne_eq]
  constructor
  · intro h
    rw [Nat.prime_def_le_sqrt]
    refine ⟨h.1, fun m hm2 hms hdvd => ?_⟩
    have hmm : m * m ≤ p := Nat.le_sqrt.1 hms
    have hm : m ≤ 147 := by nlinarith
    rcases h.2 m ⟨hm2, by omega⟩ with h1 | h1
    · omega
    · exact h1 (Nat.mod_eq_zero_of_dvd hdvd)
  · intro h
    refine ⟨h.two_le, fun d hd => ?_⟩
    by_cases hdd : p < d * d
    · exact Or.inl hdd
    · right
      intro hmod
      have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero hmod
      rcases h.eq_one_or_self_of_dvd d hdvd with h1 | h1
      · omega
      · subst h1; nlinarith

theorem floor_div_bounds (a b : ℕ) (hb : 0 < b) :
    ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / b ∧ (a : ℝ) / b ≤ ((a / b : ℕ) : ℝ) + 1 := by
  refine ⟨Nat.cast_div_le, ?_⟩
  have h2 := Nat.lt_div_mul_add (a := a) hb
  have hq : (0 : ℝ) < b := by exact_mod_cast hb
  have : (a : ℝ) < ((a / b : ℕ) : ℝ) * b + b := by exact_mod_cast h2
  rw [div_le_iff₀ hq]; linarith

end TernaryGoldbach.Prelim.LogWalk

-- ==== RSBounds.BacklundBottomCertificates ====

/-!
# Rational certificates for the finite zeta sum at height 50

Logs reuse calr3's existing integer artanh walk. Trigonometric values use
Mathlib's eighth-order complex exponential bound after quarter-turn reduction.
All numerical comparisons are rational and intended for kernel reduction.
-/

open Complex Real Finset

namespace TernaryGoldbach.RSBounds.BacklundBottomCertificates
open TernaryGoldbach.Prelim.LogWalk

/-- Integer lower and upper bounds on `10^30 log n`. -/
def logLo : ℕ → ℕ
  | 0 => 0
  | n + 1 => if n = 0 then 0 else logLo n + incrLo n

def logHi : ℕ → ℕ
  | 0 => 0
  | n + 1 => if n = 0 then 0 else logHi n + incrHi n

theorem log_bounds (n : ℕ) (hn : 1 ≤ n) :
    (logLo n : ℝ) ≤ 10 ^ 30 * Real.log n ∧
      10 ^ 30 * Real.log n ≤ (logHi n : ℝ) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hn0 : n = 0
    · subst n
      simp [logLo, logHi]
    · have hn1 : 1 ≤ n := by omega
      obtain ⟨hl, hu⟩ := ih hn1
      obtain ⟨hil, hiu⟩ := incr_bounds hn1
      have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      have hlog : Real.log (n + 1 : ℕ) = Real.log n + Real.log (1 + (n : ℝ)⁻¹) := by
        rw [← Real.log_mul hnR.ne' (by positivity)]
        congr 1
        push_cast
        field_simp
      simp only [Nat.cast_add, Nat.cast_one] at hlog
      simp only [logLo, logHi, if_neg hn0, Nat.cast_add, Nat.cast_one]
      rw [hlog]
      constructor <;> linarith

/-- The fixed rational interval for pi is reused from Mathlib's proved bound. -/
def piLo : ℚ := 314159265358979323846 / 10 ^ 20
def piHi : ℚ := 314159265358979323847 / 10 ^ 20

def angleCheck (n m : ℕ) (q : ℚ) : Bool := decide
  (-(1 / 100000 : ℚ) ≤ 50 * (logLo n : ℚ) / 10 ^ 30 - q - m * piHi / 2 ∧
    50 * (logHi n : ℚ) / 10 ^ 30 - q - m * piLo / 2 ≤ 1 / 100000)

theorem angleCheck_sound {n m : ℕ} {q : ℚ} (hn : 1 ≤ n)
    (hc : angleCheck n m q = true) :
    |50 * Real.log n - ((q : ℝ) + m * Real.pi / 2)| ≤ 1 / 100000 := by
  have hc' : -(1 / 100000 : ℚ) ≤ 50 * (logLo n : ℚ) / 10 ^ 30 - q - m * piHi / 2 ∧
      50 * (logHi n : ℚ) / 10 ^ 30 - q - m * piLo / 2 ≤ 1 / 100000 :=
    of_decide_eq_true hc
  have hlo := Rat.cast_mono (K := ℝ) hc'.1
  have hhi := Rat.cast_mono (K := ℝ) hc'.2
  push_cast at hlo hhi
  obtain ⟨hl, hu⟩ := log_bounds n hn
  have hpiL : (piLo : ℝ) ≤ Real.pi := by
    norm_num [piLo]
    linarith [Real.pi_gt_d20]
  have hpiU : Real.pi ≤ (piHi : ℝ) := by
    norm_num [piHi]
    linarith [Real.pi_lt_d20]
  have hm0 : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
  have hml := mul_le_mul_of_nonneg_left hpiL hm0
  have hmu := mul_le_mul_of_nonneg_left hpiU hm0
  rw [abs_le]
  constructor <;> linarith

noncomputable def taylor (x : ℝ) : ℂ :=
  ∑ k ∈ Finset.range 8, ((x : ℂ) * I) ^ k / k.factorial

def cosPoly (x : ℚ) : ℚ := 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720
def sinPoly (x : ℚ) : ℚ := x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040

theorem taylor_eq (q : ℚ) :
    taylor (q : ℝ) = (cosPoly q : ℂ) + (sinPoly q : ℂ) * I := by
  unfold taylor cosPoly sinPoly
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
  push_cast
  ring_nf
  simp
  ring

theorem exp_taylor_bound {x : ℝ} (hx : |x| ≤ 1) :
    ‖Complex.exp ((x : ℂ) * I) - taylor x‖ ≤ 1 / 30000 := by
  have hnorm : ‖(x : ℂ) * I‖ ≤ 1 := by simpa using hx
  have h := Complex.exp_bound hnorm (by norm_num : (0 : ℕ) < 8)
  have hp : |x| ^ 8 ≤ 1 := pow_le_one₀ (abs_nonneg _) hx
  norm_num [Nat.factorial] at h
  unfold taylor
  nlinarith

def cosRot (q : ℚ) (m : ℕ) : ℚ :=
  if m % 4 = 0 then cosPoly q else if m % 4 = 1 then -sinPoly q
  else if m % 4 = 2 then -cosPoly q else sinPoly q

def sinRot (q : ℚ) (m : ℕ) : ℚ :=
  if m % 4 = 0 then sinPoly q else if m % 4 = 1 then cosPoly q
  else if m % 4 = 2 then -sinPoly q else -cosPoly q

theorem taylor_mul_I_pow (q : ℚ) (m : ℕ) :
    taylor (q : ℝ) * I ^ m = (cosRot q m : ℂ) + (sinRot q m : ℂ) * I := by
  rw [taylor_eq, Complex.I_pow_eq_pow_mod]
  have hm : m % 4 < 4 := Nat.mod_lt m (by decide)
  interval_cases h : m % 4 <;> simp [cosRot, sinRot, h] <;> ring_nf <;> simp <;> ring

/-- Taylor error after an exact quarter-turn rotation. -/
theorem rotated_taylor_bound {q : ℚ} (hq : |(q : ℝ)| ≤ 1) (m : ℕ) :
    ‖Complex.exp (((q : ℝ) + m * Real.pi / 2 : ℝ) * I) -
      ((cosRot q m : ℂ) + (sinRot q m : ℂ) * I)‖ ≤ 1 / 30000 := by
  rw [← taylor_mul_I_pow]
  have he : Complex.exp (((q : ℝ) + m * Real.pi / 2 : ℝ) * I) =
      Complex.exp ((q : ℂ) * I) * I ^ m := by
    push_cast
    rw [show ((q : ℂ) + m * Real.pi / 2) * I =
      (q : ℂ) * I + (m : ℂ) * (Real.pi / 2 * I) by ring,
      Complex.exp_add, Complex.exp_nat_mul, Complex.exp_pi_div_two_mul_I]
  rw [he, ← sub_mul, norm_mul, norm_pow, Complex.norm_I, one_pow, mul_one]
  exact exp_taylor_bound hq

/-- A rational reduced angle gives simultaneous sine and cosine certificates. -/
theorem trig_approx {n m : ℕ} {q : ℚ} (hn : 1 ≤ n)
    (hc : angleCheck n m q = true) (hq : |(q : ℝ)| ≤ 1) :
    |Real.cos (50 * Real.log n) - (cosRot q m : ℝ)| ≤ 1 / 10000 ∧
      |Real.sin (50 * Real.log n) - (sinRot q m : ℝ)| ≤ 1 / 10000 := by
  have ha := angleCheck_sound hn hc
  have ht := rotated_taylor_bound hq m
  have hr := (Complex.abs_re_le_norm _).trans ht
  have hi := (Complex.abs_im_le_norm _).trans ht
  simp only [Complex.sub_re, Complex.add_re, Complex.mul_I_re, Complex.ratCast_re,
    Complex.ratCast_im, neg_zero, add_zero, Complex.exp_ofReal_mul_I_re] at hr
  simp only [Complex.sub_im, Complex.add_im, Complex.mul_I_im, Complex.ratCast_re,
    Complex.ratCast_im, zero_add, Complex.exp_ofReal_mul_I_im] at hi
  have hcr := (Real.abs_cos_sub_cos_le (50 * Real.log n)
    ((q : ℝ) + m * Real.pi / 2)).trans ha
  have hsi := (Real.abs_sin_sub_sin_le (50 * Real.log n)
    ((q : ℝ) + m * Real.pi / 2)).trans ha
  constructor
  · have h := abs_add_le (Real.cos (50 * Real.log n) -
      Real.cos ((q : ℝ) + m * Real.pi / 2))
      (Real.cos ((q : ℝ) + m * Real.pi / 2) - (cosRot q m : ℝ))
    rw [sub_add_sub_cancel] at h
    linarith
  · have h := abs_add_le (Real.sin (50 * Real.log n) -
      Real.sin ((q : ℝ) + m * Real.pi / 2))
      (Real.sin ((q : ℝ) + m * Real.pi / 2) - (sinRot q m : ℝ))
    rw [sub_add_sub_cancel] at h
    linarith

end TernaryGoldbach.RSBounds.BacklundBottomCertificates

-- ==== RSBounds.BacklundBottomData ====

/-! Generated by `scripts/gen_backlund_bottom_data.py`; each witness is checked below. -/
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

namespace TernaryGoldbach.RSBounds.BacklundBottomCertificates

def quarterTurns : ℕ → ℕ
  | 1 => 0
  | 2 => 22
  | 3 => 35
  | 4 => 44
  | 5 => 51
  | 6 => 57
  | 7 => 62
  | 8 => 66
  | 9 => 70
  | 10 => 73
  | 11 => 76
  | 12 => 79
  | 13 => 82
  | 14 => 84
  | 15 => 86
  | 16 => 88
  | 17 => 90
  | 18 => 92
  | 19 => 94
  | 20 => 95
  | _ => 0

def reducedAngle : ℕ → ℚ
  | 1 => 0
  | 2 => (312 / 3125)
  | 3 => (-47257 / 1000000)
  | 4 => (624 / 3125)
  | 5 => (361283 / 1000000)
  | 6 => (52583 / 1000000)
  | 7 => (-18773 / 200000)
  | 8 => (936 / 3125)
  | 9 => (-47257 / 500000)
  | 10 => (461123 / 1000000)
  | 11 => (514243 / 1000000)
  | 12 => (152423 / 1000000)
  | 13 => (-557831 / 1000000)
  | 14 => (239 / 40000)
  | 15 => (157013 / 500000)
  | 16 => (399359 / 1000000)
  | 17 => (144499 / 500000)
  | 18 => (2663 / 500000)
  | 19 => (-216453 / 500000)
  | 20 => (560963 / 1000000)
  | _ => 0

def amplitudeNumerator : ℕ → ℕ
  | 1 => 1000000
  | 2 => 707107
  | 3 => 577351
  | 4 => 500000
  | 5 => 447214
  | 6 => 408249
  | 7 => 377965
  | 8 => 353554
  | 9 => 333334
  | 10 => 316228
  | 11 => 301512
  | 12 => 288676
  | 13 => 277351
  | 14 => 267262
  | 15 => 258199
  | 16 => 250000
  | 17 => 242536
  | 18 => 235703
  | 19 => 229416
  | 20 => 223607
  | _ => 0

def rowCheck (n : ℕ) : Bool :=
  angleCheck n (quarterTurns n) (reducedAngle n) &&
    decide (|reducedAngle n| ≤ 1 ∧ 10 ^ 12 ≤ (amplitudeNumerator n) ^ 2 * n)

theorem all_rows_checked : (List.range' 1 20).all rowCheck = true := by decide +kernel

def amplitudeLo (n : ℕ) : ℚ := 1 / n
def amplitudeHi (n : ℕ) : ℚ := (amplitudeNumerator n : ℚ) / 10 ^ 6

def realLo (n : ℕ) : ℚ := min
  (amplitudeLo n * (cosRot (reducedAngle n) (quarterTurns n) - 1 / 10000))
  (amplitudeHi n * (cosRot (reducedAngle n) (quarterTurns n) - 1 / 10000))
def realHi (n : ℕ) : ℚ := max
  (amplitudeLo n * (cosRot (reducedAngle n) (quarterTurns n) + 1 / 10000))
  (amplitudeHi n * (cosRot (reducedAngle n) (quarterTurns n) + 1 / 10000))
def sineLo (n : ℕ) : ℚ := min
  (amplitudeLo n * (sinRot (reducedAngle n) (quarterTurns n) - 1 / 10000))
  (amplitudeHi n * (sinRot (reducedAngle n) (quarterTurns n) - 1 / 10000))
def sineHi (n : ℕ) : ℚ := max
  (amplitudeLo n * (sinRot (reducedAngle n) (quarterTurns n) + 1 / 10000))
  (amplitudeHi n * (sinRot (reducedAngle n) (quarterTurns n) + 1 / 10000))

def weight (n : ℕ) : ℚ := if n = 20 then 1 / 2 else 1

theorem aggregate_checked :
    -(127 / 100 : ℚ) ≤ ∑ n ∈ Finset.Icc 1 20, weight n * realLo n ∧
    (∑ n ∈ Finset.Icc 1 20, weight n * realHi n) ≤ 159 / 100 ∧
    -(125 / 100 : ℚ) ≤ ∑ n ∈ Finset.Icc 1 20, weight n * sineLo n ∧
    (∑ n ∈ Finset.Icc 1 20, weight n * sineHi n) ≤ 125 / 100 := by decide +kernel

end TernaryGoldbach.RSBounds.BacklundBottomCertificates

-- ==== RSBounds.BacklundEulerMaclaurin ====

/-!
# The second-order Euler--Maclaurin step for Backlund's zeta bound

Backlund's equation (8), and consequently his sharp right-edge estimate,
need one more integration by parts than the existing first-order sawtooth
formula. This file proves the local quadrature identity and its sharp
`1/12` error bound directly from Mathlib integration by parts.
-/

open Complex MeasureTheory Set Filter
open scoped Interval Topology

namespace TernaryGoldbach.RSBounds.BacklundEulerMaclaurin

noncomputable def firstWeight (a x : ℝ) : ℂ := ((x - a - 1 / 2 : ℝ) : ℂ)

noncomputable def secondWeight (a x : ℝ) : ℂ :=
  (((x - a) ^ 2 - (x - a) + 1 / 6 : ℝ) / 2 : ℝ)

theorem hasDerivAt_firstWeight (a x : ℝ) :
    HasDerivAt (firstWeight a) 1 x := by
  unfold firstWeight
  convert (((hasDerivAt_id x).sub_const a).sub_const (1 / 2)).ofReal_comp using 1 <;> simp

theorem hasDerivAt_secondWeight (a x : ℝ) :
    HasDerivAt (secondWeight a) (firstWeight a x) x := by
  unfold secondWeight firstWeight
  convert ((((hasDerivAt_id x).sub_const a).pow 2).sub
    ((hasDerivAt_id x).sub_const a) |>.add_const (1 / 6) |>.div_const 2).ofReal_comp using 1 <;>
    simp <;> ring

theorem norm_secondWeight_le (a : ℝ) {x : ℝ} (hx : x ∈ Icc a (a + 1)) :
    ‖secondWeight a x‖ ≤ 1 / 12 := by
  rw [secondWeight, Complex.norm_real, Real.norm_eq_abs, abs_le]
  have hu : 0 ≤ x - a := by linarith [hx.1]
  have hv : x - a ≤ 1 := by linarith [hx.2]
  have hp : (x - a) ^ 2 ≤ x - a := by nlinarith
  constructor <;> nlinarith [sq_nonneg (x - a - 1 / 2)]

/-- The exact one-interval formula, before discarding the Bernoulli weight. -/
theorem local_identity {f g h : ℝ → ℂ} {a : ℝ}
    (hf : ∀ x ∈ Icc a (a + 1), HasDerivAt f (g x) x)
    (hg : ∀ x ∈ Icc a (a + 1), HasDerivAt g (h x) x)
    (hgi : IntervalIntegrable g volume a (a + 1))
    (hhi : IntervalIntegrable h volume a (a + 1)) :
    (f a + f (a + 1)) / 2 - (∫ x in a..a + 1, f x)
      - (g (a + 1) - g a) / 12 =
      -(∫ x in a..a + 1, secondWeight a x * h x) := by
  have hab : a ≤ a + 1 := by linarith
  have hfi : IntervalIntegrable f volume a (a + 1) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact fun x hx => (hf x hx).continuousAt.continuousWithinAt
  have h1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := firstWeight a) (u' := fun _ => (1 : ℂ)) (v := f) (v' := g)
    (fun x _ => hasDerivAt_firstWeight a x)
    (fun x hx => hf x (by simpa [uIcc_of_le hab] using hx))
    intervalIntegrable_const hgi
  have h2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := secondWeight a) (u' := firstWeight a) (v := g) (v' := h)
    (fun x _ => hasDerivAt_secondWeight a x)
    (fun x hx => hg x (by simpa [uIcc_of_le hab] using hx))
    ((show Continuous (firstWeight a) by unfold firstWeight; fun_prop).intervalIntegrable _ _) hhi
  simp only [one_mul] at h1
  rw [h1] at h2
  norm_num [firstWeight, secondWeight] at h2
  unfold secondWeight
  push_cast
  linear_combination h2

/-- A sharp local second-order quadrature bound. -/
theorem local_error_le {f g h : ℝ → ℂ} {a : ℝ}
    (hf : ∀ x ∈ Icc a (a + 1), HasDerivAt f (g x) x)
    (hg : ∀ x ∈ Icc a (a + 1), HasDerivAt g (h x) x)
    (hgi : IntervalIntegrable g volume a (a + 1))
    (hhi : IntervalIntegrable h volume a (a + 1)) :
    ‖(f a + f (a + 1)) / 2 - (∫ x in a..a + 1, f x)
      - (g (a + 1) - g a) / 12‖ ≤
      (1 / 12 : ℝ) * ∫ x in a..a + 1, ‖h x‖ := by
  rw [local_identity hf hg hgi hhi, norm_neg, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.norm_integral_le_of_norm_le (by linarith) _ (hhi.norm.const_mul _)
  · filter_upwards with x hx
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (norm_secondWeight_le a ⟨hx.1.le, hx.2⟩) (norm_nonneg _)

/-- The finite second-order Euler--Maclaurin estimate with an integral
remainder majorant. The hypotheses are derivatives, not a zeta estimate. -/
theorem finite_error_le {f g h : ℝ → ℂ} (N M : ℕ) (hNM : N ≤ M)
    (hf : ∀ x : ℝ, (N : ℝ) ≤ x → HasDerivAt f (g x) x)
    (hg : ∀ x : ℝ, (N : ℝ) ≤ x → HasDerivAt g (h x) x)
    (hc : ContinuousOn h (Ici (N : ℝ))) :
    ‖(∑ k ∈ Finset.Ico N M, f k) + (f M - f N) / 2
        - (∫ x in (N : ℝ)..M, f x) - (g M - g N) / 12‖ ≤
      (1 / 12 : ℝ) * ∫ x in (N : ℝ)..M, ‖h x‖ := by
  have hfc : ContinuousOn f (Ici (N : ℝ)) :=
    fun x hx => (hf x hx).continuousAt.continuousWithinAt
  have hgc : ContinuousOn g (Ici (N : ℝ)) :=
    fun x hx => (hg x hx).continuousAt.continuousWithinAt
  have hint {u v : ℝ} (hu : (N : ℝ) ≤ u) (huv : u ≤ v) :
      IntervalIntegrable f volume u v ∧ IntervalIntegrable g volume u v ∧
        IntervalIntegrable h volume u v := by
    have hsub : uIcc u v ⊆ Ici (N : ℝ) := by
      rw [uIcc_of_le huv]
      exact fun x hx => hu.trans hx.1
    exact ⟨(hfc.mono hsub).intervalIntegrable,
      (hgc.mono hsub).intervalIntegrable, (hc.mono hsub).intervalIntegrable⟩
  induction M, hNM using Nat.le_induction with
  | base => simp
  | succ M hNM ih =>
    have hNM' : (N : ℝ) ≤ M := by exact_mod_cast hNM
    have hM1 : (M : ℝ) ≤ M + 1 := by linarith
    have hI1 := hint (u := N) (v := M) le_rfl hNM'
    have hI2 := hint (u := M) (v := M + 1) hNM' hM1
    have hloc := local_error_le (a := (M : ℝ))
      (fun x hx => hf x (hNM'.trans hx.1))
      (fun x hx => hg x (hNM'.trans hx.1)) hI2.2.1 hI2.2.2
    have hsumF := intervalIntegral.integral_add_adjacent_intervals hI1.1 hI2.1
    have hsumH := intervalIntegral.integral_add_adjacent_intervals hI1.2.2.norm hI2.2.2.norm
    rw [Finset.sum_Ico_succ_top hNM]
    push_cast
    calc
      _ = ‖((∑ k ∈ Finset.Ico N M, f k) + (f M - f N) / 2
          - (∫ x in (N : ℝ)..M, f x) - (g M - g N) / 12)
          + ((f M + f (M + 1)) / 2 - (∫ x in (M : ℝ)..M + 1, f x)
            - (g (M + 1) - g M) / 12)‖ := by
        congr 1
        rw [← hsumF]
        ring
      _ ≤ ‖(∑ k ∈ Finset.Ico N M, f k) + (f M - f N) / 2
          - (∫ x in (N : ℝ)..M, f x) - (g M - g N) / 12‖
          + ‖(f M + f (M + 1)) / 2 - (∫ x in (M : ℝ)..M + 1, f x)
            - (g (M + 1) - g M) / 12‖ := norm_add_le _ _
      _ ≤ (1 / 12 : ℝ) * (∫ x in (N : ℝ)..M, ‖h x‖)
          + (1 / 12 : ℝ) * (∫ x in (M : ℝ)..M + 1, ‖h x‖) :=
        add_le_add ih hloc
      _ = (1 / 12 : ℝ) * ∫ x in (N : ℝ)..M + 1, ‖h x‖ := by
        rw [← mul_add, hsumH]

/-- The infinite-tail form. The limiting and integrability assumptions are
the elementary hypotheses that will be supplied by powers `x^(-s)`. -/
theorem infinite_error_le {f g h : ℝ → ℂ} (N : ℕ) {S : ℂ}
    (hf : ∀ x : ℝ, (N : ℝ) ≤ x → HasDerivAt f (g x) x)
    (hg : ∀ x : ℝ, (N : ℝ) ≤ x → HasDerivAt g (h x) x)
    (hc : ContinuousOn h (Ici (N : ℝ)))
    (hsum : Tendsto (fun M : ℕ => ∑ k ∈ Finset.range M, f k) atTop (𝓝 S))
    (hf0 : Tendsto (fun M : ℕ => f M) atTop (𝓝 0))
    (hg0 : Tendsto (fun M : ℕ => g M) atTop (𝓝 0))
    (hfi : IntegrableOn f (Ioi (N : ℝ)))
    (hhi : IntegrableOn h (Ioi (N : ℝ))) :
    ‖S - (∑ k ∈ Finset.range N, f k) - f N / 2
        - (∫ x in Ioi (N : ℝ), f x) + g N / 12‖ ≤
      (1 / 12 : ℝ) * ∫ x in Ioi (N : ℝ), ‖h x‖ := by
  have hsum' : Tendsto (fun M : ℕ => ∑ k ∈ Finset.Ico N M, f k) atTop
      (𝓝 (S - ∑ k ∈ Finset.range N, f k)) := by
    apply (hsum.sub_const _).congr'
    filter_upwards [eventually_ge_atTop N] with M hM
    exact (Finset.sum_Ico_eq_sub _ hM).symm
  have hIF := intervalIntegral_tendsto_integral_Ioi (N : ℝ) hfi
    tendsto_natCast_atTop_atTop
  have hIH := intervalIntegral_tendsto_integral_Ioi (N : ℝ) hhi.norm
    tendsto_natCast_atTop_atTop
  have hL := (((hsum'.add ((hf0.sub_const (f N)).div_const 2)).sub hIF).sub
    ((hg0.sub_const (g N)).div_const 12)).norm
  have hR := hIH.const_mul (1 / 12 : ℝ)
  have hlim := le_of_tendsto_of_tendsto hL hR
    (show ∀ᶠ M : ℕ in atTop,
      ‖(∑ k ∈ Finset.Ico N M, f k) + (f M - f N) / 2
        - (∫ x in (N : ℝ)..M, f x) - (g M - g N) / 12‖ ≤
        (1 / 12 : ℝ) * ∫ x in (N : ℝ)..M, ‖h x‖ from by
      filter_upwards [eventually_ge_atTop N] with M hM
      exact finite_error_le N M hM hf hg hc)
  convert hlim using 1 <;> congr 1 <;> ring

/-- The regularized version only asks for a limit of `sum − integral`.
Unlike separate convergence, this applies to zeta throughout `Re s > 0`. -/
theorem regularized_infinite_error_le {f g h : ℝ → ℂ} (N : ℕ) {L : ℂ}
    (hf : ∀ x : ℝ, (N : ℝ) ≤ x → HasDerivAt f (g x) x)
    (hg : ∀ x : ℝ, (N : ℝ) ≤ x → HasDerivAt g (h x) x)
    (hc : ContinuousOn h (Ici (N : ℝ)))
    (hsumint : Tendsto (fun M : ℕ => (∑ k ∈ Finset.Ico N M, f k) -
      (∫ x in (N : ℝ)..M, f x)) atTop (𝓝 L))
    (hf0 : Tendsto (fun M : ℕ => f M) atTop (𝓝 0))
    (hg0 : Tendsto (fun M : ℕ => g M) atTop (𝓝 0))
    (hhi : IntegrableOn h (Ioi (N : ℝ))) :
    ‖L - f N / 2 + g N / 12‖ ≤
      (1 / 12 : ℝ) * ∫ x in Ioi (N : ℝ), ‖h x‖ := by
  have hIH := intervalIntegral_tendsto_integral_Ioi (N : ℝ) hhi.norm
    tendsto_natCast_atTop_atTop
  have hL := ((hsumint.add ((hf0.sub_const (f N)).div_const 2)).sub
    ((hg0.sub_const (g N)).div_const 12)).norm
  have hR := hIH.const_mul (1 / 12 : ℝ)
  have hlim := le_of_tendsto_of_tendsto hL hR
    (show ∀ᶠ M : ℕ in atTop,
      ‖((∑ k ∈ Finset.Ico N M, f k) - (∫ x in (N : ℝ)..M, f x)) +
        (f M - f N) / 2 - (g M - g N) / 12‖ ≤
        (1 / 12 : ℝ) * ∫ x in (N : ℝ)..M, ‖h x‖ from by
      filter_upwards [eventually_ge_atTop N] with M hM
      convert finite_error_le N M hM hf hg hc using 1 <;> congr 1 <;> ring)
  convert hlim using 1 <;> congr 1 <;> ring

end TernaryGoldbach.RSBounds.BacklundEulerMaclaurin


