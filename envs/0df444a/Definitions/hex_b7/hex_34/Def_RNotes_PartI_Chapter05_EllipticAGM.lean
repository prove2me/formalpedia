-- Prove2me | Definitions.hex_b7.hex_34.Def_RNotes_PartI_Chapter05_EllipticAGM
-- name    : RNotes_PartI_Chapter05_EllipticAGM
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-04T21:41:23.949744+00:00
-- url     : https://prove2.me/theorems/b734b43f-e9a1-5e87-97cb-693049f18951
-- title:
--   Lost Notebook formalization support module PartI.Chapter05.EllipticAGM
-- statement:
--   Support module `RNotes.PartI.Chapter05.EllipticAGM` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 32 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter05.EllipticAGM of the rnote repository at 163a232e.

import Definitions.hex_d8.hex_36.Def_RNotes_PartI_Chapter05_ClassInvariantDefs
import Mathlib.Analysis.SpecialFunctions.ArithmeticGeometricMean

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Gauss's AGM evaluation of the complete elliptic integral

Part of the statement split of Entries 5.4.1-5.4.4 (Andrews--Berndt, Lost Notebook I,
Section 5.4; Berndt, Notebooks V, Chapter 34). The nome convention is q = exp(pi i tau).
Real powers have real exponents.

Proof roadmap (statements checked numerically at 40-50 digits, 2026-12-01): ChatGPT answer Q18505,
section 2, in chatgpt-answers/Q18505-1dd3eb22.md. The nonvanishing of convergent products is
`RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one` (Foundation/AnalyticQBinomial.lean).
-/

namespace RNotes.PartI.Chapter05.EllipticAGM

open RNotes.PartI.Chapter05.ClassInvariantDefs
open MeasureTheory intervalIntegral Filter Topology
open scoped NNReal

/-- Two-parameter elliptic integral in Gauss's AGM identity. -/
noncomputable def agmIntegral (a b : ℝ≥0) : ℝ :=
  ∫ φ in (0 : ℝ)..Real.pi / 2,
    1 / Real.sqrt ((a : ℝ) ^ 2 * Real.cos φ ^ 2 +
      (b : ℝ) ^ 2 * Real.sin φ ^ 2)

private lemma agmRad_pos (x y t : ℝ) (hx : 0 < x) (hy : 0 < y) :
    0 < x ^ 2 * Real.cos t ^ 2 + y ^ 2 * Real.sin t ^ 2 := by
  by_cases hc : Real.cos t = 0
  · have hs : Real.sin t ^ 2 = 1 := by
      simpa [hc] using Real.sin_sq_add_cos_sq t
    rw [hc, hs]
    simp <;> positivity
  · exact add_pos_of_pos_of_nonneg
      (mul_pos (sq_pos_of_pos hx) (sq_pos_iff.mpr hc))
      (mul_nonneg (sq_nonneg y) (sq_nonneg (Real.sin t)))

/-- Real-valued angular integrand used only for the change of variables. -/
private noncomputable def agmAngle (a b t : ℝ) : ℝ :=
  1 / Real.sqrt (a ^ 2 * Real.cos t ^ 2 + b ^ 2 * Real.sin t ^ 2)

/-- The equivalent integral on the positive half-line. -/
private noncomputable def agmKernel (a b x : ℝ) : ℝ :=
  1 / Real.sqrt ((x ^ 2 + a ^ 2) * (x ^ 2 + b ^ 2))

private lemma agmAngle_cont (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    Continuous (agmAngle a b) := by
  unfold agmAngle
  apply continuous_const.div
  · fun_prop
  · intro t
    exact (Real.sqrt_pos.2 (agmRad_pos a b t ha hb)).ne'

private lemma agm_tan_image_pos (b : ℝ) (hb : 0 < b) :
    (fun t : ℝ => b * Real.tan t) '' Set.Ioo 0 (Real.pi / 2) = Set.Ioi 0 := by
  ext x
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact mul_pos hb (Real.tan_pos_of_pos_of_lt_pi_div_two ht.1 ht.2)
  · intro hx
    refine ⟨Real.arctan (x / b),
      ⟨Real.arctan_pos.2 (div_pos hx hb), Real.arctan_lt_pi_div_two _⟩, ?_⟩
    change b * Real.tan (Real.arctan (x / b)) = x
    rw [Real.tan_arctan]
    field_simp [hb.ne'] <;> ring

private lemma agm_tan_image_full (b : ℝ) (hb : 0 < b) :
    (fun t : ℝ => b * Real.tan t) ''
      Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) = Set.univ := by
  ext x
  constructor
  · intro _
    exact Set.mem_univ x
  · intro _
    refine ⟨Real.arctan (x / b), Real.arctan_mem_Ioo _, ?_⟩
    change b * Real.tan (Real.arctan (x / b)) = x
    rw [Real.tan_arctan]
    field_simp [hb.ne'] <;> ring

private lemma agm_tan_point (a b t : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < Real.cos t) :
    |b * (1 / Real.cos t ^ 2)| • agmKernel a b (b * Real.tan t) =
      agmAngle a b t := by
  have hd : 0 < b * (1 / Real.cos t ^ 2) := by positivity
  have hrad : 0 < a ^ 2 * Real.cos t ^ 2 + b ^ 2 * Real.sin t ^ 2 :=
    agmRad_pos a b t ha hb
  have h1 : (b * Real.tan t) ^ 2 + a ^ 2 =
      (a ^ 2 * Real.cos t ^ 2 + b ^ 2 * Real.sin t ^ 2) /
        Real.cos t ^ 2 := by
    rw [Real.tan_eq_sin_div_cos]
    field_simp [hc.ne'] <;> ring
  have htr : Real.sin t ^ 2 + Real.cos t ^ 2 = 1 :=
    Real.sin_sq_add_cos_sq t
  have h2 : (b * Real.tan t) ^ 2 + b ^ 2 = b ^ 2 / Real.cos t ^ 2 := by
    rw [Real.tan_eq_sin_div_cos]
    field_simp [hc.ne'] <;>
      nlinarith only [htr, congrArg (fun z : ℝ => b ^ 2 * z) htr]
  have hprod : ((b * Real.tan t) ^ 2 + a ^ 2) *
      ((b * Real.tan t) ^ 2 + b ^ 2) =
      (b * (1 / Real.cos t ^ 2)) ^ 2 *
        (a ^ 2 * Real.cos t ^ 2 + b ^ 2 * Real.sin t ^ 2) := by
    rw [h1, h2]
    ring
  unfold agmKernel agmAngle
  rw [abs_of_pos hd, smul_eq_mul, hprod,
    Real.sqrt_mul (sq_nonneg (b * (1 / Real.cos t ^ 2))),
    Real.sqrt_sq hd.le]
  field_simp [hd.ne', (Real.sqrt_pos.2 hrad).ne'] <;> ring

private lemma agm_tan_change (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (s : Set ℝ) (hs : MeasurableSet s)
    (hsub : s ⊆ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    (∫ x in (fun t : ℝ => b * Real.tan t) '' s, agmKernel a b x) =
      ∫ t in s, agmAngle a b t := by
  have hd : ∀ t ∈ s, HasDerivWithinAt (fun u : ℝ => b * Real.tan u)
      (b * (1 / Real.cos t ^ 2)) s t := by
    intro t ht
    exact ((Real.hasDerivAt_tan (Real.cos_pos_of_mem_Ioo (hsub ht)).ne').const_mul b).hasDerivWithinAt
  have hi : Set.InjOn (fun t : ℝ => b * Real.tan t) s := by
    intro x hx y hy hxy
    apply Real.strictMonoOn_tan.injOn (hsub hx) (hsub hy)
    exact mul_left_cancel₀ hb.ne' hxy
  calc
    _ = ∫ t in s, |b * (1 / Real.cos t ^ 2)| • agmKernel a b (b * Real.tan t) :=
      MeasureTheory.integral_image_eq_integral_abs_deriv_smul hs hd hi (agmKernel a b)
    _ = _ := by
      apply setIntegral_congr_fun hs
      intro t ht
      exact agm_tan_point a b t ha hb (Real.cos_pos_of_mem_Ioo (hsub ht))

private lemma agm_half (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (∫ x in Set.Ioi (0 : ℝ), agmKernel a b x) =
      ∫ t in (0 : ℝ)..Real.pi / 2, agmAngle a b t := by
  have hsub : Set.Ioo (0 : ℝ) (Real.pi / 2) ⊆
      Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    intro t ht
    exact ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩
  have h := agm_tan_change a b ha hb _ measurableSet_Ioo hsub
  rw [agm_tan_image_pos b hb] at h
  rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2),
    integral_Ioc_eq_integral_Ioo]
  exact h

private lemma agm_full (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (∫ x : ℝ, agmKernel a b x) =
      2 * (∫ t in (0 : ℝ)..Real.pi / 2, agmAngle a b t) := by
  have h := agm_tan_change a b ha hb
    (Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) measurableSet_Ioo (by intro t ht; exact ht)
  rw [agm_tan_image_full b hb, setIntegral_univ] at h
  have hfull : (∫ x : ℝ, agmKernel a b x) =
      ∫ t in (-(Real.pi / 2))..Real.pi / 2, agmAngle a b t := by
    rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos] :
      -(Real.pi / 2) ≤ Real.pi / 2), integral_Ioc_eq_integral_Ioo]
    exact h
  have heven : (∫ t in (-(Real.pi / 2))..(0 : ℝ), agmAngle a b t) =
      ∫ t in (0 : ℝ)..Real.pi / 2, agmAngle a b t := by
    calc
      _ = ∫ t in (0 : ℝ)..Real.pi / 2, agmAngle a b (-t) := by
        symm
        simpa only [neg_zero] using
          (intervalIntegral.integral_comp_neg (f := agmAngle a b)
            (a := (0 : ℝ)) (b := Real.pi / 2))
      _ = _ := by
        apply intervalIntegral.integral_congr
        intro t ht
        change agmAngle a b (-t) = agmAngle a b t
        simp only [agmAngle, Real.cos_neg, Real.sin_neg, neg_sq]
  have hc := agmAngle_cont a b ha hb
  have hl : IntervalIntegrable (agmAngle a b) volume (-(Real.pi / 2)) 0 :=
    hc.intervalIntegrable _ _
  have hr : IntervalIntegrable (agmAngle a b) volume 0 (Real.pi / 2) :=
    hc.intervalIntegrable _ _
  have hadd := intervalIntegral.integral_add_adjacent_intervals hl hr
  rw [heven] at hadd
  linarith only [hfull, hadd]

private noncomputable def agmSub (a b x : ℝ) : ℝ :=
  (x - a * b / x) / 2

private noncomputable def agmSubDeriv (a b x : ℝ) : ℝ :=
  (1 + a * b / x ^ 2) / 2

private lemma agm_sub_image (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    agmSub a b '' Set.Ioi 0 = Set.univ := by
  ext t
  constructor
  · intro _
    exact Set.mem_univ t
  · intro _
    let r := Real.sqrt (t ^ 2 + a * b)
    have hr : r ^ 2 = t ^ 2 + a * b :=
      Real.sq_sqrt (by positivity)
    have hlt : |t| < r := by
      dsimp only [r]
      apply (Real.lt_sqrt (abs_nonneg t)).2
      rw [sq_abs]
      linarith [mul_pos ha hb]
    let x := t + r
    have hx : 0 < x := by
      dsimp only [x]
      linarith [neg_le_abs t, hlt]
    refine ⟨x, hx, ?_⟩
    have hquad : x ^ 2 - 2 * t * x = a * b := by
      dsimp only [x]
      nlinarith only [hr]
    unfold agmSub
    field_simp [hx.ne'] <;> nlinarith only [hquad]

private lemma agm_sub_inj (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    Set.InjOn (agmSub a b) (Set.Ioi 0) := by
  apply StrictMonoOn.injOn
  intro x hx y hy hxy
  have hx' : 0 < x := hx
  have hy' : 0 < y := hy
  have hdiv : a * b / y < a * b / x :=
    div_lt_div_of_pos_left (mul_pos ha hb) hx' hxy
  unfold agmSub
  linarith only [hxy, hdiv]

private lemma agm_sub_deriv (a b x : ℝ) (hx : 0 < x) :
    HasDerivAt (agmSub a b) (agmSubDeriv a b x) x := by
  have h := ((hasDerivAt_id x).sub
    ((hasDerivAt_const x (a * b)).fun_div (hasDerivAt_id x) hx.ne')).div_const 2
  first | exact h | (have hsimpa_aux := h; simp [agmSub, agmSubDeriv, id, neg_div, sub_neg_eq_add] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := h; simp [agmSub, agmSubDeriv, id, neg_div, sub_neg_eq_add] at hsimpa_aux ⊢; exact hsimpa_aux) | simpa [agmSub, agmSubDeriv, id, neg_div, sub_neg_eq_add] using h

private lemma agm_sub_point (a b x : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hx : 0 < x) :
    |agmSubDeriv a b x| •
      agmKernel (Real.sqrt (a * b)) ((a + b) / 2) (agmSub a b x) =
      2 * agmKernel a b x := by
  have hd : 0 < agmSubDeriv a b x := by
    unfold agmSubDeriv
    positivity
  have hp : 0 < (x ^ 2 + a ^ 2) * (x ^ 2 + b ^ 2) := by positivity
  have hprod :
      (agmSub a b x ^ 2 + Real.sqrt (a * b) ^ 2) *
        (agmSub a b x ^ 2 + ((a + b) / 2) ^ 2) =
      (agmSubDeriv a b x / 2) ^ 2 *
        ((x ^ 2 + a ^ 2) * (x ^ 2 + b ^ 2)) := by
    rw [Real.sq_sqrt (mul_nonneg ha.le hb.le)]
    unfold agmSub agmSubDeriv
    field_simp [hx.ne'] <;> ring
  unfold agmKernel
  rw [abs_of_pos hd, smul_eq_mul, hprod,
    Real.sqrt_mul (sq_nonneg (agmSubDeriv a b x / 2)),
    Real.sqrt_sq (div_nonneg hd.le (by norm_num : (0 : ℝ) ≤ 2))]
  field_simp [hd.ne', (Real.sqrt_pos.2 hp).ne'] <;> ring

private lemma agm_sub_change (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (∫ x : ℝ, agmKernel (Real.sqrt (a * b)) ((a + b) / 2) x) =
      2 * (∫ x in Set.Ioi (0 : ℝ), agmKernel a b x) := by
  have hd : ∀ x ∈ Set.Ioi (0 : ℝ),
      HasDerivWithinAt (agmSub a b) (agmSubDeriv a b x) (Set.Ioi 0) x := by
    intro x hx
    exact (agm_sub_deriv a b x hx).hasDerivWithinAt
  have h := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    measurableSet_Ioi hd (agm_sub_inj a b ha hb)
    (agmKernel (Real.sqrt (a * b)) ((a + b) / 2))
  rw [agm_sub_image a b ha hb, setIntegral_univ] at h
  calc
    _ = ∫ x in Set.Ioi (0 : ℝ), |agmSubDeriv a b x| •
        agmKernel (Real.sqrt (a * b)) ((a + b) / 2) (agmSub a b x) := h
    _ = ∫ x in Set.Ioi (0 : ℝ), (2 : ℝ) * agmKernel a b x := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x hx
      exact agm_sub_point a b x ha hb hx
    _ = _ := by rw [MeasureTheory.integral_const_mul]

/-- Gauss's one-step arithmetic-geometric mean invariance of the integral.
Source context: classical elliptic-integral theory underlying
Andrews--Berndt, Lost Notebook I, Sec. 5.4; Berndt, Notebooks V, Ch. 34. -/
theorem agmIntegral_step (a b : ℝ≥0) (ha : 0 < a) (hb : 0 < b) :
    agmIntegral a b =
      agmIntegral (NNReal.sqrt (a * b)) ((a + b) / 2) := by
  have haR : 0 < (a : ℝ) := by exact_mod_cast ha
  have hbR : 0 < (b : ℝ) := by exact_mod_cast hb
  have hg : 0 < Real.sqrt ((a : ℝ) * (b : ℝ)) :=
    Real.sqrt_pos.2 (mul_pos haR hbR)
  have hm : 0 < ((a : ℝ) + (b : ℝ)) / 2 := by positivity
  have hhalf := agm_half (a : ℝ) (b : ℝ) haR hbR
  have hfull := agm_full (Real.sqrt ((a : ℝ) * (b : ℝ)))
    (((a : ℝ) + (b : ℝ)) / 2) hg hm
  have hsub := agm_sub_change (a : ℝ) (b : ℝ) haR hbR
  have h : (∫ t in (0 : ℝ)..Real.pi / 2, agmAngle (a : ℝ) (b : ℝ) t) =
      ∫ t in (0 : ℝ)..Real.pi / 2,
        agmAngle (Real.sqrt ((a : ℝ) * (b : ℝ))) (((a : ℝ) + (b : ℝ)) / 2) t := by
    linarith only [hhalf, hfull, hsub]
  simpa only [agmIntegral, agmAngle, Real.coe_sqrt, NNReal.coe_mul,
    NNReal.coe_div, NNReal.coe_add, NNReal.coe_two] using h

/-- Continuity of the two-parameter integral at positive parameters.
Source context: Gauss's AGM method underlying Andrews--Berndt,
Lost Notebook I, Sec. 5.4; Berndt, Notebooks V, Ch. 34. -/
theorem agmIntegral_continuousAt (a b : ℝ≥0) (ha : 0 < a) (hb : 0 < b) :
    ContinuousAt (fun p : ℝ≥0 × ℝ≥0 => agmIntegral p.1 p.2) (a, b) := by
  let S : Set (ℝ≥0 × ℝ≥0) := {p | 0 < p.1 ∧ 0 < p.2}
  have hS : IsOpen S := by
    have hI : IsOpen (Set.Ioi (0 : ℝ≥0)) := isOpen_Ioi' (0 : ℝ≥0)
    have hF : IsOpen (Set.preimage (Prod.fst : ℝ≥0 × ℝ≥0 → ℝ≥0)
        (Set.Ioi (0 : ℝ≥0))) :=
      hI.preimage continuous_fst
    have hG : IsOpen (Set.preimage (Prod.snd : ℝ≥0 × ℝ≥0 → ℝ≥0)
        (Set.Ioi (0 : ℝ≥0))) :=
      hI.preimage continuous_snd
    exact hF.inter hG
  let f : S → ℝ → ℝ := fun p t =>
    1 / Real.sqrt ((p.val.1 : ℝ) ^ 2 * Real.cos t ^ 2 +
      (p.val.2 : ℝ) ^ 2 * Real.sin t ^ 2)
  have hf : Continuous (Function.uncurry f) := by
    change Continuous (fun p : S × ℝ =>
      1 / Real.sqrt ((p.1.val.1 : ℝ) ^ 2 * Real.cos p.2 ^ 2 +
        (p.1.val.2 : ℝ) ^ 2 * Real.sin p.2 ^ 2))
    have hval : Continuous (fun p : S × ℝ => p.1.val) :=
      continuous_subtype_val.comp continuous_fst
    have h1 : Continuous (fun p : S × ℝ => (p.1.val.1 : ℝ)) :=
      NNReal.continuous_coe.comp (continuous_fst.comp hval)
    have h2 : Continuous (fun p : S × ℝ => (p.1.val.2 : ℝ)) :=
      NNReal.continuous_coe.comp (continuous_snd.comp hval)
    apply continuous_const.div
    · exact Real.continuous_sqrt.comp
        (((h1.pow 2).mul ((Real.continuous_cos.comp continuous_snd).pow 2)).add
          ((h2.pow 2).mul ((Real.continuous_sin.comp continuous_snd).pow 2)))
    · intro p
      have hp : 0 < p.1.val.1 ∧ 0 < p.1.val.2 := p.1.property
      exact (Real.sqrt_pos.2 (agmRad_pos _ _ _
        (by exact_mod_cast hp.1) (by exact_mod_cast hp.2))).ne'
  have hi : Continuous (fun p : S => ∫ t in (0 : ℝ)..Real.pi / 2, f p t) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hf _ _
  have hOn : ContinuousOn (fun p : ℝ≥0 × ℝ≥0 => agmIntegral p.1 p.2) S := by
    rw [continuousOn_iff_continuous_restrict]
    change Continuous (fun p : S => ∫ t in (0 : ℝ)..Real.pi / 2, f p t)
    exact hi
  exact hOn.continuousAt (hS.mem_nhds (show (a, b) ∈ S from ⟨ha, hb⟩))

/-- The diagonal integral is elementary.
Source context: Gauss's AGM method underlying Andrews--Berndt,
Lost Notebook I, Sec. 5.4; Berndt, Notebooks V, Ch. 34. -/
theorem agmIntegral_diagonal (a : ℝ≥0) (ha : 0 < a) :
    agmIntegral a a = Real.pi / (2 * (a : ℝ)) := by
  have haR : 0 < (a : ℝ) := by exact_mod_cast ha
  calc
    agmIntegral a a = ∫ _ in (0 : ℝ)..Real.pi / 2, 1 / (a : ℝ) := by
      unfold agmIntegral
      apply intervalIntegral.integral_congr
      intro t ht
      change 1 / Real.sqrt ((a : ℝ) ^ 2 * Real.cos t ^ 2 +
        (a : ℝ) ^ 2 * Real.sin t ^ 2) = 1 / (a : ℝ)
      have hr : (a : ℝ) ^ 2 * Real.cos t ^ 2 +
          (a : ℝ) ^ 2 * Real.sin t ^ 2 = (a : ℝ) ^ 2 := by
        rw [← mul_add, show Real.cos t ^ 2 + Real.sin t ^ 2 = 1 by
          linarith [Real.sin_sq_add_cos_sq t], mul_one]
      rw [hr, Real.sqrt_sq haR.le]
    _ = _ := by
      rw [intervalIntegral.integral_const]
      simp only [sub_zero, smul_eq_mul]
      field_simp [haR.ne'] <;> ring

/-- Gauss's AGM evaluation of the two-parameter integral, obtained by
iteration, continuity and the diagonal formula.
Source context: Andrews--Berndt, Lost Notebook I, Sec. 5.4;
Berndt, Notebooks V, Ch. 34. -/
theorem agmIntegral_eq (a b : ℝ≥0) (ha : 0 < a) (hb : 0 < b) :
    agmIntegral a b = Real.pi / (2 * (NNReal.agm a b : ℝ)) := by
  have hp (n : ℕ) :
      0 < (NNReal.agmSequences a b n).1 ∧
      0 < (NNReal.agmSequences a b n).2 ∧
      agmIntegral (NNReal.agmSequences a b n).1
        (NNReal.agmSequences a b n).2 = agmIntegral a b := by
    induction n with
    | zero =>
      rw [NNReal.agmSequences_zero]
      exact ⟨NNReal.sqrt_pos.2 (mul_pos ha hb),
        div_pos (add_pos ha hb) (by norm_num),
        (agmIntegral_step a b ha hb).symm⟩
    | succ n ih =>
      rw [NNReal.agmSequences_succ']
      exact ⟨NNReal.sqrt_pos.2 (mul_pos ih.1 ih.2.1),
        div_pos (add_pos ih.1 ih.2.1) (by norm_num),
        (agmIntegral_step _ _ ih.1 ih.2.1).symm.trans ih.2.2⟩
  have hseq : Tendsto (NNReal.agmSequences a b) atTop
      (𝓝 (NNReal.agm a b, NNReal.agm a b)) := by
    simpa only [Prod.mk.eta] using
      (NNReal.tendsto_agmSequences_fst_agm (x := a) (y := b)).prodMk_nhds
        (NNReal.tendsto_agmSequences_snd_agm (x := a) (y := b))
  have hm := NNReal.agm_pos ha hb
  have hlim : Tendsto (fun n : ℕ =>
      agmIntegral (NNReal.agmSequences a b n).1 (NNReal.agmSequences a b n).2)
      atTop (𝓝 (agmIntegral (NNReal.agm a b) (NNReal.agm a b))) :=
    (agmIntegral_continuousAt _ _ hm hm).tendsto.comp hseq
  have hconst : Tendsto (fun n : ℕ =>
      agmIntegral (NNReal.agmSequences a b n).1 (NNReal.agmSequences a b n).2)
      atTop (𝓝 (agmIntegral a b)) := by
    exact tendsto_const_nhds.congr (fun n => (hp n).2.2.symm)
  exact (tendsto_nhds_unique hconst hlim).trans (agmIntegral_diagonal _ hm)

private lemma elliptic_sq_lt_one (k : ℝ) (hk0 : 0 ≤ k) (hk1 : k < 1) :
    k ^ 2 < 1 := by
  nlinarith [mul_pos (sub_pos.mpr hk1) (show 0 < 1 + k by linarith)]

private lemma compl_pos_of_range (k : ℝ) (hk0 : 0 ≤ k) (hk1 : k < 1) :
    0 < compl k := by
  unfold ClassInvariantDefs.compl
  exact Real.sqrt_pos.2 (sub_pos.mpr (elliptic_sq_lt_one k hk0 hk1))

/-- The repo's complete elliptic integral equals pi/(2 AGM(1,k')).
Source context: Andrews--Berndt, Lost Notebook I, Sec. 5.4;
Berndt, Notebooks V, Ch. 34. -/
theorem ellipticK_eq_agm (k : ℝ) (hk0 : 0 ≤ k) (hk1 : k < 1) :
    completeEllipticK k =
      Real.pi / (2 * (NNReal.agm 1 (Real.toNNReal (compl k)) : ℝ)) := by
  have hc := compl_pos_of_range k hk0 hk1
  have hcoe : (Real.toNNReal (compl k) : ℝ) = compl k :=
    Real.coe_toNNReal _ hc.le
  have hbR : 0 < (Real.toNNReal (compl k) : ℝ) := by rw [hcoe]; exact hc
  have hb : 0 < Real.toNNReal (compl k) := by exact_mod_cast hbR
  have hsq : compl k ^ 2 = 1 - k ^ 2 := by
    unfold ClassInvariantDefs.compl
    exact Real.sq_sqrt (sub_pos.mpr (elliptic_sq_lt_one k hk0 hk1)).le
  calc
    completeEllipticK k = agmIntegral 1 (Real.toNNReal (compl k)) := by
      unfold completeEllipticK agmIntegral
      apply intervalIntegral.integral_congr
      intro t ht
      simp only [NNReal.coe_one, hcoe, one_pow, one_mul, hsq]
      have hr : Real.cos t ^ 2 + (1 - k ^ 2) * Real.sin t ^ 2 =
          1 - k ^ 2 * Real.sin t ^ 2 := by
        nlinarith only [Real.sin_sq_add_cos_sq t]
      rw [hr]
    _ = _ := agmIntegral_eq 1 (Real.toNNReal (compl k)) (by norm_num) hb

private lemma ellipticRad_pos (k t : ℝ) (hk0 : 0 ≤ k) (hk1 : k < 1) :
    0 < 1 - k ^ 2 * Real.sin t ^ 2 := by
  have hs : Real.sin t ^ 2 ≤ 1 := by
    nlinarith [Real.sin_sq_add_cos_sq t, sq_nonneg (Real.cos t)]
  have hm := mul_le_mul_of_nonneg_left hs (sq_nonneg k)
  have hk := elliptic_sq_lt_one k hk0 hk1
  nlinarith only [hm, hk]

private lemma ellipticIntegrand_continuous (k : ℝ) (hk0 : 0 ≤ k) (hk1 : k < 1) :
    Continuous (fun t : ℝ => 1 / Real.sqrt (1 - k ^ 2 * Real.sin t ^ 2)) := by
  apply continuous_const.div
  · fun_prop
  · intro t
    exact (Real.sqrt_pos.2 (ellipticRad_pos k t hk0 hk1)).ne'

private lemma completeEllipticK_pos (k : ℝ) (hk0 : 0 ≤ k) (hk1 : k < 1) :
    0 < completeEllipticK k := by
  unfold completeEllipticK
  apply intervalIntegral.integral_pos (by positivity)
    (ellipticIntegrand_continuous k hk0 hk1).continuousOn
  · intro t ht
    exact (one_div_pos.mpr (Real.sqrt_pos.2 (ellipticRad_pos k t hk0 hk1))).le
  · refine ⟨0, ⟨le_rfl, by positivity⟩, ?_⟩
    exact one_div_pos.mpr (Real.sqrt_pos.2 (ellipticRad_pos k 0 hk0 hk1))

/-- Strict monotonicity of the complete elliptic integral on [0,1).
Source context: elliptic-integral theory used in Andrews--Berndt,
Lost Notebook I, Sec. 5.4; Berndt, Notebooks V, Ch. 34. -/
theorem ellipticK_strict_mono (a b : ℝ) (ha : 0 ≤ a) (hab : a < b)
    (hb : b < 1) : completeEllipticK a < completeEllipticK b := by
  have hb0 : 0 ≤ b := ha.trans hab.le
  have ha1 : a < 1 := hab.trans hb
  have hsq : a ^ 2 < b ^ 2 := by
    nlinarith [mul_pos (sub_pos.mpr hab) (show 0 < b + a by linarith)]
  unfold completeEllipticK
  apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (by positivity) (ellipticIntegrand_continuous a ha ha1).continuousOn
    (ellipticIntegrand_continuous b hb0 hb).continuousOn
  · intro t ht
    apply one_div_le_one_div_of_le (Real.sqrt_pos.2 (ellipticRad_pos b t hb0 hb))
    apply Real.sqrt_le_sqrt
    exact sub_le_sub_left (mul_le_mul_of_nonneg_right hsq.le (sq_nonneg (Real.sin t))) 1
  · refine ⟨Real.pi / 2, ⟨by positivity, le_rfl⟩, ?_⟩
    apply one_div_lt_one_div_of_lt
      (Real.sqrt_pos.2 (ellipticRad_pos b _ hb0 hb))
    apply Real.sqrt_lt_sqrt (ellipticRad_pos b _ hb0 hb).le
    simp only [Real.sin_pi_div_two, one_pow, mul_one]
    exact sub_lt_sub_left hsq 1

private lemma compl_lt_one_of_pos (k : ℝ) (hk0 : 0 < k) (hk1 : k < 1) :
    compl k < 1 := by
  unfold ClassInvariantDefs.compl
  have hnonneg : 0 ≤ 1 - k ^ 2 := by
    exact (sub_pos.mpr (elliptic_sq_lt_one k hk0.le hk1)).le
  have hlt : 1 - k ^ 2 < 1 := by
    nlinarith [sq_pos_of_pos hk0]
  simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt hnonneg hlt

private lemma period_ratio_lt_of_lt (x y : ℝ) (hx : 0 < x) (hxy : x < y)
    (hy : y < 1) :
    completeEllipticK (compl y) / completeEllipticK y <
      completeEllipticK (compl x) / completeEllipticK x := by
  have hy0 : 0 < y := hx.trans hxy
  have hx1 : x < 1 := hxy.trans hy
  have hcx := compl_pos_of_range x hx.le hx1
  have hcy := compl_pos_of_range y hy0.le hy
  have hcx1 := compl_lt_one_of_pos x hx hx1
  have hcyx : compl y < compl x := by
    unfold ClassInvariantDefs.compl
    apply Real.sqrt_lt_sqrt
    · exact (sub_pos.mpr (elliptic_sq_lt_one y hy0.le hy)).le
    · nlinarith [mul_pos (sub_pos.mpr hxy) (show 0 < y + x by linarith)]
  have hK := ellipticK_strict_mono x y hx.le hxy hy
  have hKc := ellipticK_strict_mono (compl y) (compl x) hcy.le hcyx hcx1
  calc
    _ < completeEllipticK (compl x) / completeEllipticK y :=
      div_lt_div_of_pos_right hKc (completeEllipticK_pos y hy0.le hy)
    _ < _ := div_lt_div_of_pos_left
      (completeEllipticK_pos (compl x) hcx.le hcx1)
      (completeEllipticK_pos x hx.le hx1) hK

/-- The elliptic period ratio determines its modulus uniquely in (0,1).
Source context: Andrews--Berndt, Lost Notebook I, Sec. 5.4;
Berndt, Notebooks V, Ch. 34. -/
theorem period_ratio_injective (k l : ℝ) (hk0 : 0 < k) (hk1 : k < 1)
    (hl0 : 0 < l) (hl1 : l < 1)
    (h : completeEllipticK (compl k) / completeEllipticK k =
      completeEllipticK (compl l) / completeEllipticK l) : k = l := by
  rcases lt_trichotomy k l with hkl | he | hlk
  · exact False.elim ((ne_of_lt (period_ratio_lt_of_lt k l hk0 hkl hl1)) h.symm)
  · exact he
  · exact False.elim ((ne_of_lt (period_ratio_lt_of_lt l k hl0 hlk hk1)) h)

end RNotes.PartI.Chapter05.EllipticAGM


