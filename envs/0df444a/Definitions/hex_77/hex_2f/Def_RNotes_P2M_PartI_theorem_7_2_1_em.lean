-- Prove2me | Definitions.hex_77.hex_2f.Def_RNotes_P2M_PartI_theorem_7_2_1_em
-- name    : RNotes_P2M_PartI_theorem_7_2_1_em
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T03:08:05.856873+00:00
-- url     : https://prove2.me/theorems/772f64cb-d6d5-5337-abe7-57e8ea3445d1
-- title:
--   Lost Notebook formalization support module P2M.PartI.theorem_7_2_1_em
-- statement:
--   Support module `RNotes.P2M.PartI.theorem_7_2_1_em` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 28 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.theorem_7_2_1_em of the rnote repository at 4d5ddaa8.

import Mathlib
import Definitions.hex_7a.hex_45.Def_RamanujanLostNotebook_PartI_ch07_ch07Character
import Definitions.hex_c3.hex_00.Def_RamanujanLostNotebook_PartI_ch07_ch07Moment
import Definitions.hex_ed.hex_9e.Def_RamanujanLostNotebook_PartI_ch07_ch07Coefficient
import Definitions.hex_93.hex_52.Def_RNotes_P2M_PartI_theorem_7_2_1_aux
import Definitions.hex_0b.hex_04.Def_RNotes_P2M_PartI_theorem_7_2_1_kernel
import Definitions.hex_cc.hex_1f.Def_RNotes_P2M_PartI_theorem_7_2_1_lambert
import Definitions.hex_ae.hex_95.Def_RNotes_P2M_PartI_theorem_7_2_1_const

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Euler–Maclaurin machinery for the odd-character expansion, general `k`

Helper file (no Prove2Me node header), imported by `theorem_7_2_1_expansion`.
The generic Euler–Maclaurin block is ported from `entry_7_3_1_expansion` with
`J n := iteratedDeriv n (ch07Kernel k χ)`.
-/

noncomputable section
open Filter Asymptotics Set MeasureTheory
open scoped BigOperators
namespace RamanujanLostNotebook.PartI
namespace Ch721EM

open Ch721Kernel Ch721Lambert Ch721Exp Ch721Const

variable {k : ℕ} {χ : ℕ → ℝ}

abbrev ch07J (k : ℕ) (χ : ℕ → ℝ) (j : ℕ) : ℝ → ℝ := iteratedDeriv j (ch07Kernel k χ)

/-- `exp(-(r*x)) = exp(-x)^r`. -/
lemma ch07_exp_pow (x : ℝ) (r : ℕ) :
    Real.exp (-(r : ℝ) * x) = Real.exp (-x) ^ r := by
  rw [← Real.exp_nat_mul]
  congr 1
  ring

/-- `exp(-((m+1)*x)) = exp(-x)^(m+1)`. -/
lemma ch07_exp_index (x : ℝ) (m : ℕ) :
    Real.exp (-(((m : ℝ) + 1) * x)) = Real.exp (-x) ^ (m + 1) := by
  rw [← ch07_exp_pow x (m + 1)]
  congr 1 <;> push_cast <;> ring

/-- The iterated derivatives of the kernel are continuous. -/
lemma ch07J_continuous (hk : 1 ≤ k) (j : ℕ) : Continuous (ch07J k χ j) :=
  ContDiff.continuous_iteratedDeriv' j ((ch07Kernel_smooth (χ := χ) k hk).of_le le_top)

/-- The iterated derivatives differentiate to the next one. -/
lemma ch07J_deriv (hk : 1 ≤ k) (j : ℕ) (t : ℝ) :
    HasDerivAt (ch07J k χ j) (ch07J k χ (j + 1) t) t := by
  change HasDerivAt (iteratedDeriv j (ch07Kernel k χ))
    (iteratedDeriv (j + 1) (ch07Kernel k χ) t) t
  rw [iteratedDeriv_succ]
  exact ((ContDiff.differentiable_iteratedDeriv' j
    ((ch07Kernel_smooth (χ := χ) k hk).of_le le_top)) t).hasDerivAt

/-- `J 0 = K`. -/
lemma ch07J_zero : ch07J k χ 0 = ch07Kernel k χ := iteratedDeriv_zero

/-- `J 1 = K'`. -/
lemma ch07J_one : ch07J k χ 1 = iteratedDeriv 1 (ch07Kernel k χ) := rfl

/-- Uniform exponential bound for the jets. -/
lemma ch07J_bound (hk : 1 ≤ k) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → ‖ch07J k χ n t‖ ≤ C * Real.exp (-t) :=
  ch07Kernel_jet_bound (χ := χ) k hk n

/-- The jets tend to zero along `M*h`. -/
lemma ch07J_end (hk : 1 ≤ k) (n : ℕ) (h : ℝ) (hh : 0 < h) :
    Tendsto (fun M : ℕ => ch07J k χ n ((M : ℝ) * h)) atTop (nhds 0) := by
  obtain ⟨C, hC, hb⟩ := ch07J_bound (k := k) (χ := χ) hk n
  have hq := Real.exp_pos (-h)
  have hq1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hh)
  have ht : Tendsto (fun M : ℕ => C * Real.exp (-((M : ℝ) * h))) atTop (nhds 0) := by
    have hpow := (tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq1).const_mul C
    have heq : (fun M : ℕ => C * Real.exp (-((M : ℝ) * h))) =
        (fun M : ℕ => C * (Real.exp (-h)) ^ M) := by
      funext M
      rw [show -((M : ℝ) * h) = -(M : ℝ) * h by ring,
        ch07_exp_pow h M]
    rw [heq]
    simpa only [mul_zero] using hpow
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simp only [sub_zero]
  exact squeeze_zero (fun M => norm_nonneg _) (fun M => hb _ (by positivity)) ht

/-! ## The generic Euler–Maclaurin block -/

/-- A single cell of Euler–Maclaurin, with no periodic-extension
regularity problem at integer boundaries. -/
lemma ch07_cell_parts (f g : ℝ → ℝ) (hf : ∀ t, HasDerivAt f (g t) t)
    (hg : Continuous g) (j : ℕ) (a h : ℝ) :
    h * (∫ t : ℝ in (0 : ℝ)..1, bernoulliFun (j + 1) t * g (a + h * t)) =
      bernoulliFun (j + 1) 1 * f (a + h) -
      bernoulliFun (j + 1) 0 * f a -
      ((j + 1 : ℕ) : ℝ) * (∫ t : ℝ in (0 : ℝ)..1, bernoulliFun j t * f (a + h * t)) := by
  have ha (t : ℝ) : HasDerivAt (fun u : ℝ => a + h * u) h t := by
    simpa only [id_eq, mul_one] using ((hasDerivAt_id t).const_mul h).const_add a
  have hd (t : ℝ) : HasDerivAt (fun u : ℝ => f (a + h * u))
      (g (a + h * t) * h) t := (hf (a + h * t)).comp t (ha t)
  have hb (t : ℝ) : HasDerivAt (bernoulliFun (j + 1))
      (((j + 1 : ℕ) : ℝ) * bernoulliFun j t) t := by
    simpa only [Nat.add_sub_cancel] using hasDerivAt_bernoulliFun (j + 1) t
  have hgc : Continuous (fun t : ℝ => g (a + h * t) * h) :=
    (hg.comp (by fun_prop : Continuous (fun t : ℝ => a + h * t))).mul continuous_const
  have hbc : Continuous (fun t : ℝ => ((j + 1 : ℕ) : ℝ) * bernoulliFun j t) :=
    continuous_const.mul (continuous_bernoulliFun j)
  have hi := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (a := (0 : ℝ)) (b := (1 : ℝ))
    (fun t _ => hb t) (fun t _ => hd t)
    (hbc.intervalIntegrable _ _) (hgc.intervalIntegrable _ _)
  change (∫ t : ℝ in (0 : ℝ)..1,
      bernoulliFun (j + 1) t * (g (a + h * t) * h)) =
    bernoulliFun (j + 1) 1 * f (a + h * 1) -
    bernoulliFun (j + 1) 0 * f (a + h * 0) -
    (∫ t : ℝ in (0 : ℝ)..1,
      (((j + 1 : ℕ) : ℝ) * bernoulliFun j t) * f (a + h * t)) at hi
  have hleft :
      (∫ t : ℝ in (0 : ℝ)..1,
        bernoulliFun (j + 1) t * (g (a + h * t) * h)) =
      h * (∫ t : ℝ in (0 : ℝ)..1, bernoulliFun (j + 1) t * g (a + h * t)) := by
    rw [show (fun t : ℝ => bernoulliFun (j + 1) t * (g (a + h * t) * h)) =
        (fun t : ℝ => (bernoulliFun (j + 1) t * g (a + h * t)) * h) by
      funext t; ring, intervalIntegral.integral_mul_const, mul_comm]
  have hright :
      (∫ t : ℝ in (0 : ℝ)..1,
        (((j + 1 : ℕ) : ℝ) * bernoulliFun j t) * f (a + h * t)) =
      ((j + 1 : ℕ) : ℝ) * (∫ t : ℝ in (0 : ℝ)..1, bernoulliFun j t * f (a + h * t)) := by
    simp only [mul_assoc, intervalIntegral.integral_const_mul]
  rw [hleft, hright, mul_one, mul_zero, add_zero] at hi
  exact hi

/-- The cell moment. -/
def ch07CellMoment (f : ℝ → ℝ) (j : ℕ) (h : ℝ) (M : ℕ) : ℝ :=
  ∑ m ∈ Finset.range M,
    (∫ t : ℝ in (0 : ℝ)..1, bernoulliFun j t * f ((m : ℝ) * h + h * t))

/-- All higher Bernoulli boundary terms telescope over adjacent cells. -/
lemma ch07_moment_parts (f g : ℝ → ℝ)
    (hf : ∀ t, HasDerivAt f (g t) t) (hg : Continuous g)
    (j : ℕ) (hj : j ≠ 0) (h : ℝ) (M : ℕ) :
    h * ch07CellMoment g (j + 1) h M =
      bernoulliFun (j + 1) 0 * (f ((M : ℝ) * h) - f 0) -
        ((j + 1 : ℕ) : ℝ) * ch07CellMoment f j h M := by
  induction M with
  | zero => simp [ch07CellMoment]
  | succ M ih =>
    have hc := ch07_cell_parts f g hf hg j ((M : ℝ) * h) h
    rw [bernoulliFun_endpoints_eq_of_ne_one (by omega : j + 1 ≠ 1),
      show (M : ℝ) * h + h = ((M : ℝ) + 1) * h by ring] at hc
    simp only [Nat.cast_add, Nat.cast_one] at hc
    simp only [ch07CellMoment, Finset.sum_range_succ, Nat.cast_succ] at ih ⊢
    linear_combination ih + hc

/-- The first cell identity expresses a right-endpoint sum in terms of
the zeroth and first Bernoulli moments. -/
lemma ch07_right_sum (f g : ℝ → ℝ)
    (hf : ∀ t, HasDerivAt f (g t) t) (hg : Continuous g)
    (h : ℝ) (M : ℕ) :
    (∑ m ∈ Finset.range M, f (((m : ℝ) + 1) * h)) =
      ch07CellMoment f 0 h M + h * ch07CellMoment g 1 h M +
        (f ((M : ℝ) * h) - f 0) / 2 := by
  induction M with
  | zero => simp [ch07CellMoment]
  | succ M ih =>
    have hc := ch07_cell_parts f g hf hg 0 ((M : ℝ) * h) h
    rw [show (M : ℝ) * h + h = ((M : ℝ) + 1) * h by ring] at hc
    have hB1 : bernoulliFun 1 1 = (1 / 2 : ℝ) := by
      norm_num [bernoulliFun_one]
    have hB0 : bernoulliFun 1 0 = -(1 / 2 : ℝ) := by
      norm_num [bernoulliFun_one]
    simp only [Nat.zero_add, Nat.cast_one, one_mul, hB1, hB0] at hc
    simp only [ch07CellMoment, Finset.sum_range_succ, Nat.cast_succ] at ih ⊢
    linear_combination ih - hc

/-- Recover the asymptotic of a function from a derivative remainder,
using its independently established right-hand constant term. -/
lemma ch07_integrate_littleO (f g : ℝ → ℝ) (j : ℕ)
    (hf : Tendsto f (nhdsWithin 0 (Ioi 0)) (nhds 0))
    (hd : ∀ x : ℝ, 0 < x → HasDerivAt f (g x) x)
    (hg : g =o[nhdsWithin 0 (Ioi 0)] (fun x : ℝ => x ^ j)) :
    f =o[nhdsWithin 0 (Ioi 0)] (fun x : ℝ => x ^ (j + 1)) := by
  rw [isLittleO_iff] at hg ⊢
  intro ε hε
  have hm : {t : ℝ | ‖g t‖ ≤ ε * ‖t ^ j‖} ∈ nhdsWithin 0 (Ioi 0) := hg hε
  obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hm
  have hI : Ioo (0 : ℝ) δ ∈ nhdsWithin 0 (Ioi 0) :=
    mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨δ, hδ, Subset.rfl⟩
  filter_upwards [hI] with x hx
  have hx0 : 0 < x := hx.1
  have hyset : Ioo (0 : ℝ) x ∈ nhdsWithin 0 (Ioi 0) :=
    mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨x, hx0, Subset.rfl⟩
  have hnorm : ∀ᶠ y in nhdsWithin 0 (Ioi 0),
      ‖f x - f y‖ ≤ ε * x ^ (j + 1) := by
    filter_upwards [hyset] with y hy
    have hder (t : ℝ) (ht : t ∈ Icc y x) : DifferentiableAt ℝ f t :=
      (hd t (hy.1.trans_le ht.1)).differentiableAt
    have hb (t : ℝ) (ht : t ∈ Icc y x) : ‖deriv f t‖ ≤ ε * x ^ j := by
      have ht0 : 0 < t := hy.1.trans_le ht.1
      have htδ : t ∈ Ioo (0 : ℝ) δ := ⟨ht0, ht.2.trans_lt hx.2⟩
      have htbound : ‖g t‖ ≤ ε * ‖t ^ j‖ := hsub htδ
      rw [Real.norm_eq_abs (t ^ j), abs_of_nonneg (pow_nonneg ht0.le _)] at htbound
      rw [(hd t ht0).deriv]
      exact htbound.trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht0.le ht.2 j) hε.le)
    have h := (convex_Icc y x).norm_image_sub_le_of_norm_deriv_le hder hb
      (show y ∈ Icc y x from ⟨le_rfl, hy.2.le⟩)
      (show x ∈ Icc y x from ⟨hy.2.le, le_rfl⟩)
    calc
      ‖f x - f y‖ ≤ (ε * x ^ j) * ‖x - y‖ := h
      _ = (ε * x ^ j) * (x - y) := by
        rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hy.2.le)]
      _ ≤ (ε * x ^ j) * x := mul_le_mul_of_nonneg_left
        (by linarith [hy.1]) (mul_nonneg hε.le (pow_nonneg hx0.le _))
      _ = ε * x ^ (j + 1) := by rw [pow_succ]; ring
  have hc : Tendsto (fun _ : ℝ => f x) (nhdsWithin 0 (Ioi 0)) (nhds (f x)) :=
    tendsto_const_nhds
  have hlim : Tendsto (fun y : ℝ => ‖f x - f y‖)
      (nhdsWithin 0 (Ioi 0)) (nhds ‖f x‖) := by
    simpa only [sub_zero] using (hc.sub hf).norm
  have hle := le_of_tendsto hlim hnorm
  rw [Real.norm_eq_abs (x ^ (j + 1)), abs_of_nonneg (pow_nonneg hx0.le _)]
  exact hle

/-- The zeroth cell moment of `J 1` is the integral of `J 1`, hence a difference of `J 0`. -/
lemma ch07_Jmoment_zero (hk : 1 ≤ k) (h : ℝ) (M : ℕ) :
    h * ch07CellMoment (ch07J k χ 1) 0 h M = ch07J k χ 0 ((M : ℝ) * h) - ch07J k χ 0 0 := by
  induction M with
  | zero => simp [ch07CellMoment]
  | succ M ih =>
    let a := (M : ℝ) * h
    have ha (t : ℝ) : HasDerivAt (fun u : ℝ => a + h * u) h t := by
      simpa only [id_eq, mul_one] using ((hasDerivAt_id t).const_mul h).const_add a
    have hd (t : ℝ) : HasDerivAt (fun u : ℝ => ch07J k χ 0 (a + h * u))
        (ch07J k χ 1 (a + h * t) * h) t := by
      simpa only [Function.comp_def] using
        (ch07J_deriv (k := k) (χ := χ) hk 0 (a + h * t)).comp t (ha t)
    have hc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := (0 : ℝ)) (b := (1 : ℝ)) (fun t _ => hd t)
      (show IntervalIntegrable (fun t : ℝ => ch07J k χ 1 (a + h * t) * h) volume 0 1 from
        (((ch07J_continuous (k := k) (χ := χ) hk 1).comp
            (by fun_prop : Continuous (fun t : ℝ => a + h * t))).mul
          continuous_const).intervalIntegrable _ _)
    rw [intervalIntegral.integral_mul_const, mul_one, mul_zero, add_zero] at hc
    dsimp only [a] at hc
    rw [show (M : ℝ) * h + h = ((M : ℝ) + 1) * h by ring] at hc
    simp only [ch07CellMoment, bernoulliFun_zero, one_mul, Finset.sum_range_succ,
      Nat.cast_succ] at ih ⊢
    linear_combination ih + hc

/-- The remainder term. -/
def ch07Rem (k : ℕ) (χ : ℕ → ℝ) (j : ℕ) (h : ℝ) (M : ℕ) : ℝ :=
  h ^ j / (j.factorial : ℝ) * ch07CellMoment (ch07J k χ (j + 1)) j h M

/-- The boundary term. -/
def ch07Boundary (k : ℕ) (χ : ℕ → ℝ) (n : ℕ) (h : ℝ) (M : ℕ) : ℝ :=
  h ^ (2 * n + 1) / ((2 * n + 2).factorial : ℝ) * bernoulliFun (2 * n + 2) 0 *
    (ch07J k χ (2 * n + 2) ((M : ℝ) * h) - ch07J k χ (2 * n + 2) 0)

/-- The remainder telescopes one step. -/
lemma ch07_rem_step (hk : 1 ≤ k) (j : ℕ) (hj : j ≠ 0) (h : ℝ) (M : ℕ) :
    ch07Rem k χ j h M + ch07Rem k χ (j + 1) h M =
      h ^ j / ((j + 1).factorial : ℝ) * bernoulliFun (j + 1) 0 *
        (ch07J k χ (j + 1) ((M : ℝ) * h) - ch07J k χ (j + 1) 0) := by
  have hc := ch07_moment_parts (ch07J k χ (j + 1)) (ch07J k χ (j + 1 + 1))
    (ch07J_deriv (k := k) (χ := χ) hk (j + 1))
    (ch07J_continuous (k := k) (χ := χ) hk (j + 1 + 1)) j hj h M
  have he : h ^ j / (j.factorial : ℝ) =
      h ^ j / ((j + 1).factorial : ℝ) * ((j + 1 : ℕ) : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]
    field_simp [show ((j + 1 : ℕ) : ℝ) ≠ 0 by positivity,
      show (j.factorial : ℝ) ≠ 0 by positivity] <;> ring
  have he' : h ^ (j + 1) / ((j + 1).factorial : ℝ) =
      h ^ j / ((j + 1).factorial : ℝ) * h := by rw [pow_succ]; ring
  unfold ch07Rem
  rw [he, he']
  linear_combination (h ^ j / ((j + 1).factorial : ℝ)) * hc

/-- The remainder splits into a boundary term and the next remainder. -/
lemma ch07_rem_pair (hk : 1 ≤ k) (n : ℕ) (h : ℝ) (M : ℕ) :
    ch07Rem k χ (2 * n + 1) h M = ch07Boundary k χ n h M + ch07Rem k χ (2 * n + 3) h M := by
  have h1 := ch07_rem_step (k := k) (χ := χ) hk (2 * n + 1) (by omega) h M
  have h2 := ch07_rem_step (k := k) (χ := χ) hk (2 * n + 2) (by omega) h M
  have hz : bernoulliFun (2 * n + 3) 0 = 0 := by
    rw [bernoulliFun_eval_zero, bernoulli_eq_zero_of_odd (show Odd (2 * n + 3) from
      ⟨n + 1, by omega⟩) (by omega)]
    norm_num
  simp only [show 2 * n + 1 + 1 = 2 * n + 2 by omega] at h1
  simp only [show 2 * n + 2 + 1 = 2 * n + 3 by omega, hz, mul_zero, zero_mul] at h2
  unfold ch07Boundary
  linarith only [h1, h2]

/-- The finite Euler–Maclaurin expansion of the right-endpoint sum. -/
lemma ch07_finite_em (hk : 1 ≤ k) (N : ℕ) (h : ℝ) (M : ℕ) :
    (∑ m ∈ Finset.range M, ch07J k χ 1 (((m : ℝ) + 1) * h)) =
      ch07CellMoment (ch07J k χ 1) 0 h M +
      (ch07J k χ 1 ((M : ℝ) * h) - ch07J k χ 1 0) / 2 +
      (∑ n ∈ Finset.range N, ch07Boundary k χ n h M) +
      ch07Rem k χ (2 * N + 1) h M := by
  induction N with
  | zero =>
    have hc := ch07_right_sum (ch07J k χ 1) (ch07J k χ 2)
      (ch07J_deriv (k := k) (χ := χ) hk 1)
      (ch07J_continuous (k := k) (χ := χ) hk 2) h M
    simp only [Nat.mul_zero, zero_add, Finset.sum_range_zero, add_zero, ch07Rem,
      pow_one, Nat.factorial_one, Nat.cast_one, div_one]
    linarith only [hc]
  | succ N ih =>
    rw [Finset.sum_range_succ, show 2 * (N + 1) + 1 = 2 * N + 3 by omega]
    linarith only [ih, ch07_rem_pair (k := k) (χ := χ) hk N h M]

/-- The important uniform estimate: multiplying a cell moment by `h` removes
the apparent `1/h` loss from summing an exponentially decaying majorant. -/
lemma ch07_moment_bound (hk : 1 ≤ k) (j r : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h : ℝ, 0 < h → h ≤ 2 * (1 - Real.exp (-h)) →
      ∀ M : ℕ, h * ‖ch07CellMoment (ch07J k χ j) r h M‖ ≤ C := by
  obtain ⟨A, hA, hAb⟩ := ch07J_bound (k := k) (χ := χ) hk j
  obtain ⟨B, hB⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)).exists_bound_of_continuousOn
    (continuous_bernoulliFun r).continuousOn
  let B' := max B 0
  have hB' : 0 ≤ B' := le_max_right _ _
  refine ⟨2 * (B' * A), by positivity, ?_⟩
  intro h hh hg M
  let q := Real.exp (-h)
  have hq : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hh)
  have hcell (m : ℕ) :
      ‖∫ t : ℝ in (0 : ℝ)..1, bernoulliFun r t * ch07J k χ j ((m : ℝ) * h + h * t)‖ ≤
        B' * A * q ^ m := by
    have hb (t : ℝ) (ht : t ∈ Set.uIoc (0 : ℝ) 1) :
        ‖bernoulliFun r t * ch07J k χ j ((m : ℝ) * h + h * t)‖ ≤ B' * A * q ^ m := by
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
      have ht0 : 0 ≤ t := ht.1.le
      have hb1 : ‖bernoulliFun r t‖ ≤ B' :=
        (hB t ⟨ht0, ht.2⟩).trans (le_max_left _ _)
      have hb2 := hAb ((m : ℝ) * h + h * t) (by positivity)
      have hex : Real.exp (-((m : ℝ) * h + h * t)) ≤ q ^ m := by
        dsimp only [q]
        rw [← ch07_exp_pow]
        apply Real.exp_le_exp.mpr
        nlinarith [mul_nonneg hh.le ht0]
      rw [norm_mul]
      calc
        _ ≤ B' * (A * Real.exp (-((m : ℝ) * h + h * t))) :=
          mul_le_mul hb1 hb2 (norm_nonneg _) hB'
        _ ≤ B' * (A * q ^ m) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hex hA) hB'
        _ = _ := by ring
    have hI := intervalIntegral.norm_integral_le_of_norm_le_const hb
    simpa only [sub_zero, abs_one, mul_one] using hI
  have hM : ‖ch07CellMoment (ch07J k χ j) r h M‖ ≤
      (B' * A) * (∑ m ∈ Finset.range M, q ^ m) := by
    unfold ch07CellMoment
    calc
      _ ≤ ∑ m ∈ Finset.range M,
          ‖∫ t : ℝ in (0 : ℝ)..1, bernoulliFun r t * ch07J k χ j ((m : ℝ) * h + h * t)‖ :=
        norm_sum_le _ _
      _ ≤ ∑ m ∈ Finset.range M, B' * A * q ^ m :=
        Finset.sum_le_sum (fun m _ => hcell m)
      _ = _ := (Finset.mul_sum _ _ _).symm
  have hs := (summable_geometric_of_lt_one hq.le hq1).sum_le_tsum (Finset.range M)
    (fun m _ => pow_nonneg hq.le m)
  rw [tsum_geometric_of_lt_one hq.le hq1] at hs
  have hp : 0 < 1 - q := sub_pos.mpr hq1
  have hhq : h / (1 - q) ≤ 2 := (div_le_iff₀ hp).2 hg
  have hsum : h * (∑ m ∈ Finset.range M, q ^ m) ≤ 2 := by
    calc
      _ ≤ h * ((1 - q)⁻¹) := mul_le_mul_of_nonneg_left hs hh.le
      _ = h / (1 - q) := by ring
      _ ≤ _ := hhq
  calc
    _ ≤ h * ((B' * A) * (∑ m ∈ Finset.range M, q ^ m)) :=
      mul_le_mul_of_nonneg_left hM hh.le
    _ = (B' * A) * (h * (∑ m ∈ Finset.range M, q ^ m)) := by ring
    _ ≤ (B' * A) * 2 := mul_le_mul_of_nonneg_left hsum (mul_nonneg hB' hA)
    _ = _ := by ring

/-- Uniform bound on the remainder. -/
lemma ch07_rem_bound (hk : 1 ≤ k) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h : ℝ, 0 < h → h ≤ 2 * (1 - Real.exp (-h)) →
      ∀ M : ℕ, ‖ch07Rem k χ (2 * N + 1) h M‖ ≤ C * h ^ (2 * N) := by
  obtain ⟨A, hA, hb⟩ := ch07_moment_bound (k := k) (χ := χ) hk (2 * N + 1 + 1) (2 * N + 1)
  let d : ℝ := ((2 * N + 1).factorial : ℝ)
  have hd : 0 < d := by dsimp [d]; positivity
  refine ⟨A / d, div_nonneg hA hd.le, ?_⟩
  intro h hh hg M
  unfold ch07Rem
  change ‖h ^ (2 * N + 1) / d * ch07CellMoment (ch07J k χ (2 * N + 1 + 1)) (2 * N + 1) h M‖ ≤ _
  rw [norm_mul, Real.norm_eq_abs (h ^ (2 * N + 1) / d),
    abs_of_nonneg (by positivity), pow_succ]
  calc
    _ = (h ^ (2 * N) / d) *
          (h * ‖ch07CellMoment (ch07J k χ (2 * N + 1 + 1)) (2 * N + 1) h M‖) := by ring
    _ ≤ (h ^ (2 * N) / d) * A :=
      mul_le_mul_of_nonneg_left (hb h hh hg M) (by positivity)
    _ = _ := by ring

/-- Reindex `range N` shifted by one as `Icc 1 N`. -/
lemma ch07_range_Icc (F : ℕ → ℝ) (N : ℕ) :
    (∑ n ∈ Finset.range N, F (n + 1)) = ∑ n ∈ Finset.Icc 1 N, F n := by
  have he : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
    ext n
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have h := Finset.sum_range_succ' F N
  rw [he, Finset.sum_insert (by simp)] at h
  linarith only [h]

/-- The boundary term has the expected limit. -/
lemma ch07_boundary_end [NeZero k] (hk : 3 ≤ k) (hprim : ch07Primitive k χ)
    (hodd : χ (k - 1) = -1) (n : ℕ) (h : ℝ) (hh : 0 < h) :
    Tendsto (ch07Boundary k χ n h) atTop
      (nhds (ch07Coefficient k χ (2 * (n + 1)) *
        ((2 * (n + 1) : ℕ) : ℝ) * h ^ (2 * (n + 1) - 1))) := by
  have ht := ((ch07J_end (k := k) (χ := χ) (by omega : 1 ≤ k) (2 * n + 2) h hh).sub_const
    (ch07J k χ (2 * n + 2) 0)).const_mul
    (h ^ (2 * n + 1) / ((2 * n + 2).factorial : ℝ) * bernoulliFun (2 * n + 2) 0)
  have he := ch07Jcoefficient (k := k) (χ := χ) hk hprim hodd (n + 1) (by omega)
  rw [show 2 * (n + 1) = 2 * n + 2 by omega] at he ⊢
  rw [show 2 * n + 2 - 1 = 2 * n + 1 by omega]
  have hv :
      (h ^ (2 * n + 1) / ((2 * n + 2).factorial : ℝ) * bernoulliFun (2 * n + 2) 0) *
        (0 - ch07J k χ (2 * n + 2) 0) =
      ch07Coefficient k χ (2 * n + 2) * ((2 * n + 2 : ℕ) : ℝ) *
        h ^ (2 * n + 1) := by
    linear_combination h ^ (2 * n + 1) * he
  rw [hv] at ht
  exact ht

/-- The first derivative of the kernel at zero vanishes (the kernel is even). -/
lemma ch07Kernel_deriv_zero [NeZero k] (hk : 3 ≤ k) (hprim : ch07Primitive k χ)
    (hodd : χ (k - 1) = -1) :
    iteratedDeriv 1 (ch07Kernel k χ) 0 = 0 := by
  rw [iteratedDeriv_one]
  have heq : (fun t : ℝ => ch07Kernel k χ (-t)) = ch07Kernel k χ := by
    funext t
    by_cases ht : t = 0
    · subst ht; simp
    · exact ch07Kernel_even (k := k) (χ := χ) hk hprim hodd t ht
  have h := deriv_comp_neg (f := ch07Kernel k χ) (x := 0)
  rw [heq, neg_zero] at h
  linarith

/-- The derivative of the normalized logarithm has a polynomial expansion with
no constant term. -/
lemma ch07_derivative_bound [NeZero k] (hk : 3 ≤ k) (hprim : ch07Primitive k χ)
    (hodd : χ (k - 1) = -1) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h : ℝ, 0 < h → h ≤ 2 * (1 - Real.exp (-h)) →
      ‖((∑' m : ℕ, iteratedDeriv 1 (ch07Kernel k χ) (((m : ℝ) + 1) * h)) -
        ch07Moment k χ 1 / ((k : ℝ) * h)) -
        ∑ n ∈ Finset.Icc 1 N, ch07Coefficient k χ (2 * n) *
          ((2 * n : ℕ) : ℝ) * h ^ (2 * n - 1)‖ ≤ C * h ^ (2 * N) := by
  obtain ⟨C, hC, hb⟩ := ch07_rem_bound (k := k) (χ := χ) (by omega : 1 ≤ k) N
  refine ⟨C, hC, ?_⟩
  intro h hh hg
  let D : ℕ → ℝ := fun n => ch07Coefficient k χ (2 * n) *
    ((2 * n : ℕ) : ℝ) * h ^ (2 * n - 1)
  have hs : Summable (fun m : ℕ => ch07J k χ 1 (((m : ℝ) + 1) * h)) := by
    obtain ⟨A, hA, hAb⟩ := ch07J_bound (k := k) (χ := χ) (by omega : 1 ≤ k) 1
    have hq : 0 < Real.exp (-h) := Real.exp_pos _
    have hq1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hh)
    have hgeom : Summable (fun m : ℕ => A * Real.exp (-h) ^ (m + 1)) :=
      ((summable_nat_add_iff 1).2 (summable_geometric_of_lt_one hq.le hq1)).mul_left A
    apply hgeom.of_norm_bounded
    intro m
    calc
      ‖ch07J k χ 1 (((m : ℝ) + 1) * h)‖ ≤ A * Real.exp (-(((m : ℝ) + 1) * h)) :=
        hAb _ (by positivity)
      _ = A * Real.exp (-h) ^ (m + 1) := by
        rw [ch07_exp_index h m]
  have hS := hs.hasSum.tendsto_sum_nat
  have h0 := ((ch07J_end (k := k) (χ := χ) (by omega : 1 ≤ k) 0 h hh).sub_const
    (ch07J k χ 0 0)).div_const h
  have hM0 : Tendsto (fun M : ℕ => ch07CellMoment (ch07J k χ 1) 0 h M) atTop
      (nhds ((0 - ch07J k χ 0 0) / h)) := by
    apply h0.congr
    intro M
    change (ch07J k χ 0 ((M : ℝ) * h) - ch07J k χ 0 0) / h = _
    apply (div_eq_iff hh.ne').2
    calc
      _ = h * ch07CellMoment (ch07J k χ 1) 0 h M :=
        (ch07_Jmoment_zero (k := k) (χ := χ) (by omega : 1 ≤ k) h M).symm
      _ = _ := by ring
  have hhalf := ((ch07J_end (k := k) (χ := χ) (by omega : 1 ≤ k) 1 h hh).sub_const
    (ch07J k χ 1 0)).div_const 2
  have hsum : Tendsto (fun M : ℕ => ∑ n ∈ Finset.range N, ch07Boundary k χ n h M) atTop
      (nhds (∑ n ∈ Finset.range N, D (n + 1))) := by
    apply tendsto_finsetSum
    intro n hn
    exact ch07_boundary_end (k := k) (χ := χ) hk hprim hodd n h hh
  have ht := (((hS.sub hM0).sub hhalf).sub hsum).norm
  have hnorm (M : ℕ) :
      ‖(∑ m ∈ Finset.range M, ch07J k χ 1 (((m : ℝ) + 1) * h)) -
        ch07CellMoment (ch07J k χ 1) 0 h M -
        (ch07J k χ 1 ((M : ℝ) * h) - ch07J k χ 1 0) / 2 -
        (∑ n ∈ Finset.range N, ch07Boundary k χ n h M)‖ ≤ C * h ^ (2 * N) := by
    have he :
        (∑ m ∈ Finset.range M, ch07J k χ 1 (((m : ℝ) + 1) * h)) -
        ch07CellMoment (ch07J k χ 1) 0 h M -
        (ch07J k χ 1 ((M : ℝ) * h) - ch07J k χ 1 0) / 2 -
        (∑ n ∈ Finset.range N, ch07Boundary k χ n h M) =
        ch07Rem k χ (2 * N + 1) h M := by
      linear_combination ch07_finite_em (k := k) (χ := χ) (by omega : 1 ≤ k) N h M
    rw [he]
    exact hb h hh hg M
  have hle := le_of_tendsto' ht hnorm
  change ‖(∑' m : ℕ, ch07J k χ 1 (((m : ℝ) + 1) * h)) -
    (0 - ch07J k χ 0 0) / h - (0 - ch07J k χ 1 0) / 2 -
      (∑ n ∈ Finset.range N, D (n + 1))‖ ≤ C * h ^ (2 * N) at hle
  rw [ch07J_zero, ch07J_one, ch07Kernel_zero (k := k) (χ := χ) hk hprim,
    ch07Kernel_deriv_zero (k := k) (χ := χ) hk hprim hodd,
    ch07_range_Icc D N] at hle
  simp only [sub_zero, zero_div, sub_zero] at hle
  have he : (0 - -ch07Moment k χ 1 / (k : ℝ)) / h =
      ch07Moment k χ 1 / ((k : ℝ) * h) := by
    field_simp [hh.ne', Nat.cast_ne_zero.mpr (NeZero.ne k)]
    ring
  rw [he] at hle
  exact hle

/-- The derivative expansion as a little-`o` statement. -/
lemma ch07_derivative_expansion [NeZero k] (hk : 3 ≤ k) (hprim : ch07Primitive k χ)
    (hodd : χ (k - 1) = -1) (N : ℕ) (hN : 1 ≤ N) :
    (fun x : ℝ =>
        ((∑' m : ℕ, iteratedDeriv 1 (ch07Kernel k χ) (((m : ℝ) + 1) * x)) -
          ch07Moment k χ 1 / ((k : ℝ) * x)) -
          ∑ n ∈ Finset.Icc 1 N,
            ch07Coefficient k χ (2 * n) * ((2 * n : ℕ) : ℝ) * x ^ (2 * n - 1))
        =o[nhdsWithin 0 (Ioi 0)] (fun x : ℝ => x ^ (2 * N - 1)) := by
  obtain ⟨C, hC, hb⟩ := ch07_derivative_bound (k := k) (χ := χ) hk hprim hodd N
  have hO : (fun x : ℝ =>
        ((∑' m : ℕ, iteratedDeriv 1 (ch07Kernel k χ) (((m : ℝ) + 1) * x)) -
          ch07Moment k χ 1 / ((k : ℝ) * x)) -
          ∑ n ∈ Finset.Icc 1 N,
            ch07Coefficient k χ (2 * n) * ((2 * n : ℕ) : ℝ) * x ^ (2 * n - 1))
      =O[nhdsWithin 0 (Ioi 0)] (fun x : ℝ => x ^ (2 * N)) := by
    apply IsBigO.of_bound C
    have he := (ch07_gap_limit 1 (by norm_num)).eventually
      (eventually_gt_nhds (show (1 / 2 : ℝ) < 1 by norm_num))
    filter_upwards [he, self_mem_nhdsWithin] with x hx hxpos
    have hx' : 0 < x := hxpos
    change (1 / 2 : ℝ) < (1 - Real.exp (-(1 : ℝ) * x)) / x at hx
    rw [neg_one_mul] at hx
    have hgap : x ≤ 2 * (1 - Real.exp (-x)) := by
      have hh := (lt_div_iff₀ hx').1 hx
      linarith
    rw [Real.norm_eq_abs (x ^ (2 * N)), abs_of_nonneg (pow_nonneg hx'.le _)]
    exact hb x hx' hgap
  exact hO.trans_isLittleO ((isLittleO_pow_pow (show 2 * N - 1 < 2 * N by omega)).mono
    (show nhdsWithin (0 : ℝ) (Ioi 0) ≤ nhds 0 from nhdsWithin_le_nhds))

/-- The normalized logarithm has a polynomial expansion with no constant term. -/
lemma ch07_expansion_of_derivative [NeZero k] (hk : 3 ≤ k) (hprim : ch07Primitive k χ)
    (N : ℕ) (hN : 1 ≤ N)
    (hD : (fun x : ℝ =>
        ((∑' m : ℕ, iteratedDeriv 1 (ch07Kernel k χ) (((m : ℝ) + 1) * x)) -
          ch07Moment k χ 1 / ((k : ℝ) * x)) -
          ∑ n ∈ Finset.Icc 1 N,
            ch07Coefficient k χ (2 * n) * ((2 * n : ℕ) : ℝ) * x ^ (2 * n - 1))
        =o[nhdsWithin 0 (Ioi 0)] (fun x : ℝ => x ^ (2 * N - 1))) :
    (fun x : ℝ => ch07OddG k χ x -
      ∑ n ∈ Finset.Icc 1 N, ch07Coefficient k χ (2 * n) * x ^ (2 * n))
      =o[nhdsWithin 0 (Ioi 0)] (fun x : ℝ => x ^ (2 * N)) := by
  let P : ℝ → ℝ := fun x =>
    ∑ n ∈ Finset.Icc 1 N, ch07Coefficient k χ (2 * n) * x ^ (2 * n)
  let D : ℝ → ℝ := fun x =>
    ∑ n ∈ Finset.Icc 1 N,
      ch07Coefficient k χ (2 * n) * ((2 * n : ℕ) : ℝ) * x ^ (2 * n - 1)
  have hP0 : P 0 = 0 := by
    unfold P
    apply Finset.sum_eq_zero
    intro n hn
    have hn' : 2 * n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
    rw [zero_pow hn', mul_zero]
  have hPc : Continuous P := by dsimp only [P]; fun_prop
  have hPt : Tendsto P (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    have ht : Tendsto P (nhds (0 : ℝ)) (nhds (P 0)) :=
      hPc.continuousAt.tendsto
    simpa only [hP0] using ht.mono_left
      (show nhdsWithin (0 : ℝ) (Ioi 0) ≤ nhds 0 from nhdsWithin_le_nhds)
  have hPd (x : ℝ) : HasDerivAt P (D x) x := by
    unfold P D
    apply HasDerivAt.fun_sum
    intro n hn
    simpa only [mul_assoc] using
      (hasDerivAt_pow (2 * n) x).const_mul (ch07Coefficient k χ (2 * n))
  have h0 : Tendsto (fun x => ch07OddG k χ x - P x)
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    simpa only [sub_zero] using ch07_oddG_tendsto_zero (k := k) (χ := χ) hk hprim |>.sub hPt
  have h := ch07_integrate_littleO _ _ (2 * N - 1) h0
    (fun x hx => (ch07_oddG_hasDerivAt (k := k) (χ := χ) hk hprim x hx).sub (hPd x)) hD
  simpa only [P, show 2 * N - 1 + 1 = 2 * N by omega] using h

end Ch721EM
end RamanujanLostNotebook.PartI
end


