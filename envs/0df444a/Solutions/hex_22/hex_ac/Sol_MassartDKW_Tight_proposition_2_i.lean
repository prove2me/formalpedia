-- Prove2me | solution 1 for MassartDKW.Tight.proposition_2_i
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-13T19:26:58.022842+00:00
-- url     : https://prove2.me/submissions/a2fd2fd2-8c2e-46f5-b3a1-dec0e8d7327c

import Mathlib
import Definitions.hex_78.hex_ee.Def_MassartDKW_Tight_Analytic
set_option autoImplicit false
namespace MassartDKW.Tight.M2I

lemma key_ineq (n x j : ℝ) (hx : n / 2 ≤ x) (hb : 0 < n - j - x) (hj : j = 0 ∨ 1 ≤ j) (hx0 : 0 < x)
    (hj0 : 0 ≤ j) :
    4 * x / n + 1 / x + (j - 1) / (x + j) - (n - j) / (n - j - x) ≤ 0 := by
  have hs : 0 < n - x := by linarith
  have hn : 0 < n := by linarith
  have hxj : 0 < x + j := by linarith
  set b := n - j - x with hbdef
  have hnb : n - j = b + x := by rw [hbdef]; ring
  have hF : 4 * x / n + 1 / x + (j - 1) / (x + j) - (n - j) / b
      = ( -(2*x-n)^2 * x * (x+j) * b + j * n * ((1+x) * (n-x) * b - x^2 * (x+j)) )
        / (n * (n - x) * x * (x+j) * b) := by
    rw [hnb]
    have : b = n - j - x := hbdef
    field_simp
    rw [this]
    ring
  rw [hF]
  apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
  rcases hj with h0 | h1
  · subst h0
    nlinarith [sq_nonneg (2*x-n), mul_pos hx0 hx0, mul_pos (mul_pos hx0 hx0) hb]
  · have h1 : -(2*x-n)^2 * x * (x+j) * b ≤ 0 := by
      have : 0 ≤ (2*x-n)^2 * x * (x+j) * b := by positivity
      linarith
    have h2 : (1+x) * (n-x) * b - x^2 * (x+j) ≤ 0 := by
      have hsx : n - x ≤ x := by linarith
      have hbx : b ≤ x - j := by rw [hbdef]; linarith
      have e1 : (n-x) * b ≤ x * (x - j) := by
        have := mul_le_mul hsx hbx hb.le hx0.le
        exact this
      have e2 : (1+x) * ((n-x) * b) ≤ (1+x) * (x * (x - j)) :=
        mul_le_mul_of_nonneg_left e1 (by linarith)
      nlinarith [mul_nonneg hx0.le (sub_nonneg.2 h1), mul_pos hx0 hx0]
    have h3 : j * n * ((1+x) * (n-x) * b - x^2 * (x+j)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) h2
    linarith

noncomputable def h (n j : ℕ) (l : ℝ) : ℝ :=
  2 * l ^ 2 + Real.log (l * Real.sqrt n) + Real.log (l * Real.sqrt n + j) * ((j : ℝ) - 1)
    + Real.log ((n : ℝ) - j - l * Real.sqrt n) * ((n : ℝ) - j)

lemma hasDeriv_h (n j : ℕ) (l : ℝ) (hl : 0 < l) (hr : 0 < Real.sqrt n)
    (ha : 0 < l * Real.sqrt n + j) (hb : 0 < (n : ℝ) - j - l * Real.sqrt n) :
    HasDerivAt (h n j)
      (4 * l + Real.sqrt n / (l * Real.sqrt n)
        + Real.sqrt n / (l * Real.sqrt n + j) * ((j : ℝ) - 1)
        + (-Real.sqrt n) / ((n : ℝ) - j - l * Real.sqrt n) * ((n : ℝ) - j)) l := by
  have hlr : l * Real.sqrt n ≠ 0 := by positivity
  have d0 : HasDerivAt (fun y : ℝ => y * Real.sqrt n) (Real.sqrt n) l := by
    simpa using (hasDerivAt_id l).mul_const (Real.sqrt n)
  have d1 := (d0.log hlr)
  have d2 := ((d0.add_const (j : ℝ)).log ha.ne').mul_const ((j : ℝ) - 1)
  have d3 : HasDerivAt (fun y : ℝ => (n : ℝ) - j - y * Real.sqrt n) (-Real.sqrt n) l := by
    simpa using (d0.const_sub ((n : ℝ) - j))
  have d4 := (d3.log hb.ne').mul_const ((n : ℝ) - j)
  have d5 : HasDerivAt (fun y : ℝ => 2 * y ^ 2) (4 * l) l := by
    have := (hasDerivAt_pow 2 l).const_mul 2
    exact this.congr_deriv (by first | (norm_num; done) | (norm_num; ring) | ring)
  have := ((d5.add d1).add d2).add d4
  exact this

lemma deriv_nonpos (n j : ℕ) (l : ℝ) (hl : 0 < l) (hr : 0 < Real.sqrt n) (hn : (n : ℝ) = Real.sqrt n ^ 2)
    (hx : (n : ℝ) / 2 ≤ l * Real.sqrt n)
    (ha : 0 < l * Real.sqrt n + j) (hb : 0 < (n : ℝ) - j - l * Real.sqrt n) :
    4 * l + Real.sqrt n / (l * Real.sqrt n)
        + Real.sqrt n / (l * Real.sqrt n + j) * ((j : ℝ) - 1)
        + (-Real.sqrt n) / ((n : ℝ) - j - l * Real.sqrt n) * ((n : ℝ) - j) ≤ 0 := by
  have hj : (j : ℝ) = 0 ∨ 1 ≤ (j : ℝ) := by
    rcases Nat.eq_zero_or_pos j with h0 | h0
    · left; simp [h0]
    · right; exact_mod_cast h0
  have hx0 : 0 < l * Real.sqrt n := by positivity
  have key := key_ineq (n : ℝ) (l * Real.sqrt n) (j : ℝ) hx hb hj hx0 (by positivity)
  have hn0 : (0 : ℝ) < n := by rw [hn]; positivity
  have : 4 * l + Real.sqrt n / (l * Real.sqrt n)
        + Real.sqrt n / (l * Real.sqrt n + j) * ((j : ℝ) - 1)
        + (-Real.sqrt n) / ((n : ℝ) - j - l * Real.sqrt n) * ((n : ℝ) - j)
      = Real.sqrt n * (4 * (l * Real.sqrt n) / n + 1 / (l * Real.sqrt n)
          + ((j : ℝ) - 1) / (l * Real.sqrt n + j)
          - ((n : ℝ) - j) / ((n : ℝ) - j - l * Real.sqrt n)) := by
    have hb' := hb.ne'
    have ha' := ha.ne'
    have hl' := hl.ne'
    have hr' := hr.ne'
    have hn' := hn0.ne'
    generalize Real.sqrt (n : ℝ) = r at *
    field_simp
    rw [hn]
    ring
  rw [this]
  exact mul_nonpos_of_nonneg_of_nonpos hr.le key

lemma term_eq (n j : ℕ) (hj : j ≤ n) (l : ℝ) (hl : 0 < l) (hr : 0 < Real.sqrt n)
    (ha : 0 < l * Real.sqrt n + j) (hb : 0 < (n : ℝ) - j - l * Real.sqrt n) :
    Real.exp (2 * l ^ 2) * smirnovP l n j
      = (((n : ℝ) ^ n)⁻¹ * (n.choose j)) * Real.exp (h n j l) := by
  have hx : 0 < l * Real.sqrt n := by positivity
  unfold h smirnovP
  rw [Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_log hx, ← Real.rpow_def_of_pos ha,
    ← Real.rpow_def_of_pos hb]
  have e1 : (l * Real.sqrt n + j) ^ ((j : ℝ) - 1) = (l * Real.sqrt n + j) ^ ((j : ℤ) - 1) := by
    rw [← Real.rpow_intCast]; push_cast; rfl
  have e2 : ((n : ℝ) - j - l * Real.sqrt n) ^ ((n : ℝ) - j) = ((n : ℝ) - j - l * Real.sqrt n) ^ (n - j) := by
    rw [← Real.rpow_natCast]; rw [Nat.cast_sub hj]
  rw [e1, e2]
  ring

lemma term_nonneg (n j : ℕ) (l : ℝ) (hl : 0 < l) (hr : 0 < Real.sqrt n)
    (ha : 0 < l * Real.sqrt n + j) (hb : 0 < (n : ℝ) - j - l * Real.sqrt n) (hn : 0 < (n : ℝ)) :
    0 ≤ smirnovP l n j := by
  unfold smirnovP
  have := hl
  positivity

lemma term_anti (n j : ℕ) (hjn : j ≤ n) (hn : (n : ℝ) = Real.sqrt n ^ 2) (hr : 0 < Real.sqrt n)
    (l1 l2 : ℝ) (h1 : Real.sqrt n / 2 ≤ l1) (h12 : l1 ≤ l2)
    (hb2 : 0 < (n : ℝ) - j - l2 * Real.sqrt n) :
    Real.exp (2 * l2 ^ 2) * smirnovP l2 n j ≤ Real.exp (2 * l1 ^ 2) * smirnovP l1 n j := by
  have hl1 : 0 < l1 := by linarith
  have hl2 : 0 < l2 := by linarith
  have hbl : ∀ l ∈ Set.Icc l1 l2, 0 < (n : ℝ) - j - l * Real.sqrt n := by
    intro l hl
    have : l * Real.sqrt n ≤ l2 * Real.sqrt n := mul_le_mul_of_nonneg_right hl.2 hr.le
    linarith
  have hal : ∀ l ∈ Set.Icc l1 l2, 0 < l * Real.sqrt n + j := by
    intro l hl
    have : 0 < l := by linarith [hl.1]
    positivity
  have hanti : AntitoneOn (h n j) (Set.Icc l1 l2) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc l1 l2)
    · intro l hl
      have : 0 < l := by linarith [hl.1]
      exact (hasDeriv_h n j l this hr (hal l hl) (hbl l hl)).continuousAt.continuousWithinAt
    · intro l hl
      rw [interior_Icc] at hl
      have hl' : l ∈ Set.Icc l1 l2 := ⟨hl.1.le, hl.2.le⟩
      have : 0 < l := by linarith [hl.1]
      exact (hasDeriv_h n j l this hr (hal l hl') (hbl l hl')).differentiableAt.differentiableWithinAt
    · intro l hl
      rw [interior_Icc] at hl
      have hl' : l ∈ Set.Icc l1 l2 := ⟨hl.1.le, hl.2.le⟩
      have hl0 : 0 < l := by linarith [hl.1]
      rw [(hasDeriv_h n j l hl0 hr (hal l hl') (hbl l hl')).deriv]
      have hx : (n : ℝ) / 2 ≤ l * Real.sqrt n := by
        have : Real.sqrt n / 2 * Real.sqrt n ≤ l * Real.sqrt n :=
          mul_le_mul_of_nonneg_right (by linarith [hl.1]) hr.le
        nlinarith
      exact deriv_nonpos n j l hl0 hr hn hx (hal l hl') (hbl l hl')
  have hle := hanti ⟨le_refl _, h12⟩ ⟨h12, le_refl _⟩ h12
  have hn0 : (0 : ℝ) < n := by rw [hn]; positivity
  rw [term_eq n j hjn l1 hl1 hr (hal l1 ⟨le_refl _, h12⟩) (hbl l1 ⟨le_refl _, h12⟩),
    term_eq n j hjn l2 hl2 hr (hal l2 ⟨h12, le_refl _⟩) hb2]
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hle)
  positivity

lemma main (n : ℕ) (hn2 : 2 ≤ n) :
    AntitoneOn (C n) (Set.Ico (Real.sqrt n / 2) (Real.sqrt n)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hr : 0 < Real.sqrt n := Real.sqrt_pos.2 hn0
  have hn : (n : ℝ) = Real.sqrt n ^ 2 := (Real.sq_sqrt hn0.le).symm
  intro l1 hl1 l2 hl2 h12
  unfold C smirnovTail
  rw [Finset.mul_sum, Finset.mul_sum]
  have hl1p : 0 < l1 := by linarith [hl1.1]
  calc ∑ j ∈ (Finset.range n).filter (fun j : ℕ => (j : ℝ) < n - l2 * Real.sqrt n),
          Real.exp (2 * l2 ^ 2) * smirnovP l2 n j
      ≤ ∑ j ∈ (Finset.range n).filter (fun j : ℕ => (j : ℝ) < n - l2 * Real.sqrt n),
          Real.exp (2 * l1 ^ 2) * smirnovP l1 n j := by
        apply Finset.sum_le_sum
        intro j hj
        rw [Finset.mem_filter, Finset.mem_range] at hj
        exact term_anti n j hj.1.le hn hr l1 l2 hl1.1 h12 (by linarith [hj.2])
    _ ≤ ∑ j ∈ (Finset.range n).filter (fun j : ℕ => (j : ℝ) < n - l1 * Real.sqrt n),
          Real.exp (2 * l1 ^ 2) * smirnovP l1 n j := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro j hj
          rw [Finset.mem_filter] at hj ⊢
          refine ⟨hj.1, ?_⟩
          have : l1 * Real.sqrt n ≤ l2 * Real.sqrt n := mul_le_mul_of_nonneg_right h12 hr.le
          linarith [hj.2]
        · intro j hj _
          rw [Finset.mem_filter] at hj
          have hb : 0 < (n : ℝ) - j - l1 * Real.sqrt n := by linarith [hj.2]
          have ha : 0 < l1 * Real.sqrt n + j := by positivity
          exact mul_nonneg (Real.exp_pos _).le (term_nonneg n j l1 hl1p hr ha hb hn0)

end MassartDKW.Tight.M2I

theorem solution (n : ℕ) (hn : 2 ≤ n) :
    AntitoneOn (MassartDKW.Tight.C n) (Set.Ico (Real.sqrt n / 2) (Real.sqrt n)) :=
  MassartDKW.Tight.M2I.main n hn
