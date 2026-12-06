-- Prove2me | Definitions.hex_22.hex_c7.Def_RNotes_PartI_Chapter07_Entry_7_4_1_Components
-- name    : RNotes_PartI_Chapter07_Entry_7_4_1_Components
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T08:19:02.668013+00:00
-- url     : https://prove2.me/theorems/22c79d98-a9c0-5aa9-aac6-84011f906570
-- title:
--   Lost Notebook formalization support module PartI.Chapter07.Entry_7_4_1_Components
-- statement:
--   Support module `RNotes.PartI.Chapter07.Entry_7_4_1_Components` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 206 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter07.Entry_7_4_1_Components of the rnote repository at 70aab5fc.

import Definitions.hex_ae.hex_f6.Def_RNotes_PartI_Chapter07_Entry_7_4_1
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Entry 7.4.1: Component lemmas

This file contains the component lemmas needed to prove Entry 7.4.1.

The main theorem `entry_7_4_1_cubic` states that
  R(a, x) - cubicApprox(a, x) = o(x^3) as x → 0+

This requires five components:
1. Convergence of the continued fraction
2. Functional equation for R(a, x)
3. Cubic defect bound O(x^4)
4. Stability/contraction argument
5. Asymptotic lemma: O(x^4) implies o(x^3)
-/

namespace RNotes.PartI.Chapter07.Entry_7_4_1_Components

open Filter Topology Asymptotics
open Entry_7_4_1

/-! ## Component 5: Asymptotic lemma (simplest)

If f(x) = O(x^4) as x → 0+, then f(x) = o(x^3) as x → 0+.
-/

/-- x^4 = o(x^3) as x → 0+ from the right. -/
lemma x4_is_o_x3_atZeroPos :
    (fun x : ℝ => x ^ 4) =o[atZeroPos] (fun x : ℝ => x ^ 3) := by
  -- Use isLittleO_pow_pow: x^n = o(x^m) at nhds 0 when m < n
  -- Then restrict to atZeroPos using IsLittleO.mono
  have h : (fun x : ℝ => x ^ 4) =o[nhds (0 : ℝ)] fun x => x ^ 3 :=
    isLittleO_pow_pow (by decide : 3 < 4)
  -- Restrict from nhds 0 to nhdsWithin 0 (Set.Ioi 0) = atZeroPos
  -- Use the fact that atZeroPos ≤ nhds 0
  have : atZeroPos ≤ nhds (0 : ℝ) := by
    simp [atZeroPos, nhdsWithin]
  -- Use IsLittleO.mono to restrict the filter
  exact h.mono this

/-- Component 5: O(x^4) implies o(x^3) at zero from the right. -/
theorem cubic_of_quartic_remainder {f : ℝ → ℝ}
    (hf : f =O[atZeroPos] (fun x : ℝ => x ^ 4)) :
    f =o[atZeroPos] (fun x : ℝ => x ^ 3) := by
  -- If f = O(g) and g = o(h), then f = o(h)
  exact hf.trans_isLittleO x4_is_o_x3_atZeroPos

/-! ## Component 2: Functional equation

R(a, x) = 1 / (1 + a * exp(-x) * R(a * exp(-x), x))

This holds when both sides are well-defined (continued fractions converge).
-/

/-- The tail satisfies a simple recurrence relation. -/
theorem tail_recurrence (a x : ℝ) (n k : ℕ) :
    tail a x (n + 1) k = 1 + a * Real.exp (-(k + 1 : ℕ) * x) / tail a x n (k + 1) := by
  rfl

/-- Key identity: tail(a, x, n, k+1) = tail(a*exp(-x), x, n, k).

This relates the tail at shifted index to the tail with scaled parameter.
-/
theorem tail_shift_param (a x : ℝ) (n : ℕ) (k : ℕ) :
    tail a x n (k + 1) = tail (a * Real.exp (-x)) x n k := by
  -- Induction on n, generalizing k
  have h_main : ∀ (n : ℕ) (k : ℕ), tail a x n (k + 1) = tail (a * Real.exp (-x)) x n k := by
    intro n
    induction n with
    | zero =>
      -- Base case: tail a x 0 (k+1) = 1 = tail (a*exp(-x)) x 0 k
      intro k
      simp [tail]
    | succ n ih =>
      -- Inductive step: use tail_recurrence
      intro k
      -- Key identity: a*exp(-(k+2)*x) = (a*exp(-x))*exp(-(k+1)*x)
      have h_exp : a * Real.exp (-(k + 2 : ℕ) * x) = (a * Real.exp (-x)) * Real.exp (-(k + 1 : ℕ) * x) := by
        -- Use exp(-(k+2)*x) = exp(-x - (k+1)*x) = exp(-x) * exp(-(k+1)*x)
        have : (-(k + 2 : ℕ) * x : ℝ) = (-x : ℝ) + (-(k + 1 : ℕ) * x : ℝ) := by
          simp [Nat.cast_add, Nat.cast_one]
          ring_nf
        rw [this]
        rw [Real.exp_add]
        ring_nf
      simp only [tail]
      -- Use the inductive hypothesis with k+1
      have ih' := ih (k + 1)
      rw [ih']
      rw [h_exp]
  -- Apply the general statement
  exact h_main n k

/-- For a > 0, the tail is always at least 1. -/
theorem tail_ge_one (a x : ℝ) (ha : 0 < a) (n k : ℕ) :
    1 ≤ tail a x n k := by
  -- Induction on n, generalizing k
  have h_main : ∀ (n : ℕ) (k : ℕ), 1 ≤ tail a x n k := by
    intro n
    induction n with
    | zero =>
      -- Base case: tail a x 0 k = 1, so 1 ≤ 1
      intro k
      simp [tail]
    | succ n ih =>
      -- Inductive step: tail a x (n+1) k = 1 + a * exp(-(k+1)*x) / tail a x n (k+1)
      intro k
      simp only [tail]
      -- We need to show 1 + a * exp(-(k+1)*x) / tail a x n (k+1) ≥ 1
      -- This follows from a > 0, exp > 0, and tail ≥ 1 by IH
      have h_tail : 0 < tail a x n (k + 1) := by
        linarith [ih (k + 1)]
      have h_pos : 0 ≤ a * Real.exp (-(k + 1 : ℕ) * x) := by
        apply mul_nonneg
        · exact ha.le
        · exact Real.exp_nonneg _
      have : 0 ≤ a * Real.exp (-(k + 1 : ℕ) * x) / tail a x n (k + 1) := by
        exact div_nonneg h_pos h_tail.le
      linarith
  -- Apply the general statement
  exact h_main n k

/-- Component 2: Functional equation for R(a, x).

If the continued fractions converge, then
  R(a, x) = 1 / (1 + a * exp(-x) * R(a * exp(-x), x))
-/
theorem R_functional_equation
    (a x : ℝ)
    (ha : 0 < a)
    (hx : 0 < x)
    (h_conv1 : ∃ L1 : ℝ, Tendsto (fun n => 1 / tail a x n 0) atTop (nhds L1))
    (h_conv2 : ∃ L2 : ℝ, Tendsto (fun n => 1 / tail (a * Real.exp (-x)) x n 0) atTop (nhds L2)) :
    R a x = 1 / (1 + a * Real.exp (-x) * R (a * Real.exp (-x)) x) := by
  -- Extract the limits
  obtain ⟨L1, hL1⟩ := h_conv1
  obtain ⟨L2, hL2⟩ := h_conv2
  -- R a x = L1 by definition of limUnder
  have hR1 : R a x = L1 := by
    rw [R]
    exact Tendsto.limUnder_eq hL1
  -- R (a*exp(-x)) x = L2 by definition of limUnder
  have hR2 : R (a * Real.exp (-x)) x = L2 := by
    rw [R]
    exact Tendsto.limUnder_eq hL2
  -- Show that 1/tail a x (n+1) 0 = 1/(1 + a*exp(-x) * (1/tail (a*exp(-x)) x n 0))
  have h_rec : ∀ n : ℕ, 1 / tail a x (n + 1) 0 = 1 / (1 + a * Real.exp (-x) * (1 / tail (a * Real.exp (-x)) x n 0)) := by
    intro n
    simp only [tail]
    -- tail a x (n+1) 0 = 1 + a * exp(-x) / tail a x n 1
    -- By tail_shift_param: tail a x n 1 = tail (a*exp(-x)) x n 0
    have h_shift := tail_shift_param a x n 0
    rw [h_shift]
    -- Simplify: 1 / (1 + a * exp(-x) / tail (a*exp(-x)) x n 0)
    --         = 1 / (1 + a * exp(-x) * (1 / tail (a*exp(-x)) x n 0))
    have h_tail_pos : 0 < tail (a * Real.exp (-x)) x n 0 := by
      have h_ge : 1 ≤ tail (a * Real.exp (-x)) x n 0 :=
        tail_ge_one (a * Real.exp (-x)) x (by positivity) n 0
      linarith
    field_simp [h_tail_pos.ne']
    <;> ring_nf
  -- Show the two functions are eventually equal
  have h_eq : (fun n => 1 / tail a x (n + 1) 0) =ᶠ[atTop] (fun n => 1 / (1 + a * Real.exp (-x) * (1 / tail (a * Real.exp (-x)) x n 0))) := by
    -- Since h_rec proves equality for all n, the functions are eventually equal
    -- Use the definition of =ᶠ which is ∀ᶠ x in l, f x = g x
    -- For atTop, we can use the fact that if two functions are equal everywhere, they are eventually equal
    simp only [Filter.EventuallyEq, eventually_atTop]
    use 0
    intro n hn
    exact h_rec n
  -- Take the limit as n → ∞
  -- LHS: 1/tail a x (n+1) 0 → L1 (since n+1 → ∞)
  have hL1' : Tendsto (fun n => 1 / tail a x (n + 1) 0) atTop (nhds L1) := by
    -- Use tendsto_add_atTop_iff_nat to shift the index
    have : Tendsto (fun n => 1 / tail a x (n + 1) 0) atTop (nhds L1) :=
      (tendsto_add_atTop_iff_nat 1).2 hL1
    exact this
  -- RHS: 1/(1 + a*exp(-x) * (1/tail (a*exp(-x)) x n 0))
  -- The inner part 1/tail (a*exp(-x)) x n 0 → L2
  -- By continuity, the whole RHS → 1/(1 + a*exp(-x) * L2)
  have h_rhs_tendsto : Tendsto (fun n => 1 / (1 + a * Real.exp (-x) * (1 / tail (a * Real.exp (-x)) x n 0))) atTop (nhds (1 / (1 + a * Real.exp (-x) * L2))) := by
    -- Show that the denominator is never 0
    have h_denom : ∀ n : ℕ, 1 + a * Real.exp (-x) * (1 / tail (a * Real.exp (-x)) x n 0) ≠ 0 := by
      intro n
      have h_ge : 1 ≤ tail (a * Real.exp (-x)) x n 0 :=
        tail_ge_one (a * Real.exp (-x)) x (by positivity) n 0
      have h_tail_pos : 0 < tail (a * Real.exp (-x)) x n 0 := by linarith
      have : 0 < 1 / tail (a * Real.exp (-x)) x n 0 := by positivity
      have : 0 < a * Real.exp (-x) := by positivity
      have : 0 < a * Real.exp (-x) * (1 / tail (a * Real.exp (-x)) x n 0) := by positivity
      linarith
    -- Use continuity of division and multiplication
    have h_inner : Tendsto (fun n => 1 / tail (a * Real.exp (-x)) x n 0) atTop (nhds L2) := hL2
    have h_mul : Tendsto (fun n => a * Real.exp (-x) * (1 / tail (a * Real.exp (-x)) x n 0)) atTop (nhds (a * Real.exp (-x) * L2)) := by
      -- Use the fact that multiplication by a constant is continuous
      have : Tendsto (fun n => a * Real.exp (-x) * (1 / tail (a * Real.exp (-x)) x n 0)) atTop (nhds (a * Real.exp (-x) * L2)) :=
        (tendsto_const_nhds.mul h_inner)
      exact this
    have h_add : Tendsto (fun n => 1 + a * Real.exp (-x) * (1 / tail (a * Real.exp (-x)) x n 0)) atTop (nhds (1 + a * Real.exp (-x) * L2)) := by
      -- Use the fact that addition is continuous
      have : Tendsto (fun n => 1 + a * Real.exp (-x) * (1 / tail (a * Real.exp (-x)) x n 0)) atTop (nhds (1 + a * Real.exp (-x) * L2)) :=
        (tendsto_const_nhds.add h_mul)
      exact this
    -- Show that the limit of the denominator is non-zero
    have h_L2_nonneg : 0 ≤ L2 := by
      -- L2 is the limit of 1/tail (a*exp(-x)) x n 0, which is always positive
      have h_pos : ∀ n : ℕ, 0 < 1 / tail (a * Real.exp (-x)) x n 0 := by
        intro n
        have h_ge : 1 ≤ tail (a * Real.exp (-x)) x n 0 :=
          tail_ge_one (a * Real.exp (-x)) x (by positivity) n 0
        have h_tail_pos : 0 < tail (a * Real.exp (-x)) x n 0 := by linarith
        positivity
      exact ge_of_tendsto' hL2 (fun n => (h_pos n).le)
    have h_denom_ne_zero : 1 + a * Real.exp (-x) * L2 ≠ 0 := by
      have : 0 < 1 + a * Real.exp (-x) * L2 := by
        have : 0 < a * Real.exp (-x) := by positivity
        nlinarith
      linarith
    -- Use continuity of division: const / function
    have : Tendsto (fun n => 1 / (1 + a * Real.exp (-x) * (1 / tail (a * Real.exp (-x)) x n 0))) atTop (nhds (1 / (1 + a * Real.exp (-x) * L2))) := by
      -- Use Tendsto.div: (const 1) / (function)
      apply tendsto_const_nhds.div h_add h_denom_ne_zero
    exact this
  -- Since the two functions are eventually equal, their limits are equal
  have h_L1_eq : L1 = 1 / (1 + a * Real.exp (-x) * L2) := by
    have hL1_rhs : Tendsto (fun n => 1 / (1 + a * Real.exp (-x) * (1 / tail (a * Real.exp (-x)) x n 0))) atTop (nhds L1) :=
      hL1'.congr' h_eq
    apply tendsto_nhds_unique hL1_rhs h_rhs_tendsto
  -- Substitute back to get the functional equation
  rw [hR1, hR2, h_L1_eq]

/-! ## Component 1: Convergence

The continued fraction R(a, x) converges for a > 0, x > 0.
-/

/-- The partial numerators c_k = a e^{-(k+1)x} of R(a, x). -/
noncomputable def cfc (a x : ℝ) (k : ℕ) : ℝ := a * Real.exp (-(k + 1 : ℕ) * x)

/-- Successive tails differ by at most the product of the partial numerators. -/
lemma tail_diff_le (a x : ℝ) (ha : 0 < a) (n : ℕ) : ∀ k : ℕ,
    |tail a x (n + 1) k - tail a x n k| ≤ ∏ i ∈ Finset.range (n + 1), cfc a x (k + i) := by
  induction n with
  | zero =>
    intro k
    simp only [tail, zero_add, Finset.prod_range_one, add_zero, cfc]
    rw [div_one, add_sub_cancel_left, abs_of_pos (mul_pos ha (Real.exp_pos _))]
  | succ n ih =>
    intro k
    have h1 := tail_ge_one a x ha (n + 1) (k + 1)
    have h2 := tail_ge_one a x ha n (k + 1)
    have hc : 0 < cfc a x k := by unfold cfc; positivity
    have e : tail a x (n + 1 + 1) k - tail a x (n + 1) k =
        cfc a x k * (tail a x n (k + 1) - tail a x (n + 1) (k + 1)) /
          (tail a x (n + 1) (k + 1) * tail a x n (k + 1)) := by
      rw [tail_recurrence, tail_recurrence a x n k]
      unfold cfc
      field_simp
      ring
    have hpos : 0 < tail a x (n + 1) (k + 1) * tail a x n (k + 1) :=
      mul_pos (by linarith) (by linarith)
    rw [e, abs_div, abs_mul, abs_of_pos hc, abs_of_pos hpos, abs_sub_comm (tail a x n (k + 1))]
    rw [Finset.prod_range_succ', add_zero]
    have hih := ih (k + 1)
    simp only [show ∀ i, k + 1 + i = k + (i + 1) from fun i => by ring] at hih
    calc cfc a x k * |tail a x (n + 1) (k + 1) - tail a x n (k + 1)| /
          (tail a x (n + 1) (k + 1) * tail a x n (k + 1))
        ≤ cfc a x k * |tail a x (n + 1) (k + 1) - tail a x n (k + 1)| := by
          apply div_le_self (by positivity)
          nlinarith
      _ ≤ cfc a x k * ∏ i ∈ Finset.range (n + 1), cfc a x (k + (i + 1)) := by
          gcongr
      _ = _ := by ring

/-- Component 1: The continued fraction converges for a > 0, x > 0. -/
theorem R_converges (a x : ℝ) (ha : 0 < a) (hx : 0 < x) :
    ∃ L : ℝ, Tendsto (fun n => 1 / tail a x n 0) atTop (nhds L) := by
  set d : ℕ → ℝ := fun n => ∏ i ∈ Finset.range (n + 1), cfc a x i with hd
  have hcpos : ∀ i, 0 < cfc a x i := fun i => by unfold cfc; positivity
  have hdpos : ∀ n, 0 < d n := fun n => Finset.prod_pos fun i _ => hcpos i
  have hdist : ∀ n, dist (1 / tail a x n 0) (1 / tail a x n.succ 0) ≤ d n := by
    intro n
    have t1 := tail_ge_one a x ha n 0
    have t2 := tail_ge_one a x ha (n + 1) 0
    have hp : 0 < tail a x n 0 * tail a x (n + 1) 0 := mul_pos (by linarith) (by linarith)
    have e : 1 / tail a x n 0 - 1 / tail a x (n + 1) 0 =
        (tail a x (n + 1) 0 - tail a x n 0) / (tail a x n 0 * tail a x (n + 1) 0) := by
      field_simp
    rw [Real.dist_eq, Nat.succ_eq_add_one, e, abs_div, abs_of_pos hp]
    have hb := tail_diff_le a x ha n 0
    simp only [zero_add] at hb
    calc |tail a x (n + 1) 0 - tail a x n 0| / (tail a x n 0 * tail a x (n + 1) 0)
        ≤ |tail a x (n + 1) 0 - tail a x n 0| := div_le_self (abs_nonneg _) (by nlinarith)
      _ ≤ d n := hb
  have hsum : Summable d := by
    refine summable_of_ratio_test_tendsto_lt_one (l := 0) zero_lt_one
      (Eventually.of_forall fun n => (hdpos n).ne') ?_
    have hr : ∀ n, ‖d (n + 1)‖ / ‖d n‖ = cfc a x (n + 1) := by
      intro n
      rw [Real.norm_of_nonneg (hdpos _).le, Real.norm_of_nonneg (hdpos _).le, hd]
      simp only
      rw [Finset.prod_range_succ]
      have hne : (∏ i ∈ Finset.range (n + 1), cfc a x i) ≠ 0 := (hdpos n).ne'
      field_simp
    simp_rw [hr]
    unfold cfc
    have h0 : Tendsto (fun n : ℕ => -((n + 1 + 1 : ℕ) : ℝ) * x) atTop atBot := by
      have : Tendsto (fun n : ℕ => ((n + 1 + 1 : ℕ) : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)
      exact (tendsto_neg_atTop_atBot.comp (this.atTop_mul_const hx)).congr fun n => by
        simp only [Function.comp]; ring
    simpa using (Real.tendsto_exp_atBot.comp h0).const_mul a
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_dist_le_of_summable d hdist hsum)
  exact ⟨L, hL⟩

/-! ## Component 3: Cubic defect bound

|R(a, x) - cubicApprox(a, x)| = O(x^4) as x → 0+.
-/

/-! ### Q8690 helpers for cubic_defect_O_x4 -/

/-- R(a, x) is in [0, 1] for a > 0, x > 0. -/
private lemma R_mem_Icc_zero_one
    (a x : ℝ) (ha : 0 < a) (hx : 0 < x) :
    R a x ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨L, hL⟩ := R_converges a x ha hx
  have hR : R a x = L := by
    rw [R]
    exact Tendsto.limUnder_eq hL
  rw [hR]
  constructor
  · exact ge_of_tendsto' hL (fun n => by
      have ht : 1 ≤ tail a x n 0 :=
        tail_ge_one a x ha n 0
      exact div_nonneg (by norm_num) (by linarith))
  · exact le_of_tendsto' hL (fun n => by
      have ht : 1 ≤ tail a x n 0 :=
        tail_ge_one a x ha n 0
      have htpos : 0 < tail a x n 0 := by
        linarith
      exact (div_le_one htpos).2 ht)

/-- Convenience wrapper for the already-proved functional equation. -/
private lemma R_functional
    (a x : ℝ) (ha : 0 < a) (hx : 0 < x) :
    R a x =
      1 / (1 + a * Real.exp (-x) *
        R (a * Real.exp (-x)) x) := by
  have hshift : 0 < a * Real.exp (-x) :=
    mul_pos ha (Real.exp_pos _)
  exact R_functional_equation a x ha hx
    (R_converges a x ha hx)
    (R_converges (a * Real.exp (-x)) x hshift hx)

/-- The two-step Möbius map arising from two applications of the functional equation. -/
private noncomputable def twoStepMap (u v y : ℝ) : ℝ :=
  (1 + v * y) / (1 + u + v * y)

/-- Two-step functional equation for R. -/
private lemma R_two_step
    (a x : ℝ) (ha : 0 < a) (hx : 0 < x) :
    R a x =
      twoStepMap
        (a * Real.exp (-x))
        (a * Real.exp (-(2 : ℝ) * x))
        (R (a * Real.exp (-(2 : ℝ) * x)) x) := by
  let u := a * Real.exp (-x)
  let v := a * Real.exp (-(2 : ℝ) * x)
  let y := R v x

  have hu : 0 < u := by
    dsimp [u]
    exact mul_pos ha (Real.exp_pos _)
  have hv : 0 < v := by
    dsimp [v]
    exact mul_pos ha (Real.exp_pos _)

  have hshift : u * Real.exp (-x) = v := by
    dsimp [u, v]
    calc
      a * Real.exp (-x) * Real.exp (-x)
          = a * (Real.exp (-x) * Real.exp (-x)) := by ring
      _ = a * Real.exp ((-x) + (-x)) := by
          rw [← Real.exp_add]
      _ = a * Real.exp (-(2 : ℝ) * x) := by
          rw [show (-x : ℝ) + (-x) = -(2 : ℝ) * x by ring]
      _ = v := by rfl

  have h1 := R_functional a x ha hx
  have h2 := R_functional u x hu hx
  rw [hshift] at h2

  have hR0 : 0 ≤ y :=
    (R_mem_Icc_zero_one v x hv hx).1

  have hinner : 0 < 1 + v * y := by
    have hmul : 0 ≤ v * y := mul_nonneg hv.le hR0
    linarith

  have houter : 0 < 1 + u * (1 / (1 + v * y)) := by
    have hinv : 0 < 1 / (1 + v * y) := one_div_pos.mpr hinner
    have hmul : 0 < u * (1 / (1 + v * y)) := mul_pos hu hinv
    linarith

  have hden : 0 < 1 + u + v * y := by
    have hmul : 0 ≤ v * y := mul_nonneg hv.le hR0
    linarith

  rw [h1, h2, twoStepMap]
  dsimp [u, v, y]
  have hL : (1 + v * y) / (1 + u + v * y) =
      1 / (1 + u * (1 / (1 + v * y))) := by
    field_simp [hinner.ne', houter.ne', hden.ne']
    <;> ring_nf
  rw [← hL]

/-! ### Q8690 two-step map lemmas (8-11) -/

/-- Exact difference formula for the two-step map. -/
private lemma twoStepMap_sub
    {u v y z : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hy : 0 ≤ y) (hz : 0 ≤ z) :
    twoStepMap u v y - twoStepMap u v z =
      u * v * (y - z) /
        ((1 + u + v * y) * (1 + u + v * z)) := by
  have hdy : 0 < 1 + u + v * y := by
    nlinarith [mul_nonneg hv hy]
  have hdz : 0 < 1 + u + v * z := by
    nlinarith [mul_nonneg hv hz]
  unfold twoStepMap
  field_simp [hdy.ne', hdz.ne']
  ring

/-- One-parameter Lipschitz estimate for the two-step map. -/
private lemma twoStepMap_lipschitz
    {u v y z : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hvu : v ≤ u)
    (hy : 0 ≤ y) (hz : 0 ≤ z) :
    |twoStepMap u v y - twoStepMap u v z| ≤
      (u / (1 + u)) ^ 2 * |y - z| := by
  have hbase : 0 < 1 + u := by
    linarith
  have hden_y : 0 < 1 + u + v * y := by
    have hmul : 0 ≤ v * y := mul_nonneg hv hy
    linarith
  have hden_z : 0 < 1 + u + v * z := by
    have hmul : 0 ≤ v * z := mul_nonneg hv hz
    linarith
  have hbase_y : 1 + u ≤ 1 + u + v * y := by
    have hmul : 0 ≤ v * y := mul_nonneg hv hy
    linarith
  have hbase_z : 1 + u ≤ 1 + u + v * z := by
    have hmul : 0 ≤ v * z := mul_nonneg hv hz
    linarith
  have hnum : u * v ≤ u ^ 2 := by
    rw [pow_two]
    exact mul_le_mul_of_nonneg_left hvu hu
  have hden :
      (1 + u) ^ 2 ≤
        (1 + u + v * y) * (1 + u + v * z) := by
    rw [pow_two]
    exact mul_le_mul hbase_y hbase_z hbase.le hden_y.le
  have hcoef :
      u * v /
          ((1 + u + v * y) * (1 + u + v * z)) ≤
        (u / (1 + u)) ^ 2 := by
    calc
      u * v /
            ((1 + u + v * y) * (1 + u + v * z))
          ≤ u ^ 2 /
            ((1 + u + v * y) * (1 + u + v * z)) := by
              exact div_le_div_of_nonneg_right hnum
                (mul_nonneg hden_y.le hden_z.le)
      _ ≤ u ^ 2 / (1 + u) ^ 2 := by
            exact div_le_div_of_nonneg_left
              (sq_nonneg u) (pow_pos hbase 2) hden
      _ = (u / (1 + u)) ^ 2 := by
            rw [div_pow]
  calc
    |twoStepMap u v y - twoStepMap u v z|
        = |u * v * (y - z) /
            ((1 + u + v * y) * (1 + u + v * z))| := by
            rw [twoStepMap_sub hu hv hy hz]
    _ = (u * v /
          ((1 + u + v * y) * (1 + u + v * z))) *
          |y - z| := by
            simp only [abs_div, abs_mul,
              abs_of_nonneg hu, abs_of_nonneg hv,
              abs_of_nonneg hden_y.le,
              abs_of_nonneg hden_z.le]
            ring
    _ ≤ (u / (1 + u)) ^ 2 * |y - z| := by
          exact mul_le_mul_of_nonneg_right hcoef (abs_nonneg _)

/-- Monotonicity of `u / (1 + u)` on the nonnegative reals. -/
private lemma frac_one_add_mono
    {u a : ℝ} (hu : 0 ≤ u) (hua : u ≤ a) :
    u / (1 + u) ≤ a / (1 + a) := by
  have ha : 0 ≤ a := hu.trans hua
  have hdu : 0 < 1 + u := by
    linarith
  have hda : 0 < 1 + a := by
    linarith
  rw [div_le_div_iff₀ hdu hda]
  nlinarith

/-- Uniform two-step contraction on the whole parameter interval. -/
private lemma twoStepMap_lipschitz_uniform
    (a u v y z : ℝ)
    (ha : 0 < a)
    (hu : 0 ≤ u) (hua : u ≤ a)
    (hv : 0 ≤ v) (hvu : v ≤ u)
    (hy : 0 ≤ y) (hz : 0 ≤ z) :
    |twoStepMap u v y - twoStepMap u v z| ≤
      (a / (1 + a)) ^ 2 * |y - z| := by
  have hLip :=
    twoStepMap_lipschitz hu hv hvu hy hz
  have hfrac :
      u / (1 + u) ≤ a / (1 + a) :=
    frac_one_add_mono hu hua
  have hfrac0 :
      0 ≤ u / (1 + u) := by
    exact div_nonneg hu (by linarith)
  have hsq :
      (u / (1 + u)) ^ 2 ≤
        (a / (1 + a)) ^ 2 :=
    pow_le_pow_left₀ hfrac0 hfrac 2
  calc
    |twoStepMap u v y - twoStepMap u v z|
        ≤ (u / (1 + u)) ^ 2 * |y - z| :=
      hLip
    _ ≤ (a / (1 + a)) ^ 2 * |y - z| := by
      exact mul_le_mul_of_nonneg_right hsq (abs_nonneg _)

/-! ### Q8690 contraction and orbit lemmas (12-15) -/

/-- Uniform two-step contraction constant. -/
private noncomputable def contractionQ (a : ℝ) : ℝ :=
  (a / (1 + a)) ^ 2

/-- The contraction constant lies in `[0,1)`. -/
private lemma contractionQ_bounds (a : ℝ) (ha : 0 < a) :
    0 ≤ contractionQ a ∧ contractionQ a < 1 := by
  have hden : 0 < 1 + a := by
    linarith
  have hfrac_pos : 0 < a / (1 + a) := by
    exact div_pos ha hden
  have hfrac_lt_one : a / (1 + a) < 1 := by
    exact (div_lt_one hden).2 (by linarith)
  unfold contractionQ
  constructor
  · exact sq_nonneg _
  · exact (sq_lt_one_iff₀ hfrac_pos.le).2 hfrac_lt_one

/-- The contraction constant is strictly less than 1. -/
private lemma contractionQ_lt_one (a : ℝ) (ha : 0 < a) :
    contractionQ a < 1 := (contractionQ_bounds a ha).2

/-- The parameter orbit for two functional-equation steps at a time. -/
private noncomputable def orbit2 (a x : ℝ) (n : ℕ) : ℝ :=
  a * Real.exp (-((2 * n : ℕ) : ℝ) * x)

/-- The two-step parameter orbit stays in `(0,a]` for `x ≥ 0`. -/
private lemma orbit2_mem_Ioc
    (a x : ℝ) (ha : 0 < a) (hx : 0 ≤ x) (n : ℕ) :
    orbit2 a x n ∈ Set.Ioc (0 : ℝ) a := by
  constructor
  · unfold orbit2
    exact mul_pos ha (Real.exp_pos _)
  · unfold orbit2
    have hn : 0 ≤ ((2 * n : ℕ) : ℝ) := by
      positivity
    have harg : -((2 * n : ℕ) : ℝ) * x ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hn) hx
    have hexp :
        Real.exp (-((2 * n : ℕ) : ℝ) * x) ≤ 1 :=
      Real.exp_le_one_iff.mpr harg
    exact mul_le_of_le_one_right ha.le hexp

/-- The two-step parameter orbit tends to zero as n → ∞ for x > 0. -/
private lemma orbit2_tendsto_zero
    (a x : ℝ) (ha : 0 < a) (hx : 0 < x) :
    Tendsto (fun n : ℕ => orbit2 a x n) atTop (nhds (0 : ℝ)) := by
  -- 1. (2*n : ℝ) → +∞.
  have hnat :
      Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop

  have h2n :
      Tendsto (fun n : ℕ => (2 * n : ℝ)) atTop atTop := by
    simpa [mul_comm] using
      hnat.atTop_mul_const (show (0 : ℝ) < 2 by norm_num)

  -- First multiply by the positive constant x:
  -- (2*n : ℝ) * x → +∞.
  have h2nx :
      Tendsto (fun n : ℕ => (2 * n : ℝ) * x) atTop atTop := by
    exact h2n.atTop_mul_const hx

  -- 2-3. Negating sends +∞ to -∞, hence
  -- -(2*n : ℝ) * x → -∞.
  have hneg :
      Tendsto (fun n : ℕ => -(2 * n : ℝ) * x) atTop atBot := by
    first | exact (tendsto_neg_atTop_atBot.comp h2nx) | (have hsimpa_aux := (tendsto_neg_atTop_atBot.comp h2nx); simp only [neg_mul] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := (tendsto_neg_atTop_atBot.comp h2nx); simp only [neg_mul] at hsimpa_aux ⊢; exact hsimpa_aux) | simpa only [neg_mul] using (tendsto_neg_atTop_atBot.comp h2nx)

  -- 4. exp(t) → 0 as t → -∞.
  have hexp :
      Tendsto
        (fun n : ℕ => Real.exp (-(2 * n : ℝ) * x))
        atTop
        (nhds 0) := by
    first | exact (Real.tendsto_exp_atBot.comp hneg) | (have hsimpa_aux := (Real.tendsto_exp_atBot.comp hneg); simp only [Function.comp_apply] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := (Real.tendsto_exp_atBot.comp hneg); simp only [Function.comp_apply] at hsimpa_aux ⊢; exact hsimpa_aux) | simpa only [Function.comp_apply] using (Real.tendsto_exp_atBot.comp hneg)

  -- 5. Multiplication by the fixed constant a preserves the limit 0.
  have hmul :
      Tendsto
        (fun n : ℕ => a * Real.exp (-(2 * n : ℝ) * x))
        atTop
        (nhds (a * 0)) :=
    hexp.const_mul a

  simpa [orbit2] using hmul

/-! ### Q8690 Lemma 17: cubicTwoStepResidual and derivative cancellations -/

/-- The explicit Q8690 two-step cubic residual. -/
private noncomputable def cubicTwoStepResidual (b x : ℝ) : ℝ :=
  cubicApprox b x -
    twoStepMap
      (b * Real.exp (-x))
      (b * Real.exp (-(2 : ℝ) * x))
      (cubicApprox (b * Real.exp (-(2 : ℝ) * x)) x)

/-- The leading factor satisfies the quadratic fixed-point equation
for every nonnegative parameter. -/
private lemma leadingFactor_quadratic_nonneg
    (a : ℝ) (ha : 0 ≤ a) :
    a * leadingFactor a ^ 2 + leadingFactor a = 1 := by
  have hrad : 0 ≤ 1 + 4 * a := by
    nlinarith
  have hs :
      (Real.sqrt (1 + 4 * a)) ^ 2 = 1 + 4 * a :=
    Real.sq_sqrt hrad
  have hden :
      1 + Real.sqrt (1 + 4 * a) ≠ 0 := by
    nlinarith [Real.sqrt_nonneg (1 + 4 * a)]
  unfold leadingFactor
  field_simp [hden]
  have hsqrt_comm : Real.sqrt (1 + a * 4) = Real.sqrt (1 + 4 * a) := by
    rw [show 1 + a * 4 = 1 + 4 * a by ring]
  rw [hsqrt_comm]
  simp only [add_sq]
  rw [hs]
  ring_nf

/-- Fixed-point form of the preceding quadratic identity. -/
private lemma leadingFactor_fixed_point_nonneg
    (a : ℝ) (ha : 0 ≤ a) :
    leadingFactor a =
      1 / (1 + a * leadingFactor a) := by
  have hq :=
    leadingFactor_quadratic_nonneg a ha
  have hlfpos : 0 < leadingFactor a := by
    unfold leadingFactor
    have hdenpos :
        0 < 1 + Real.sqrt (1 + 4 * a) := by
      nlinarith [Real.sqrt_nonneg (1 + 4 * a)]
    exact div_pos (by norm_num) hdenpos
  have hdenpos :
      0 < 1 + a * leadingFactor a := by
    have hmul :
        0 ≤ a * leadingFactor a :=
      mul_nonneg ha hlfpos.le
    linarith
  apply (eq_div_iff hdenpos.ne').2
  nlinarith [hq]

/-- The two-step residual vanishes at x = 0 for nonnegative parameter. -/
private lemma cubicTwoStepResidual_zero
    (b : ℝ) (hb : 0 ≤ b) :
    cubicTwoStepResidual b 0 = 0 := by
  unfold cubicTwoStepResidual
  have hexp0 : Real.exp (-(0 : ℝ)) = 1 := by norm_num
  have hexp20 : Real.exp (-(2 : ℝ) * (0 : ℝ)) = 1 := by norm_num
  rw [hexp0, hexp20]
  have hb0 : b * (1 : ℝ) = b := by ring
  rw [hb0]
  have hmap :
      twoStepMap b b (cubicApprox b 0) = cubicApprox b 0 := by
    unfold twoStepMap
    have hca : 0 < cubicApprox b 0 := by
      unfold cubicApprox
      have hlead : 0 < leadingFactor b := by
        unfold leadingFactor
        have hsqrt : 0 ≤ Real.sqrt (1 + 4 * b) := Real.sqrt_nonneg _
        have hden : 0 < 1 + Real.sqrt (1 + 4 * b) := by linarith
        exact div_pos (by norm_num) hden
      exact mul_pos hlead (Real.exp_pos _)
    have hden : 1 + b + b * cubicApprox b 0 ≠ 0 := by
      nlinarith [hb, hca.le]
    have hlf : b * leadingFactor b ^ 2 + leadingFactor b = 1 :=
      leadingFactor_quadratic_nonneg b hb
    have hca0 : cubicApprox b 0 = leadingFactor b := by
      unfold cubicApprox exponentPrefix
      simp [exponentPrefix]
      <;> norm_num
      <;> simp [Real.exp_zero]
    rw [hca0]
    have hlfne : leadingFactor b ≠ 0 := by
      unfold leadingFactor
      have hsqrt : 0 ≤ Real.sqrt (1 + 4 * b) := Real.sqrt_nonneg _
      have hden : 0 < 1 + Real.sqrt (1 + 4 * b) := by linarith
      exact (div_pos (by norm_num) hden).ne'
    -- Goal: (1 + b * lf) / (1 + b + b * lf) = lf
    -- From hlf: b * lf^2 + lf = 1
    -- So: lf * (1 + b + b * lf) = lf + b * lf + b * lf^2 = lf + b * lf + (1 - lf) = 1 + b * lf
    have hmain : leadingFactor b * (1 + b + b * leadingFactor b) = 1 + b * leadingFactor b := by
      nlinarith [hlf]
    -- Now we have: lf * (1 + b + b * lf) = 1 + b * lf
    -- Divide both sides by (1 + b + b * lf): lf = (1 + b * lf) / (1 + b + b * lf)
    have hden2 : 1 + b + b * leadingFactor b ≠ 0 := by
      nlinarith [hb, hca.le]
    rw [eq_comm]
    rw [eq_div_iff hden2]
    <;> linarith [hmain]
  rw [hmap]
  ring

/-- Lemma 17: first derivative cancellation for the Q8690
two-step residual. -/
private lemma q8802_exponentPrefix_zero (a : ℝ) :
    exponentPrefix a 0 = 0 := by
  simp [exponentPrefix]

private lemma q8802_cubicApprox_at_zero (a : ℝ) :
    cubicApprox a 0 = leadingFactor a := by
  simp [cubicApprox, q8802_exponentPrefix_zero]

private lemma q8802_leadingFactor_pos (a : ℝ) :
    0 < leadingFactor a := by
  unfold leadingFactor
  have hs : 0 ≤ Real.sqrt (1 + 4 * a) :=
    Real.sqrt_nonneg _
  have hd : 0 < 1 + Real.sqrt (1 + 4 * a) := by
    linarith
  exact div_pos (by norm_num) hd

private lemma q8802_shift1_d1 (a : ℝ) :
    HasDerivAt
      (fun x : ℝ => a * Real.exp (-x))
      (-a) 0 := by
  have hneg :
      HasDerivAt (fun x : ℝ => -x) (-1) 0 := by
    first | exact (hasDerivAt_id (0 : ℝ)).neg | (have hsimpa_aux := (hasDerivAt_id (0 : ℝ)).neg; simp at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := (hasDerivAt_id (0 : ℝ)).neg; simp at hsimpa_aux ⊢; exact hsimpa_aux) | simpa using (hasDerivAt_id (0 : ℝ)).neg
  have h :=
    (Real.hasDerivAt_exp (-(0 : ℝ))).comp 0 hneg
  convert h.const_mul a using 1 <;> (try rfl) <;> norm_num <;> ring

private lemma q8802_shift2_d1 (a : ℝ) :
    HasDerivAt
      (fun x : ℝ => a * Real.exp (-(2 : ℝ) * x))
      (-2 * a) 0 := by
  have hlin :
      HasDerivAt
        (fun x : ℝ => -(2 : ℝ) * x) (-2) 0 := by
    convert
      (hasDerivAt_id (0 : ℝ)).const_mul (-(2 : ℝ))
      using 1 <;> (try rfl) <;> ring
  have h :=
    (Real.hasDerivAt_exp (-(2 : ℝ) * (0 : ℝ))).comp 0 hlin
  convert h.const_mul a using 1 <;> (try rfl) <;> norm_num <;> ring

private lemma q8802_cubicApprox_fixed_d1 (a : ℝ) :
    HasDerivAt
      (fun x : ℝ => cubicApprox a x)
      (leadingFactor a * (a / (1 + 4 * a))) 0 := by
  have hx : HasDerivAt (fun x : ℝ => x) 1 0 :=
    hasDerivAt_id 0

  have hx2 : HasDerivAt (fun x : ℝ => x ^ 2) 0 0 := by
    first | exact hx.pow 2 | (have hsimpa_aux := hx.pow 2; simp at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hx.pow 2; simp at hsimpa_aux ⊢; exact hsimpa_aux) | simpa using hx.pow 2

  have hx3 : HasDerivAt (fun x : ℝ => x ^ 3) 0 0 := by
    first | exact hx.pow 3 | (have hsimpa_aux := hx.pow 3; simp at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hx.pow 3; simp at hsimpa_aux ⊢; exact hsimpa_aux) | simpa using hx.pow 3

  have ht1 :
      HasDerivAt
        (fun x : ℝ => a * x / (1 + 4 * a))
        (a / (1 + 4 * a)) 0 := by
    simpa using
      ((hx.const_mul a).div_const (1 + 4 * a))

  have ht2 :
      HasDerivAt
        (fun x : ℝ =>
          a * (1 - a) * x ^ 2 /
            (2 * Real.rpow (1 + 4 * a) (5 / 2 : ℝ)))
        0 0 := by
    simpa using
      ((hx2.const_mul (a * (1 - a))).div_const
        (2 * Real.rpow (1 + 4 * a) (5 / 2 : ℝ)))

  have ht3 :
      HasDerivAt
        (fun x : ℝ =>
          a * (1 - a) * (1 - 14 * a) * x ^ 3 /
            (6 * (1 + 4 * a) ^ 4))
        0 0 := by
    simpa using
      ((hx3.const_mul
          (a * (1 - a) * (1 - 14 * a))).div_const
        (6 * (1 + 4 * a) ^ 4))

  have hE :
      HasDerivAt
        (exponentPrefix a)
        (a / (1 + 4 * a)) 0 := by
    unfold exponentPrefix
    first | exact (ht1.sub ht2).add ht3 | (have hsimpa_aux := (ht1.sub ht2).add ht3; simp at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := (ht1.sub ht2).add ht3; simp at hsimpa_aux ⊢; exact hsimpa_aux) | simpa using (ht1.sub ht2).add ht3

  have hExp :
      HasDerivAt
        (fun x : ℝ => Real.exp (exponentPrefix a x))
        (a / (1 + 4 * a)) 0 := by
    have h :=
      (Real.hasDerivAt_exp (exponentPrefix a 0)).comp 0 hE
    first | exact h | (have hsimpa_aux := h; simp [q8802_exponentPrefix_zero] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := h; simp [q8802_exponentPrefix_zero] at hsimpa_aux ⊢; exact hsimpa_aux) | simpa [q8802_exponentPrefix_zero] using h

  unfold cubicApprox
  simpa using hExp.const_mul (leadingFactor a)

private lemma q8802_cubicApprox_shift2_d1
    (a : ℝ) (ha : 0 < a) :
    HasDerivAt
      (fun x : ℝ =>
        cubicApprox
          (a * Real.exp (-(2 : ℝ) * x)) x)
      (8 * a /
          (Real.sqrt (1 + 4 * a) *
            (1 + Real.sqrt (1 + 4 * a)) ^ 2) +
        leadingFactor a * (a / (1 + 4 * a))) 0 := by
  let s : ℝ := Real.sqrt (1 + 4 * a)

  have hDpos : 0 < 1 + 4 * a := by
    nlinarith

  have hDne : 1 + 4 * a ≠ 0 :=
    hDpos.ne'

  have hspos : 0 < s := by
    dsimp [s]
    exact Real.sqrt_pos.2 hDpos

  have hsne : s ≠ 0 :=
    hspos.ne'

  have hs1ne : 1 + s ≠ 0 := by
    linarith

  have hlfpos : 0 < leadingFactor a :=
    q8802_leadingFactor_pos a

  have hlfne : leadingFactor a ≠ 0 :=
    hlfpos.ne'

  have hx : HasDerivAt (fun x : ℝ => x) 1 0 :=
    hasDerivAt_id 0

  have hx2 : HasDerivAt (fun x : ℝ => x ^ 2) 0 0 := by
    first | exact hx.pow 2 | (have hsimpa_aux := hx.pow 2; simp at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hx.pow 2; simp at hsimpa_aux ⊢; exact hsimpa_aux) | simpa using hx.pow 2

  have hx3 : HasDerivAt (fun x : ℝ => x ^ 3) 0 0 := by
    first | exact hx.pow 3 | (have hsimpa_aux := hx.pow 3; simp at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hx.pow 3; simp at hsimpa_aux ⊢; exact hsimpa_aux) | simpa using hx.pow 3

  have hshift := q8802_shift2_d1 a

  have hbase :
      HasDerivAt
        (fun x : ℝ =>
          1 + 4 * (a * Real.exp (-(2 : ℝ) * x)))
        (-8 * a) 0 := by
    convert (hshift.const_mul 4).const_add 1 using 1 <;> (try rfl)
    <;> ring

  have hbase0ne :
      1 +
          4 * (a * Real.exp (-(2 : ℝ) * (0 : ℝ))) ≠
        0 := by
    norm_num
    exact hDne

  have hsqrt :
      HasDerivAt
        (fun x : ℝ =>
          Real.sqrt
            (1 + 4 * (a * Real.exp (-(2 : ℝ) * x))))
        ((1 / (2 * s)) * (-8 * a)) 0 := by
    have houter :
        HasDerivAt Real.sqrt
          (1 /
            (2 *
              Real.sqrt
                (1 +
                  4 *
                    (a *
                      Real.exp
                        (-(2 : ℝ) * (0 : ℝ))))))
          (1 +
            4 *
              (a *
                Real.exp (-(2 : ℝ) * (0 : ℝ)))) :=
      Real.hasDerivAt_sqrt hbase0ne
    have h := houter.comp 0 hbase
    first | exact h | (have hsimpa_aux := h; simp [s] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := h; simp [s] at hsimpa_aux ⊢; exact hsimpa_aux) | simpa [s] using h

  have hleadDen :
      HasDerivAt
        (fun x : ℝ =>
          1 +
            Real.sqrt
              (1 +
                4 *
                  (a * Real.exp (-(2 : ℝ) * x))))
        ((1 / (2 * s)) * (-8 * a)) 0 := by
    simpa using hsqrt.const_add 1

  have hleadDen0ne :
      1 +
          Real.sqrt
            (1 +
              4 *
                (a *
                  Real.exp (-(2 : ℝ) * (0 : ℝ)))) ≠
        0 := by
    norm_num
    exact hs1ne

  have htwo :
      HasDerivAt (fun _ : ℝ => (2 : ℝ)) 0 0 :=
    hasDerivAt_const 0 2

  have hlead_raw :=
    htwo.div hleadDen hleadDen0ne

  have hlead :
      HasDerivAt
        (fun x : ℝ =>
          leadingFactor
            (a * Real.exp (-(2 : ℝ) * x)))
        (8 * a / (s * (1 + s) ^ 2)) 0 := by
    unfold leadingFactor
    convert hlead_raw using 1 <;> (try rfl)
    (try simp only
      [neg_zero, mul_zero, Real.exp_zero, mul_one,
       one_mul, one_div]) <;>
    (try rw
      [show Real.sqrt (1 + 4 * a) = s from rfl]) <;>
    (try field_simp
      [ha.ne', hlfne, hDne, hsne, hs1ne]) <;>
    ring

  have hOneSubShift :
      HasDerivAt
        (fun x : ℝ =>
          1 - a * Real.exp (-(2 : ℝ) * x))
        (2 * a) 0 := by
    simpa [sub_eq_add_neg] using
      hshift.neg.const_add 1

  have h14Shift :
      HasDerivAt
        (fun x : ℝ =>
          14 * (a * Real.exp (-(2 : ℝ) * x)))
        (-28 * a) 0 := by
    convert hshift.const_mul 14 using 1 <;> (try rfl) <;> ring

  have hOneSub14Shift :
      HasDerivAt
        (fun x : ℝ =>
          1 - 14 * (a * Real.exp (-(2 : ℝ) * x)))
        (28 * a) 0 := by
    simpa [sub_eq_add_neg] using
      h14Shift.neg.const_add 1

  have hshift_num1 :
      HasDerivAt
        (fun x : ℝ =>
          (a * Real.exp (-(2 : ℝ) * x)) * x)
        a 0 := by
    convert hshift.mul hx using 1 <;> (try rfl)
    <;> norm_num
    <;> ring

  have hshift_t1 :
      HasDerivAt
        (fun x : ℝ =>
          (a * Real.exp (-(2 : ℝ) * x)) * x /
            (1 +
              4 *
                (a * Real.exp (-(2 : ℝ) * x))))
        (a / (1 + 4 * a)) 0 := by
    have h :=
      hshift_num1.div hbase hbase0ne
    convert h using 1 <;> (try rfl)
    (try simp only
      [neg_zero, mul_zero, Real.exp_zero, mul_one,
       one_mul, one_div]) <;>
    (try rw
      [show Real.sqrt (1 + 4 * a) = s from rfl]) <;>
    (try field_simp
      [ha.ne', hlfne, hDne, hsne, hs1ne]) <;>
    ring

  have hpow52 :
      HasDerivAt
        (fun x : ℝ =>
          Real.rpow
            (1 +
              4 *
                (a * Real.exp (-(2 : ℝ) * x)))
            (5 / 2 : ℝ))
        ((-8 * a) * (5 / 2 : ℝ) *
          Real.rpow
            (1 + 4 * a)
            ((5 / 2 : ℝ) - 1)) 0 := by
    have h :=
      hbase.rpow_const
        (p := (5 / 2 : ℝ))
        (Or.inl hbase0ne)
    simpa using h

  have hden2 :
      HasDerivAt
        (fun x : ℝ =>
          2 *
            Real.rpow
              (1 +
                4 *
                  (a * Real.exp (-(2 : ℝ) * x)))
              (5 / 2 : ℝ))
        (2 *
          ((-8 * a) * (5 / 2 : ℝ) *
            Real.rpow
              (1 + 4 * a)
              ((5 / 2 : ℝ) - 1))) 0 := by
    simpa using hpow52.const_mul 2

  have hden2ne :
      2 *
          Real.rpow
            (1 +
              4 *
                (a *
                  Real.exp (-(2 : ℝ) * (0 : ℝ))))
            (5 / 2 : ℝ) ≠
        0 := by
    have hb :
        0 <
          1 +
            4 *
              (a *
                Real.exp (-(2 : ℝ) * (0 : ℝ))) := by
      norm_num
      exact hDpos
    exact mul_ne_zero (by norm_num)
      (Real.rpow_pos_of_pos hb (5 / 2 : ℝ)).ne'

  have hshift_num2 :
      HasDerivAt
        (fun x : ℝ =>
          (a * Real.exp (-(2 : ℝ) * x)) *
            (1 - a * Real.exp (-(2 : ℝ) * x)) *
            x ^ 2)
        0 0 := by
    have h :=
      (hshift.mul hOneSubShift).mul hx2
    convert h using 1 <;> (try rfl)
    <;> norm_num
    <;> ring

  have hshift_t2 :
      HasDerivAt
        (fun x : ℝ =>
          (a * Real.exp (-(2 : ℝ) * x)) *
              (1 - a * Real.exp (-(2 : ℝ) * x)) *
              x ^ 2 /
            (2 *
              Real.rpow
                (1 +
                  4 *
                    (a *
                      Real.exp (-(2 : ℝ) * x)))
                (5 / 2 : ℝ)))
        0 0 := by
    have h :=
      hshift_num2.div hden2 hden2ne
    convert h using 1 <;> (try rfl) <;> norm_num

  have hbase4 :
      HasDerivAt
        (fun x : ℝ =>
          (1 +
            4 *
              (a * Real.exp (-(2 : ℝ) * x))) ^ 4)
        (4 * (1 + 4 * a) ^ 3 * (-8 * a)) 0 := by
    have h := hbase.pow 4
    convert h using 1 <;> (try rfl)
    <;> norm_num
    <;> ring

  have hden3 :
      HasDerivAt
        (fun x : ℝ =>
          6 *
            (1 +
              4 *
                (a * Real.exp (-(2 : ℝ) * x))) ^ 4)
        (6 *
          (4 * (1 + 4 * a) ^ 3 * (-8 * a))) 0 := by
    simpa using hbase4.const_mul 6

  have hden3ne :
      6 *
          (1 +
            4 *
              (a *
                Real.exp (-(2 : ℝ) * (0 : ℝ)))) ^ 4 ≠
        0 := by
    norm_num
    exact hDne

  have hshift_num3 :
      HasDerivAt
        (fun x : ℝ =>
          (a * Real.exp (-(2 : ℝ) * x)) *
            (1 - a * Real.exp (-(2 : ℝ) * x)) *
            (1 - 14 * (a * Real.exp (-(2 : ℝ) * x))) *
            x ^ 3)
        0 0 := by
    have h :=
      ((hshift.mul hOneSubShift).mul
        hOneSub14Shift).mul hx3
    convert h using 1 <;> (try rfl)
    <;> norm_num
    <;> ring

  have hshift_t3 :
      HasDerivAt
        (fun x : ℝ =>
          (a * Real.exp (-(2 : ℝ) * x)) *
              (1 - a * Real.exp (-(2 : ℝ) * x)) *
              (1 -
                14 *
                  (a * Real.exp (-(2 : ℝ) * x))) *
              x ^ 3 /
            (6 *
              (1 +
                4 *
                  (a *
                    Real.exp (-(2 : ℝ) * x))) ^ 4))
        0 0 := by
    have h :=
      hshift_num3.div hden3 hden3ne
    convert h using 1 <;> (try rfl) <;> norm_num

  have hEshift :
      HasDerivAt
        (fun x : ℝ =>
          exponentPrefix
            (a * Real.exp (-(2 : ℝ) * x)) x)
        (a / (1 + 4 * a)) 0 := by
    unfold exponentPrefix
    first | exact (hshift_t1.sub hshift_t2).add hshift_t3 | (have hsimpa_aux := (hshift_t1.sub hshift_t2).add hshift_t3; simp at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := (hshift_t1.sub hshift_t2).add hshift_t3; simp at hsimpa_aux ⊢; exact hsimpa_aux) | simpa using (hshift_t1.sub hshift_t2).add hshift_t3

  have hExpShift :
      HasDerivAt
        (fun x : ℝ =>
          Real.exp
            (exponentPrefix
              (a * Real.exp (-(2 : ℝ) * x)) x))
        (a / (1 + 4 * a)) 0 := by
    have h := hEshift.exp
    simpa [q8802_exponentPrefix_zero] using h

  have hCshift :
      HasDerivAt
        (fun x : ℝ =>
          cubicApprox
            (a * Real.exp (-(2 : ℝ) * x)) x)
        (8 * a / (s * (1 + s) ^ 2) +
          leadingFactor a * (a / (1 + 4 * a))) 0 := by
    unfold cubicApprox
    have h := hlead.mul hExpShift
    convert h using 1 <;> (try rfl)
    (try simp only
      [neg_zero, mul_zero, Real.exp_zero, mul_one,
       one_mul, q8802_exponentPrefix_zero, one_div]) <;>
    (try rw
      [show Real.sqrt (1 + 4 * a) = s from rfl]) <;>
    (try field_simp
      [ha.ne', hlfne, hDne, hsne, hs1ne]) <;>
    ring

  simpa [s] using hCshift


private lemma cubicTwoStepResidual_d1_zero
    (b : ℝ) (hb : 0 ≤ b) :
    iteratedDeriv 1
      (fun x : ℝ => cubicTwoStepResidual b x) 0 = 0 := by
  by_cases hb0 : b = 0
  · subst b
    have hzero :
        (fun x : ℝ => cubicTwoStepResidual 0 x) =
          (fun _ : ℝ => (0 : ℝ)) := by
      funext x
      simp [cubicTwoStepResidual, twoStepMap,
        cubicApprox, exponentPrefix, leadingFactor]
      <;> norm_num
    rw [hzero, iteratedDeriv_one]
    exact (hasDerivAt_const (0 : ℝ) (0 : ℝ)).deriv

  · have hbpos : 0 < b := by
      exact lt_of_le_of_ne hb (Ne.symm hb0)

    let s : ℝ := Real.sqrt (1 + 4 * b)

    have hDpos : 0 < 1 + 4 * b := by
      nlinarith

    have hspos : 0 < s := by
      dsimp [s]
      exact Real.sqrt_pos.2 hDpos

    have hsne : s ≠ 0 :=
      hspos.ne'

    have hs1ne : 1 + s ≠ 0 := by
      linarith

    have hsquare : s ^ 2 = 1 + 4 * b := by
      dsimp [s]
      exact Real.sq_sqrt hDpos.le

    have hB : b = (s ^ 2 - 1) / 4 := by
      linarith [hsquare]

    have hlfpos : 0 < leadingFactor b :=
      q8802_leadingFactor_pos b

    have hCfixed :=
      q8802_cubicApprox_fixed_d1 b

    let A : ℝ :=
      8 * b / (s * (1 + s) ^ 2) +
        leadingFactor b * (b / (1 + 4 * b))

    have hY :
        HasDerivAt
          (fun x : ℝ =>
            cubicApprox
              (b * Real.exp (-(2 : ℝ) * x)) x)
          A 0 := by
      simpa [A, s] using
        q8802_cubicApprox_shift2_d1 b hbpos

    have hU := q8802_shift1_d1 b
    have hV := q8802_shift2_d1 b

    let N1 : ℝ :=
      (-2 * b) * leadingFactor b + b * A

    have hVY :
        HasDerivAt
          (fun x : ℝ =>
            (b * Real.exp (-(2 : ℝ) * x)) *
              cubicApprox
                (b * Real.exp (-(2 : ℝ) * x)) x)
          N1 0 := by
      first | exact hV.mul hY | (have hsimpa_aux := hV.mul hY; simp [N1, q8802_cubicApprox_at_zero] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hV.mul hY; simp [N1, q8802_cubicApprox_at_zero] at hsimpa_aux ⊢; exact hsimpa_aux) | simpa [N1, q8802_cubicApprox_at_zero] using hV.mul hY

    have hNum :
        HasDerivAt
          (fun x : ℝ =>
            1 +
              (b * Real.exp (-(2 : ℝ) * x)) *
                cubicApprox
                  (b * Real.exp (-(2 : ℝ) * x)) x)
          N1 0 := by
      simpa using hVY.const_add 1

    have hLeft :
        HasDerivAt
          (fun x : ℝ =>
            1 + b * Real.exp (-x))
          (-b) 0 := by
      simpa using hU.const_add 1

    let D1 : ℝ := -b + N1

    have hDen :
        HasDerivAt
          (fun x : ℝ =>
            1 + b * Real.exp (-x) +
              (b * Real.exp (-(2 : ℝ) * x)) *
                cubicApprox
                  (b * Real.exp (-(2 : ℝ) * x)) x)
          D1 0 := by
      first | exact hLeft.add hVY | (have hsimpa_aux := hLeft.add hVY; simp [D1] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hLeft.add hVY; simp [D1] at hsimpa_aux ⊢; exact hsimpa_aux) | simpa [D1] using hLeft.add hVY

    let N0 : ℝ := 1 + b * leadingFactor b
    let D0 : ℝ := 1 + b + b * leadingFactor b

    have hD0pos : 0 < D0 := by
      dsimp [D0]
      have hmul :
          0 < b * leadingFactor b :=
        mul_pos hbpos hlfpos
      linarith

    have hD0ne : D0 ≠ 0 :=
      hD0pos.ne'

    have hDen0ne :
        1 +
            b * Real.exp (-(0 : ℝ)) +
            (b *
                Real.exp
                  (-(2 : ℝ) * (0 : ℝ))) *
              cubicApprox
                (b *
                  Real.exp
                    (-(2 : ℝ) * (0 : ℝ)))
                0 ≠
          0 := by
      simpa [D0, q8802_cubicApprox_at_zero] using hD0ne

    let M1 : ℝ :=
      (N1 * D0 - N0 * D1) / D0 ^ 2

    have hMap :
        HasDerivAt
          (fun x : ℝ =>
            twoStepMap
              (b * Real.exp (-x))
              (b * Real.exp (-(2 : ℝ) * x))
              (cubicApprox
                (b * Real.exp (-(2 : ℝ) * x)) x))
          M1 0 := by
      unfold twoStepMap
      first | exact hNum.div hDen hDen0ne | (have hsimpa_aux := hNum.div hDen hDen0ne; simp [M1, N0, D0, q8802_cubicApprox_at_zero] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hNum.div hDen hDen0ne; simp [M1, N0, D0, q8802_cubicApprox_at_zero] at hsimpa_aux ⊢; exact hsimpa_aux) | simpa [M1, N0, D0, q8802_cubicApprox_at_zero] using hNum.div hDen hDen0ne

    have hN0 :
        N0 = (1 + s) / 2 := by
      simp only [N0]
      unfold leadingFactor
      simp only
        [show Real.sqrt (1 + 4 * b) = s from rfl]
      rw [hB]
      field_simp [hs1ne]
      ring

    have hD0 :
        D0 = (1 + s) ^ 2 / 4 := by
      simp only [D0]
      unfold leadingFactor
      simp only
        [show Real.sqrt (1 + 4 * b) = s from rfl]
      rw [hB]
      field_simp [hs1ne]
      ring

    have hval :
        leadingFactor b * (b / (1 + 4 * b)) -
            M1 =
          0 := by
      simp only [M1]
      rw [hN0, hD0]
      simp only [D1, N1, A]
      unfold leadingFactor
      simp only
        [show Real.sqrt (1 + 4 * b) = s from rfl]
      rw [hB]
      field_simp [hsne, hs1ne]
      ring

    have hRes :
        HasDerivAt
          (fun x : ℝ => cubicTwoStepResidual b x)
          (leadingFactor b * (b / (1 + 4 * b)) - M1)
          0 := by
      unfold cubicTwoStepResidual
      exact hCfixed.sub hMap

    have hRes0 :
        HasDerivAt
          (fun x : ℝ => cubicTwoStepResidual b x)
          0 0 := by
      rw [hval] at hRes
      exact hRes

    rw [iteratedDeriv_one]
    exact hRes0.deriv


/-! ### Q8690 Lemma 18: second derivative cancellation -/

/-- Normalize the `5/2` real power at a positive parameter. -/
private lemma q8769_rpow_five_halves_eq_sqrt_pow_five
    (b : ℝ) (hb : 0 < b) :
    Real.rpow (1 + 4 * b) (5 / 2 : ℝ) =
      (Real.sqrt (1 + 4 * b)) ^ 5 := by
  have hbase : 0 ≤ 1 + 4 * b := by
    nlinarith
  simpa using
    (Real.rpow_div_two_eq_sqrt
      (x := 1 + 4 * b) (5 : ℝ) hbase)

/-- Q8690 Lemma 18: second-order cancellation of the two-step residual. -/
private noncomputable def q8804_p (b x : ℝ) : ℝ :=
  b * Real.exp (-(2 : ℝ) * x)

private noncomputable def q8804_u (b x : ℝ) : ℝ :=
  b * Real.exp (-x)

private noncomputable def q8804_D (b x : ℝ) : ℝ :=
  1 + 4 * q8804_p b x

private noncomputable def q8804_c1 (b x : ℝ) : ℝ :=
  q8804_p b x / q8804_D b x

private noncomputable def q8804_c1D (b x : ℝ) : ℝ :=
  -2 * q8804_p b x / q8804_D b x ^ 2

private noncomputable def q8804_c2 (b x : ℝ) : ℝ :=
  q8804_p b x * (1 - q8804_p b x) /
    (2 * Real.rpow (q8804_D b x) (5 / 2 : ℝ))

private noncomputable def q8804_c2D (b x : ℝ) : ℝ :=
  ((2 * q8804_p b x * (2 * q8804_p b x - 1)) *
        (2 * Real.rpow (q8804_D b x) (5 / 2 : ℝ)) -
      (q8804_p b x * (1 - q8804_p b x)) *
        (2 *
          ((-8 * q8804_p b x) * (5 / 2 : ℝ) *
            Real.rpow (q8804_D b x) ((5 / 2 : ℝ) - 1)))) /
    (2 * Real.rpow (q8804_D b x) (5 / 2 : ℝ)) ^ 2

private noncomputable def q8804_c3 (b x : ℝ) : ℝ :=
  q8804_p b x *
      (1 - q8804_p b x) *
      (1 - 14 * q8804_p b x) /
    (6 * q8804_D b x ^ 4)

private noncomputable def q8804_c3D (b x : ℝ) : ℝ :=
  ((-2 * q8804_p b x *
        (1 - 30 * q8804_p b x +
          42 * q8804_p b x ^ 2)) *
        (6 * q8804_D b x ^ 4) -
      (q8804_p b x *
          (1 - q8804_p b x) *
          (1 - 14 * q8804_p b x)) *
        (6 *
          (4 * q8804_D b x ^ 3 *
            (-8 * q8804_p b x)))) /
    (6 * q8804_D b x ^ 4) ^ 2

private noncomputable def q8804_fixedSlope (b x : ℝ) : ℝ :=
  b / (1 + 4 * b) -
    b * (1 - b) * x /
      Real.rpow (1 + 4 * b) (5 / 2 : ℝ) +
    b * (1 - b) * (1 - 14 * b) * x ^ 2 /
      (2 * (1 + 4 * b) ^ 4)

private noncomputable def q8804_shiftESlope (b x : ℝ) : ℝ :=
  q8804_c1D b x * x + q8804_c1 b x -
    (q8804_c2D b x * x ^ 2 +
      q8804_c2 b x * (2 * x)) +
    (q8804_c3D b x * x ^ 3 +
      q8804_c3 b x * (3 * x ^ 2))

private noncomputable def q8804_shiftLeadSlope (b x : ℝ) : ℝ :=
  4 * q8804_p b x /
    (Real.sqrt (q8804_D b x) *
      (1 + Real.sqrt (q8804_D b x)))

private noncomputable def q8804_shiftSlope (b x : ℝ) : ℝ :=
  q8804_shiftLeadSlope b x + q8804_shiftESlope b x

private noncomputable def q8804_num (b x : ℝ) : ℝ :=
  1 +
    q8804_p b x *
      cubicApprox (q8804_p b x) x

private noncomputable def q8804_den (b x : ℝ) : ℝ :=
  1 + q8804_u b x +
    q8804_p b x *
      cubicApprox (q8804_p b x) x

private noncomputable def q8804_numSlope (b x : ℝ) : ℝ :=
  q8804_p b x *
    cubicApprox (q8804_p b x) x *
    (-2 + q8804_shiftSlope b x)

private noncomputable def q8804_denSlope (b x : ℝ) : ℝ :=
  -q8804_u b x + q8804_numSlope b x

private noncomputable def q8804_mapSlope (b x : ℝ) : ℝ :=
  (q8804_numSlope b x * q8804_den b x -
      q8804_num b x * q8804_denSlope b x) /
    q8804_den b x ^ 2

private noncomputable def q8804_g1 (b x : ℝ) : ℝ :=
  cubicApprox b x * q8804_fixedSlope b x -
    q8804_mapSlope b x

private lemma q8804_p_pos
    (b : ℝ) (hb : 0 < b) (x : ℝ) :
    0 < q8804_p b x := by
  unfold q8804_p
  exact mul_pos hb (Real.exp_pos _)

private lemma q8804_D_pos
    (b : ℝ) (hb : 0 < b) (x : ℝ) :
    0 < q8804_D b x := by
  unfold q8804_D
  nlinarith [q8804_p_pos b hb x]

private lemma q8804_cubicApprox_pos (a x : ℝ) :
    0 < cubicApprox a x := by
  unfold cubicApprox
  exact mul_pos (q8802_leadingFactor_pos a) (Real.exp_pos _)

private lemma q8804_p_hasDerivAt
    (b x : ℝ) :
    HasDerivAt (q8804_p b)
      (-2 * q8804_p b x) x := by
  have hlin :
      HasDerivAt
        (fun y : ℝ => -(2 : ℝ) * y) (-2) x := by
    convert
      (hasDerivAt_id x).const_mul (-(2 : ℝ))
      using 1 <;> (try rfl) <;> ring
  have hexp :
      HasDerivAt
        (fun y : ℝ => Real.exp (-(2 : ℝ) * y))
        (-2 * Real.exp (-(2 : ℝ) * x)) x := by
    have h :=
      (Real.hasDerivAt_exp (-(2 : ℝ) * x)).comp x hlin
    convert h using 1 <;> (try rfl) <;> ring
  unfold q8804_p
  convert hexp.const_mul b using 1 <;> (try rfl) <;> ring

private lemma q8804_u_hasDerivAt
    (b x : ℝ) :
    HasDerivAt (q8804_u b)
      (-q8804_u b x) x := by
  unfold q8804_u
  have hneg :
      HasDerivAt (fun y : ℝ => -y) (-1) x := by
    first | exact (hasDerivAt_id x).neg | (have hsimpa_aux := (hasDerivAt_id x).neg; simp at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := (hasDerivAt_id x).neg; simp at hsimpa_aux ⊢; exact hsimpa_aux) | simpa using (hasDerivAt_id x).neg
  have hexp :
      HasDerivAt
        (fun y : ℝ => Real.exp (-y))
        (-Real.exp (-x)) x := by
    have h :=
      (Real.hasDerivAt_exp (-x)).comp x hneg
    convert h using 1 <;> (try rfl) <;> ring
  convert hexp.const_mul b using 1 <;> (try rfl) <;> ring

private lemma q8804_D_hasDerivAt
    (b x : ℝ) :
    HasDerivAt (q8804_D b)
      (-8 * q8804_p b x) x := by
  have hp := q8804_p_hasDerivAt b x
  unfold q8804_D
  convert (hp.const_mul 4).const_add 1 using 1 <;> (try rfl) <;> ring

private lemma q8804_c1_hasDerivAt
    (b : ℝ) (hb : 0 < b) (x : ℝ) :
    HasDerivAt (q8804_c1 b)
      (q8804_c1D b x) x := by
  have hp := q8804_p_hasDerivAt b x
  have hD := q8804_D_hasDerivAt b x
  have hDne : q8804_D b x ≠ 0 :=
    (q8804_D_pos b hb x).ne'
  have h := hp.div hD hDne
  unfold q8804_c1 q8804_c1D
  convert h using 1 <;> (try rfl)
  field_simp [hDne]
  simp only [q8804_D]
  ring

private lemma q8804_c2_hasDerivAt
    (b : ℝ) (hb : 0 < b) (x : ℝ) :
    HasDerivAt (q8804_c2 b)
      (q8804_c2D b x) x := by
  have hp := q8804_p_hasDerivAt b x
  have hD := q8804_D_hasDerivAt b x
  have hDpos := q8804_D_pos b hb x
  have hDne : q8804_D b x ≠ 0 := hDpos.ne'

  have hOneSub :
      HasDerivAt
        (fun y : ℝ => 1 - q8804_p b y)
        (2 * q8804_p b x) x := by
    simpa [sub_eq_add_neg] using hp.neg.const_add 1

  have hnum :
      HasDerivAt
        (fun y : ℝ =>
          q8804_p b y * (1 - q8804_p b y))
        (2 * q8804_p b x *
          (2 * q8804_p b x - 1)) x := by
    have h := hp.mul hOneSub
    convert h using 1 <;> (try rfl) <;> ring

  have hrpow :
      HasDerivAt
        (fun y : ℝ =>
          Real.rpow (q8804_D b y) (5 / 2 : ℝ))
        ((-8 * q8804_p b x) * (5 / 2 : ℝ) *
          Real.rpow
            (q8804_D b x) ((5 / 2 : ℝ) - 1)) x := by
    simpa using
      hD.rpow_const (p := (5 / 2 : ℝ)) (Or.inl hDne)

  have hden :
      HasDerivAt
        (fun y : ℝ =>
          2 * Real.rpow (q8804_D b y) (5 / 2 : ℝ))
        (2 *
          ((-8 * q8804_p b x) * (5 / 2 : ℝ) *
            Real.rpow
              (q8804_D b x) ((5 / 2 : ℝ) - 1))) x := by
    simpa using hrpow.const_mul 2

  have hdenne :
      2 * Real.rpow (q8804_D b x) (5 / 2 : ℝ) ≠ 0 := by
    exact mul_ne_zero (by norm_num)
      (Real.rpow_pos_of_pos hDpos (5 / 2 : ℝ)).ne'

  first | exact hnum.div hden hdenne | (have hsimpa_aux := hnum.div hden hdenne; simp [q8804_c2, q8804_c2D] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hnum.div hden hdenne; simp [q8804_c2, q8804_c2D] at hsimpa_aux ⊢; exact hsimpa_aux) | simpa [q8804_c2, q8804_c2D] using hnum.div hden hdenne

private lemma q8804_c3_hasDerivAt
    (b : ℝ) (hb : 0 < b) (x : ℝ) :
    HasDerivAt (q8804_c3 b)
      (q8804_c3D b x) x := by
  have hp := q8804_p_hasDerivAt b x
  have hD := q8804_D_hasDerivAt b x
  have hDne : q8804_D b x ≠ 0 :=
    (q8804_D_pos b hb x).ne'

  have hOneSub :
      HasDerivAt
        (fun y : ℝ => 1 - q8804_p b y)
        (2 * q8804_p b x) x := by
    simpa [sub_eq_add_neg] using hp.neg.const_add 1

  have h14 :
      HasDerivAt
        (fun y : ℝ => 14 * q8804_p b y)
        (-28 * q8804_p b x) x := by
    convert hp.const_mul 14 using 1 <;> (try rfl) <;> ring

  have hOneSub14 :
      HasDerivAt
        (fun y : ℝ => 1 - 14 * q8804_p b y)
        (28 * q8804_p b x) x := by
    simpa [sub_eq_add_neg] using h14.neg.const_add 1

  have hnum :
      HasDerivAt
        (fun y : ℝ =>
          q8804_p b y *
            (1 - q8804_p b y) *
            (1 - 14 * q8804_p b y))
        (-2 * q8804_p b x *
          (1 - 30 * q8804_p b x +
            42 * q8804_p b x ^ 2)) x := by
    have h := (hp.mul hOneSub).mul hOneSub14
    convert h using 1 <;> (try rfl)
    simp only [Pi.mul_apply]
    ring

  have hD4 :
      HasDerivAt
        (fun y : ℝ => q8804_D b y ^ 4)
        (4 * q8804_D b x ^ 3 *
          (-8 * q8804_p b x)) x := by
    have h := hD.pow 4
    convert h using 1 <;> (try rfl) <;> ring

  have hden :
      HasDerivAt
        (fun y : ℝ => 6 * q8804_D b y ^ 4)
        (6 *
          (4 * q8804_D b x ^ 3 *
            (-8 * q8804_p b x))) x := by
    simpa using hD4.const_mul 6

  have hdenne :
      6 * q8804_D b x ^ 4 ≠ 0 := by
    exact mul_ne_zero (by norm_num)
      (pow_ne_zero 4 hDne)

  first | exact hnum.div hden hdenne | (have hsimpa_aux := hnum.div hden hdenne; simp [q8804_c3, q8804_c3D] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hnum.div hden hdenne; simp [q8804_c3, q8804_c3D] at hsimpa_aux ⊢; exact hsimpa_aux) | simpa [q8804_c3, q8804_c3D] using hnum.div hden hdenne

private lemma q8804_shiftCoeffs_contDiff
    (b : ℝ) (hb : 0 < b) :
    ContDiff ℝ ⊤ (q8804_c1 b) ∧
    ContDiff ℝ ⊤ (q8804_c2 b) ∧
    ContDiff ℝ ⊤ (q8804_c3 b) := by
  have hp :
      ContDiff ℝ ⊤ (q8804_p b) := by
    unfold q8804_p
    fun_prop

  have hD :
      ContDiff ℝ ⊤ (q8804_D b) := by
    unfold q8804_D
    exact contDiff_const.add (contDiff_const.mul hp)

  have hDne :
      ∀ x : ℝ, q8804_D b x ≠ 0 :=
    fun x => (q8804_D_pos b hb x).ne'

  have hc1 :
      ContDiff ℝ ⊤ (q8804_c1 b) := by
    unfold q8804_c1
    exact hp.div hD hDne

  have hOneSub :
      ContDiff ℝ ⊤
        (fun x : ℝ => 1 - q8804_p b x) := by
    exact contDiff_const.sub hp

  have hnum2 :
      ContDiff ℝ ⊤
        (fun x : ℝ =>
          q8804_p b x * (1 - q8804_p b x)) := by
    exact hp.mul hOneSub

  have hrpow :
      ContDiff ℝ ⊤
        (fun x : ℝ =>
          Real.rpow (q8804_D b x) (5 / 2 : ℝ)) := by
    exact hD.rpow_const_of_ne
      (p := (5 / 2 : ℝ)) hDne

  have hden2 :
      ContDiff ℝ ⊤
        (fun x : ℝ =>
          2 * Real.rpow (q8804_D b x) (5 / 2 : ℝ)) := by
    exact contDiff_const.mul hrpow

  have hden2ne :
      ∀ x : ℝ,
        2 * Real.rpow (q8804_D b x) (5 / 2 : ℝ) ≠ 0 := by
    intro x
    exact mul_ne_zero (by norm_num)
      (Real.rpow_pos_of_pos
        (q8804_D_pos b hb x) (5 / 2 : ℝ)).ne'

  have hc2 :
      ContDiff ℝ ⊤ (q8804_c2 b) := by
    unfold q8804_c2
    exact hnum2.div hden2 hden2ne

  have h14 :
      ContDiff ℝ ⊤
        (fun x : ℝ => 14 * q8804_p b x) := by
    exact contDiff_const.mul hp

  have hOneSub14 :
      ContDiff ℝ ⊤
        (fun x : ℝ => 1 - 14 * q8804_p b x) := by
    exact contDiff_const.sub h14

  have hnum3 :
      ContDiff ℝ ⊤
        (fun x : ℝ =>
          q8804_p b x *
            (1 - q8804_p b x) *
            (1 - 14 * q8804_p b x)) := by
    exact (hp.mul hOneSub).mul hOneSub14

  have hD4 :
      ContDiff ℝ ⊤
        (fun x : ℝ => q8804_D b x ^ 4) := by
    exact hD.pow 4

  have hden3 :
      ContDiff ℝ ⊤
        (fun x : ℝ => 6 * q8804_D b x ^ 4) := by
    exact contDiff_const.mul hD4

  have hden3ne :
      ∀ x : ℝ, 6 * q8804_D b x ^ 4 ≠ 0 := by
    intro x
    exact mul_ne_zero (by norm_num)
      (pow_ne_zero 4 (hDne x))

  have hc3 :
      ContDiff ℝ ⊤ (q8804_c3 b) := by
    unfold q8804_c3
    exact hnum3.div hden3 hden3ne

  exact ⟨hc1, hc2, hc3⟩

private lemma q8804_fixedExponent_hasDerivAt
    (b : ℝ) (hb : 0 < b) (x : ℝ) :
    HasDerivAt (exponentPrefix b)
      (q8804_fixedSlope b x) x := by
  have hDpos : 0 < 1 + 4 * b := by
    nlinarith
  have hDne : 1 + 4 * b ≠ 0 := hDpos.ne'
  have hRne :
      Real.rpow (1 + 4 * b) (5 / 2 : ℝ) ≠ 0 :=
    (Real.rpow_pos_of_pos hDpos (5 / 2 : ℝ)).ne'

  have hx : HasDerivAt (fun y : ℝ => y) 1 x :=
    hasDerivAt_id x

  have hx2 :
      HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
    have h := hx.pow 2
    convert h using 1 <;> (try rfl) <;> ring

  have hx3 :
      HasDerivAt (fun y : ℝ => y ^ 3) (3 * x ^ 2) x := by
    have h := hx.pow 3
    convert h using 1 <;> (try rfl) <;> ring

  have h1 :
      HasDerivAt
        (fun y : ℝ => b * y / (1 + 4 * b))
        (b / (1 + 4 * b)) x := by
    simpa using
      ((hx.const_mul b).div_const (1 + 4 * b))

  have h2raw :=
    (hx2.const_mul (b * (1 - b))).div_const
      (2 * Real.rpow (1 + 4 * b) (5 / 2 : ℝ))

  have h2 :
      HasDerivAt
        (fun y : ℝ =>
          b * (1 - b) * y ^ 2 /
            (2 * Real.rpow (1 + 4 * b) (5 / 2 : ℝ)))
        (b * (1 - b) * x /
          Real.rpow (1 + 4 * b) (5 / 2 : ℝ)) x := by
    convert h2raw using 1 <;> (try rfl)
    field_simp [hRne]

  have h3raw :=
    (hx3.const_mul
      (b * (1 - b) * (1 - 14 * b))).div_const
      (6 * (1 + 4 * b) ^ 4)

  have h3 :
      HasDerivAt
        (fun y : ℝ =>
          b * (1 - b) * (1 - 14 * b) * y ^ 3 /
            (6 * (1 + 4 * b) ^ 4))
        (b * (1 - b) * (1 - 14 * b) * x ^ 2 /
          (2 * (1 + 4 * b) ^ 4)) x := by
    convert h3raw using 1 <;> (try rfl)
    field_simp [hDne]
    ring

  unfold exponentPrefix q8804_fixedSlope
  first | exact (h1.sub h2).add h3 | (have hsimpa_aux := (h1.sub h2).add h3; simp at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := (h1.sub h2).add h3; simp at hsimpa_aux ⊢; exact hsimpa_aux) | simpa using (h1.sub h2).add h3

private lemma q8804_fixedCubic_hasDerivAt
    (b : ℝ) (hb : 0 < b) (x : ℝ) :
    HasDerivAt
      (fun y : ℝ => cubicApprox b y)
      (cubicApprox b x * q8804_fixedSlope b x) x := by
  have hE := q8804_fixedExponent_hasDerivAt b hb x
  have hExp := hE.exp
  unfold cubicApprox
  have h := hExp.const_mul (leadingFactor b)
  convert h using 1 <;> (try rfl) <;> ring

private lemma q8804_shiftExponent_hasDerivAt
    (b : ℝ) (hb : 0 < b) (x : ℝ) :
    HasDerivAt
      (fun y : ℝ =>
        exponentPrefix (q8804_p b y) y)
      (q8804_shiftESlope b x) x := by
  have hc1 := q8804_c1_hasDerivAt b hb x
  have hc2 := q8804_c2_hasDerivAt b hb x
  have hc3 := q8804_c3_hasDerivAt b hb x

  have hx : HasDerivAt (fun y : ℝ => y) 1 x :=
    hasDerivAt_id x

  have hx2 :
      HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
    have h := hx.pow 2
    convert h using 1 <;> (try rfl) <;> ring

  have hx3 :
      HasDerivAt (fun y : ℝ => y ^ 3) (3 * x ^ 2) x := by
    have h := hx.pow 3
    convert h using 1 <;> (try rfl) <;> ring

  have h1 :
      HasDerivAt
        (fun y : ℝ => q8804_c1 b y * y)
        (q8804_c1D b x * x +
          q8804_c1 b x) x := by
    have h := hc1.mul hx
    convert h using 1 <;> (try rfl) <;> ring

  have h2 :
      HasDerivAt
        (fun y : ℝ => q8804_c2 b y * y ^ 2)
        (q8804_c2D b x * x ^ 2 +
          q8804_c2 b x * (2 * x)) x := by
    have h := hc2.mul hx2
    convert h using 1 <;> (try rfl) <;> ring

  have h3 :
      HasDerivAt
        (fun y : ℝ => q8804_c3 b y * y ^ 3)
        (q8804_c3D b x * x ^ 3 +
          q8804_c3 b x * (3 * x ^ 2)) x := by
    have h := hc3.mul hx3
    convert h using 1 <;> (try rfl) <;> ring

  have hsum := (h1.sub h2).add h3
  convert hsum using 1 <;> (try rfl)
  · funext y
    simp only [exponentPrefix, q8804_c1, q8804_c2, q8804_c3,
      q8804_D, Pi.add_apply, Pi.sub_apply]
    ring

private lemma q8804_shiftLeading_hasDerivAt
    (b : ℝ) (hb : 0 < b) (x : ℝ) :
    HasDerivAt
      (fun y : ℝ =>
        leadingFactor (q8804_p b y))
      (leadingFactor (q8804_p b x) *
        q8804_shiftLeadSlope b x) x := by
  have hD := q8804_D_hasDerivAt b x
  have hDpos := q8804_D_pos b hb x
  have hDne : q8804_D b x ≠ 0 := hDpos.ne'

  have hspos :
      0 < Real.sqrt (q8804_D b x) :=
    Real.sqrt_pos.2 hDpos

  have hsne :
      Real.sqrt (q8804_D b x) ≠ 0 :=
    hspos.ne'

  have hs1ne :
      1 + Real.sqrt (q8804_D b x) ≠ 0 := by
    linarith

  have hsqrt :
      HasDerivAt
        (fun y : ℝ =>
          Real.sqrt (q8804_D b y))
        ((1 / (2 * Real.sqrt (q8804_D b x))) *
          (-8 * q8804_p b x)) x := by
    have houter :
        HasDerivAt Real.sqrt
          (1 / (2 * Real.sqrt (q8804_D b x)))
          (q8804_D b x) :=
      Real.hasDerivAt_sqrt hDne
    exact houter.comp x hD

  have hden :
      HasDerivAt
        (fun y : ℝ =>
          1 + Real.sqrt (q8804_D b y))
        ((1 / (2 * Real.sqrt (q8804_D b x))) *
          (-8 * q8804_p b x)) x := by
    simpa using hsqrt.const_add 1

  have htwo :
      HasDerivAt (fun _ : ℝ => (2 : ℝ)) 0 x :=
    hasDerivAt_const x 2

  have hraw := htwo.div hden hs1ne

  unfold leadingFactor q8804_shiftLeadSlope
  convert hraw using 1 <;> (try rfl)
  simp only [q8804_D]
  field_simp [hsne, hs1ne]
  ring

private lemma q8804_shiftCubic_hasDerivAt
    (b : ℝ) (hb : 0 < b) (x : ℝ) :
    HasDerivAt
      (fun y : ℝ =>
        cubicApprox (q8804_p b y) y)
      (cubicApprox (q8804_p b x) x *
        q8804_shiftSlope b x) x := by
  have hlead := q8804_shiftLeading_hasDerivAt b hb x
  have hE := q8804_shiftExponent_hasDerivAt b hb x
  have hExp := hE.exp
  have h := hlead.mul hExp
  unfold cubicApprox q8804_shiftSlope
  convert h using 1 <;> (try rfl) <;> ring

private lemma q8804_num_hasDerivAt
    (b : ℝ) (hb : 0 < b) (x : ℝ) :
    HasDerivAt (q8804_num b)
      (q8804_numSlope b x) x := by
  have hp := q8804_p_hasDerivAt b x
  have hy := q8804_shiftCubic_hasDerivAt b hb x
  have hprod := hp.mul hy
  have hprod' :
      HasDerivAt
        (fun y : ℝ =>
          q8804_p b y *
            cubicApprox (q8804_p b y) y)
        (q8804_numSlope b x) x := by
    unfold q8804_numSlope
    convert hprod using 1 <;> (try rfl) <;> ring
  unfold q8804_num
  simpa using hprod'.const_add 1

private lemma q8804_den_hasDerivAt
    (b : ℝ) (hb : 0 < b) (x : ℝ) :
    HasDerivAt (q8804_den b)
      (q8804_denSlope b x) x := by
  have hu := q8804_u_hasDerivAt b x
  have hp := q8804_p_hasDerivAt b x
  have hy := q8804_shiftCubic_hasDerivAt b hb x
  have hprod := hp.mul hy
  have hprod' :
      HasDerivAt
        (fun y : ℝ =>
          q8804_p b y *
            cubicApprox (q8804_p b y) y)
        (q8804_numSlope b x) x := by
    unfold q8804_numSlope
    convert hprod using 1 <;> (try rfl) <;> ring
  unfold q8804_den q8804_denSlope
  first | exact (hu.const_add 1).add hprod' | (have hsimpa_aux := (hu.const_add 1).add hprod'; simp at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := (hu.const_add 1).add hprod'; simp at hsimpa_aux ⊢; exact hsimpa_aux) | simpa using (hu.const_add 1).add hprod'

private lemma q8804_den_pos
    (b : ℝ) (hb : 0 < b) (x : ℝ) :
    0 < q8804_den b x := by
  have hu : 0 < q8804_u b x := by
    unfold q8804_u
    exact mul_pos hb (Real.exp_pos _)
  have hp : 0 < q8804_p b x :=
    q8804_p_pos b hb x
  have hy :
      0 < cubicApprox (q8804_p b x) x :=
    q8804_cubicApprox_pos _ _
  unfold q8804_den
  nlinarith [mul_pos hp hy]

private lemma q8804_map_hasDerivAt
    (b : ℝ) (hb : 0 < b) (x : ℝ) :
    HasDerivAt
      (fun y : ℝ =>
        twoStepMap
          (q8804_u b y)
          (q8804_p b y)
          (cubicApprox (q8804_p b y) y))
      (q8804_mapSlope b x) x := by
  have hn := q8804_num_hasDerivAt b hb x
  have hd := q8804_den_hasDerivAt b hb x
  have hdne : q8804_den b x ≠ 0 :=
    (q8804_den_pos b hb x).ne'
  unfold twoStepMap q8804_mapSlope
  first | exact hn.div hd hdne | (have hsimpa_aux := hn.div hd hdne; simp at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hn.div hd hdne; simp at hsimpa_aux ⊢; exact hsimpa_aux) | simpa using hn.div hd hdne

private lemma q8804_residual_hasDerivAt
    (b : ℝ) (hb : 0 < b) (x : ℝ) :
    HasDerivAt
      (fun y : ℝ => cubicTwoStepResidual b y)
      (q8804_g1 b x) x := by
  have hf := q8804_fixedCubic_hasDerivAt b hb x
  have hm := q8804_map_hasDerivAt b hb x
  simp only [q8804_g1, cubicTwoStepResidual]
  exact hf.sub hm

private lemma q8804_fixedSlope_zero (b : ℝ) :
    q8804_fixedSlope b 0 = b / (1 + 4 * b) := by
  simp [q8804_fixedSlope]

private lemma q8804_fixedSlope_hasDerivAt_zero
    (b : ℝ) (hb : 0 < b) :
    HasDerivAt
      (q8804_fixedSlope b)
      (-(b * (1 - b) /
        Real.rpow (1 + 4 * b) (5 / 2 : ℝ))) 0 := by
  have hDpos : 0 < 1 + 4 * b := by
    nlinarith
  have hDne : 1 + 4 * b ≠ 0 := hDpos.ne'
  have hRne :
      Real.rpow (1 + 4 * b) (5 / 2 : ℝ) ≠ 0 :=
    (Real.rpow_pos_of_pos hDpos (5 / 2 : ℝ)).ne'

  have hx : HasDerivAt (fun x : ℝ => x) 1 0 :=
    hasDerivAt_id 0

  have hx2 :
      HasDerivAt (fun x : ℝ => x ^ 2) 0 0 := by
    first | exact hx.pow 2 | (have hsimpa_aux := hx.pow 2; simp at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hx.pow 2; simp at hsimpa_aux ⊢; exact hsimpa_aux) | simpa using hx.pow 2

  have hconst :
      HasDerivAt
        (fun _ : ℝ => b / (1 + 4 * b))
        0 0 :=
    hasDerivAt_const 0 _

  have hlin :
      HasDerivAt
        (fun x : ℝ =>
          b * (1 - b) * x /
            Real.rpow (1 + 4 * b) (5 / 2 : ℝ))
        (b * (1 - b) /
          Real.rpow (1 + 4 * b) (5 / 2 : ℝ)) 0 := by
    simpa using
      ((hx.const_mul (b * (1 - b))).div_const
        (Real.rpow (1 + 4 * b) (5 / 2 : ℝ)))

  have hquad :
      HasDerivAt
        (fun x : ℝ =>
          b * (1 - b) * (1 - 14 * b) * x ^ 2 /
            (2 * (1 + 4 * b) ^ 4))
        0 0 := by
    simpa using
      ((hx2.const_mul
        (b * (1 - b) * (1 - 14 * b))).div_const
          (2 * (1 + 4 * b) ^ 4))

  unfold q8804_fixedSlope
  convert (hconst.sub hlin).add hquad using 1 <;> (try rfl)
  field_simp [hDne, hRne]
  ring

private lemma q8804_shiftESlope_zero (b : ℝ) :
    q8804_shiftESlope b 0 =
      b / (1 + 4 * b) := by
  simp [q8804_shiftESlope, q8804_c1,
    q8804_p, q8804_D]

private lemma q8804_shiftESlope_hasDerivAt_zero
    (b : ℝ) (hb : 0 < b) :
    HasDerivAt
      (q8804_shiftESlope b)
      (-4 * b / (1 + 4 * b) ^ 2 -
        b * (1 - b) /
          Real.rpow (1 + 4 * b) (5 / 2 : ℝ)) 0 := by
  rcases q8804_shiftCoeffs_contDiff b hb with
    ⟨hc1S, hc2S, hc3S⟩

  have hc1D_eq :
      deriv (q8804_c1 b) = q8804_c1D b := by
    funext x
    exact (q8804_c1_hasDerivAt b hb x).deriv

  have hc2D_eq :
      deriv (q8804_c2 b) = q8804_c2D b := by
    funext x
    exact (q8804_c2_hasDerivAt b hb x).deriv

  have hc3D_eq :
      deriv (q8804_c3 b) = q8804_c3D b := by
    funext x
    exact (q8804_c3_hasDerivAt b hb x).deriv

  have hc1C2 : ContDiff ℝ 2 (q8804_c1 b) :=
    hc1S.of_le (by simp)
  have hc2C2 : ContDiff ℝ 2 (q8804_c2 b) :=
    hc2S.of_le (by simp)
  have hc3C2 : ContDiff ℝ 2 (q8804_c3 b) :=
    hc3S.of_le (by simp)

  have hc1DDiff : Differentiable ℝ (q8804_c1D b) := by
    rw [← hc1D_eq]
    exact hc1C2.differentiable_deriv_two
  have hc2DDiff : Differentiable ℝ (q8804_c2D b) := by
    rw [← hc2D_eq]
    exact hc2C2.differentiable_deriv_two
  have hc3DDiff : Differentiable ℝ (q8804_c3D b) := by
    rw [← hc3D_eq]
    exact hc3C2.differentiable_deriv_two

  have hc1d0 :
      HasDerivAt
        (q8804_c1D b)
        (deriv (q8804_c1D b) 0) 0 :=
    hc1DDiff.differentiableAt.hasDerivAt
  have hc2d0 :
      HasDerivAt
        (q8804_c2D b)
        (deriv (q8804_c2D b) 0) 0 :=
    hc2DDiff.differentiableAt.hasDerivAt
  have hc3d0 :
      HasDerivAt
        (q8804_c3D b)
        (deriv (q8804_c3D b) 0) 0 :=
    hc3DDiff.differentiableAt.hasDerivAt

  have hc1 := q8804_c1_hasDerivAt b hb 0
  have hc2 := q8804_c2_hasDerivAt b hb 0
  have hc3 := q8804_c3_hasDerivAt b hb 0

  have hx : HasDerivAt (fun x : ℝ => x) 1 0 :=
    hasDerivAt_id 0
  have hx2 :
      HasDerivAt (fun x : ℝ => x ^ 2) 0 0 := by
    first | exact hx.pow 2 | (have hsimpa_aux := hx.pow 2; simp at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hx.pow 2; simp at hsimpa_aux ⊢; exact hsimpa_aux) | simpa using hx.pow 2
  have hx3 :
      HasDerivAt (fun x : ℝ => x ^ 3) 0 0 := by
    first | exact hx.pow 3 | (have hsimpa_aux := hx.pow 3; simp at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hx.pow 3; simp at hsimpa_aux ⊢; exact hsimpa_aux) | simpa using hx.pow 3

  have h2x :
      HasDerivAt (fun x : ℝ => 2 * x) 2 0 := by
    convert hx.const_mul 2 using 1 <;> (try rfl) <;> norm_num <;> ring
  have h3x2 :
      HasDerivAt (fun x : ℝ => 3 * x ^ 2) 0 0 := by
    convert hx2.const_mul 3 using 1 <;> (try rfl) <;> norm_num <;> ring

  have hA :
      HasDerivAt
        (fun x : ℝ => q8804_c1D b x * x)
        (q8804_c1D b 0) 0 := by
    have h := hc1d0.mul hx
    convert h using 1 <;> (try rfl) <;> norm_num <;> ring

  have hB :
      HasDerivAt
        (fun x : ℝ => q8804_c1 b x)
        (q8804_c1D b 0) 0 :=
    hc1

  have hC :
      HasDerivAt
        (fun x : ℝ => q8804_c2D b x * x ^ 2)
        0 0 := by
    have h := hc2d0.mul hx2
    convert h using 1 <;> (try rfl) <;> norm_num <;> ring

  have hD :
      HasDerivAt
        (fun x : ℝ => q8804_c2 b x * (2 * x))
        (2 * q8804_c2 b 0) 0 := by
    have h := hc2.mul h2x
    convert h using 1 <;> (try rfl) <;> norm_num <;> ring

  have hE :
      HasDerivAt
        (fun x : ℝ => q8804_c3D b x * x ^ 3)
        0 0 := by
    have h := hc3d0.mul hx3
    convert h using 1 <;> (try rfl) <;> norm_num <;> ring

  have hF :
      HasDerivAt
        (fun x : ℝ => q8804_c3 b x * (3 * x ^ 2))
        0 0 := by
    have h := hc3.mul h3x2
    convert h using 1 <;> (try rfl) <;> norm_num <;> ring

  have hraw :=
    ((hA.add hB).sub (hC.add hD)).add (hE.add hF)

  have hsimple :
      HasDerivAt
        (q8804_shiftESlope b)
        (2 * q8804_c1D b 0 -
          2 * q8804_c2 b 0) 0 := by
    unfold q8804_shiftESlope
    convert hraw using 1 <;> (try rfl)
    all_goals first
      | (funext x; simp only [Pi.add_apply, Pi.sub_apply]; ring)
      | ring

  have hDpos : 0 < 1 + 4 * b := by
    nlinarith
  have hDne : 1 + 4 * b ≠ 0 := hDpos.ne'
  have hRne :
      Real.rpow (1 + 4 * b) (5 / 2 : ℝ) ≠ 0 :=
    (Real.rpow_pos_of_pos hDpos (5 / 2 : ℝ)).ne'

  have hcoef :
      2 * q8804_c1D b 0 -
          2 * q8804_c2 b 0 =
        -4 * b / (1 + 4 * b) ^ 2 -
          b * (1 - b) /
            Real.rpow (1 + 4 * b) (5 / 2 : ℝ) := by
    simp [q8804_c1D, q8804_c2, q8804_p, q8804_D]
    field_simp [hDne, hRne]
    ring

  rw [← hcoef]
  exact hsimple



private lemma cubicTwoStepResidual_d2_zero
    (b : ℝ) (hb : 0 ≤ b) :
    iteratedDeriv 2
      (fun x : ℝ => cubicTwoStepResidual b x) 0 = 0 := by
  by_cases hb0 : b = 0
  · subst b
    have hzero :
        (fun x : ℝ => cubicTwoStepResidual 0 x) =
          (fun _ : ℝ => (0 : ℝ)) := by
      funext x
      simp [cubicTwoStepResidual, twoStepMap,
        cubicApprox, exponentPrefix, leadingFactor]
      <;> norm_num
    rw [hzero]
    have hz1 :
        deriv (fun _ : ℝ => (0 : ℝ)) =
          (fun _ : ℝ => (0 : ℝ)) := by
      funext x
      exact (hasDerivAt_const x (0 : ℝ)).deriv
    rw [show (2 : ℕ) = 1 + 1 by norm_num,
      iteratedDeriv_succ, iteratedDeriv_one, hz1]
    exact (hasDerivAt_const 0 (0 : ℝ)).deriv

  · have hbpos : 0 < b := by
      exact lt_of_le_of_ne hb (Ne.symm hb0)

    let s : ℝ := Real.sqrt (1 + 4 * b)

    have hDpos : 0 < 1 + 4 * b := by
      nlinarith
    have hDne : 1 + 4 * b ≠ 0 :=
      hDpos.ne'
    have hspos : 0 < s := by
      dsimp [s]
      exact Real.sqrt_pos.2 hDpos
    have hsne : s ≠ 0 :=
      hspos.ne'
    have hs1ne : 1 + s ≠ 0 := by
      linarith
    have hsquare : s ^ 2 = 1 + 4 * b := by
      dsimp [s]
      exact Real.sq_sqrt hDpos.le
    have hs21 : s ^ 2 - 1 ≠ 0 := by
      nlinarith [hsquare]
    have hBpar : b = (s ^ 2 - 1) / 4 := by
      linarith [hsquare]

    let A : ℝ :=
      b / (1 + 4 * b)

    let B : ℝ :=
      b * (1 - b) /
        Real.rpow (1 + 4 * b) (5 / 2 : ℝ)

    let KL : ℝ :=
      -8 * b / (s * (1 + s)) +
        16 * b ^ 2 * (1 + 2 * s) /
          (s ^ 3 * (1 + s) ^ 2)

    let K : ℝ :=
      4 * b / (s * (1 + s)) + A

    let Kp : ℝ :=
      KL - 4 * b / (1 + 4 * b) ^ 2 - B

    let N0 : ℝ :=
      1 + b * leadingFactor b

    let D0 : ℝ :=
      1 + b + b * leadingFactor b

    let N1 : ℝ :=
      b * leadingFactor b * (K - 2)

    let D1 : ℝ :=
      -b + N1

    let N2 : ℝ :=
      b * leadingFactor b *
        ((K - 2) ^ 2 + Kp)

    let D2 : ℝ :=
      b + N2

    let H0 : ℝ :=
      N1 * D0 - N0 * D1

    let H1 : ℝ :=
      N2 * D0 - N0 * D2

    let M2 : ℝ :=
      (H1 * D0 ^ 2 -
          H0 * (2 * D0 * D1)) /
        (D0 ^ 2) ^ 2

    let C2 : ℝ :=
      leadingFactor b * (A ^ 2 - B)

    have hderiv :
        deriv (fun x : ℝ => cubicTwoStepResidual b x) =
          q8804_g1 b := by
      funext x
      exact (q8804_residual_hasDerivAt b hbpos x).deriv

    have hFixedSlope0 :
        q8804_fixedSlope b 0 = A := by
      dsimp [A]
      exact q8804_fixedSlope_zero b

    have hFixedSlopeD :
        HasDerivAt (q8804_fixedSlope b) (-B) 0 := by
      dsimp [B]
      exact q8804_fixedSlope_hasDerivAt_zero b hbpos

    have hES0 :
        q8804_shiftESlope b 0 = A := by
      dsimp [A]
      exact q8804_shiftESlope_zero b

    have hp0 :
        HasDerivAt (q8804_p b) (-2 * b) 0 := by
      simpa [q8804_p] using
        q8804_p_hasDerivAt b 0

    have hu0 :
        HasDerivAt (q8804_u b) (-b) 0 := by
      simpa [q8804_u] using
        q8804_u_hasDerivAt b 0

    have hD0curve :
        HasDerivAt (q8804_D b) (-8 * b) 0 := by
      simpa [q8804_p] using
        q8804_D_hasDerivAt b 0

    have hsqrt0 :
        HasDerivAt
          (fun x : ℝ =>
            Real.sqrt (q8804_D b x))
          ((1 / (2 * s)) * (-8 * b)) 0 := by
      have houter :
          HasDerivAt Real.sqrt
            (1 / (2 * s))
            (q8804_D b 0) := by
        have hD0ne :
            q8804_D b 0 ≠ 0 := by
          simpa [q8804_D, q8804_p] using hDne
        have h :=
          Real.hasDerivAt_sqrt hD0ne
        simpa [s, q8804_D, q8804_p] using h
      exact houter.comp 0 hD0curve

    have hleadDen0 :
        HasDerivAt
          (fun x : ℝ =>
            Real.sqrt (q8804_D b x) *
              (1 + Real.sqrt (q8804_D b x)))
          (((1 / (2 * s)) * (-8 * b)) * (1 + s) +
            s * ((1 / (2 * s)) * (-8 * b))) 0 := by
      have h :=
        hsqrt0.mul (hsqrt0.const_add 1)
      first | exact h | (have hsimpa_aux := h; simp [s, q8804_D, q8804_p] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := h; simp [s, q8804_D, q8804_p] at hsimpa_aux ⊢; exact hsimpa_aux) | simpa [s, q8804_D, q8804_p] using h

    have hleadDen0ne :
        s * (1 + s) ≠ 0 :=
      mul_ne_zero hsne hs1ne

    have hleadNum0 :
        HasDerivAt
          (fun x : ℝ => 4 * q8804_p b x)
          (-8 * b) 0 := by
      convert hp0.const_mul 4 using 1 <;> (try rfl) <;> ring

    have hLeadD :
        HasDerivAt
          (q8804_shiftLeadSlope b)
          KL 0 := by
      have hD00 :
          q8804_D b 0 = 1 + 4 * b := by
        simp [q8804_D, q8804_p]
      have hleadDen0ne' :
          Real.sqrt (q8804_D b 0) *
            (1 + Real.sqrt (q8804_D b 0)) ≠ 0 := by
        rw [hD00]
        exact hleadDen0ne
      have hraw :=
        hleadNum0.div hleadDen0 hleadDen0ne'
      unfold q8804_shiftLeadSlope
      dsimp [KL]
      convert hraw using 1 <;> (try rfl)
      all_goals first
        | (funext x; simp [q8804_D])
        | (simp [q8804_D, q8804_p, s]
           field_simp [hsne, hs1ne]
           ring)

    have hLead0 :
        q8804_shiftLeadSlope b 0 =
          4 * b / (s * (1 + s)) := by
      simp [q8804_shiftLeadSlope, q8804_p,
        q8804_D, s]

    have hESD :
        HasDerivAt
          (q8804_shiftESlope b)
          (-4 * b / (1 + 4 * b) ^ 2 - B) 0 := by
      dsimp [B]
      exact q8804_shiftESlope_hasDerivAt_zero b hbpos

    have hShiftSlope0 :
        q8804_shiftSlope b 0 = K := by
      simp [q8804_shiftSlope, hLead0, hES0, K]

    have hShiftSlopeD :
        HasDerivAt (q8804_shiftSlope b) Kp 0 := by
      unfold q8804_shiftSlope
      have h := hLeadD.add hESD
      dsimp [Kp]
      convert h using 1 <;> (try rfl) <;> ring

    have hCfixed :
        HasDerivAt
          (fun x : ℝ => cubicApprox b x)
          (leadingFactor b * A) 0 := by
      have h := q8804_fixedCubic_hasDerivAt b hbpos 0
      simpa [q8802_cubicApprox_at_zero,
        hFixedSlope0] using h

    have hCshift :
        HasDerivAt
          (fun x : ℝ =>
            cubicApprox (q8804_p b x) x)
          (leadingFactor b * K) 0 := by
      have h := q8804_shiftCubic_hasDerivAt b hbpos 0
      simpa [q8804_p, q8802_cubicApprox_at_zero,
        hShiftSlope0] using h

    have hFixedProduct :
        HasDerivAt
          (fun x : ℝ =>
            cubicApprox b x * q8804_fixedSlope b x)
          C2 0 := by
      have h := hCfixed.mul hFixedSlopeD
      dsimp [C2]
      convert h using 1 <;> (try rfl) <;> ring_nf <;> simp [hFixedSlope0, q8802_cubicApprox_at_zero] <;> ring

    have hPY :
        HasDerivAt
          (fun x : ℝ =>
            q8804_p b x *
              cubicApprox (q8804_p b x) x)
          N1 0 := by
      have h := hp0.mul hCshift
      dsimp [N1]
      convert h using 1 <;> (try rfl) <;> ring_nf <;> simp [q8804_p, q8802_cubicApprox_at_zero] <;> ring

    have hShiftFactor :
        HasDerivAt
          (fun x : ℝ => -2 + q8804_shiftSlope b x)
          Kp 0 := by
      simpa using hShiftSlopeD.const_add (-2)

    have hNumSlopeD :
        HasDerivAt (q8804_numSlope b)
          N2 0 := by
      have h := hPY.mul hShiftFactor
      unfold q8804_numSlope
      dsimp [N2, N1]
      convert h using 1 <;> (try rfl) <;> ring_nf <;> simp [q8804_p, q8802_cubicApprox_at_zero, hShiftSlope0] <;> ring

    have hNumSlope0 :
        q8804_numSlope b 0 = N1 := by
      unfold q8804_numSlope
      rw [hShiftSlope0]
      dsimp [N1]
      ring_nf
      simp [q8804_p, q8802_cubicApprox_at_zero]
      ring

    have hDenSlopeD :
        HasDerivAt (q8804_denSlope b)
          D2 0 := by
      have h := hu0.neg.add hNumSlopeD
      unfold q8804_denSlope
      dsimp [D2]
      convert h using 1 <;> (try rfl) <;> ring

    have hDenSlope0 :
        q8804_denSlope b 0 = D1 := by
      unfold q8804_denSlope
      rw [hNumSlope0]
      dsimp [D1]
      simp [q8804_u]

    have hNum0val :
        q8804_num b 0 = N0 := by
      unfold q8804_num
      dsimp [N0]
      simp [q8804_p, q8802_cubicApprox_at_zero]

    have hDen0val :
        q8804_den b 0 = D0 := by
      unfold q8804_den
      dsimp [D0]
      simp [q8804_u, q8804_p,
        q8802_cubicApprox_at_zero]

    have hNum0 :
        HasDerivAt (q8804_num b) N1 0 := by
      have h := q8804_num_hasDerivAt b hbpos 0
      rw [hNumSlope0] at h
      exact h

    have hDen0 :
        HasDerivAt (q8804_den b) D1 0 := by
      have h := q8804_den_hasDerivAt b hbpos 0
      rw [hDenSlope0] at h
      exact h

    have hD0pos : 0 < D0 := by
      dsimp [D0]
      have hlf :
          0 < leadingFactor b :=
        q8802_leadingFactor_pos b
      nlinarith [mul_pos hbpos hlf]

    have hD0ne : D0 ≠ 0 :=
      hD0pos.ne'

    have hMapNum0 :
        q8804_numSlope b 0 * q8804_den b 0 -
            q8804_num b 0 * q8804_denSlope b 0 =
          H0 := by
      rw [hNumSlope0, hDen0val,
        hNum0val, hDenSlope0]

    have hMapNumD :
        HasDerivAt
          (fun x : ℝ =>
            q8804_numSlope b x * q8804_den b x -
              q8804_num b x * q8804_denSlope b x)
          H1 0 := by
      have h :=
        (hNumSlopeD.mul hDen0).sub
          (hNum0.mul hDenSlopeD)
      dsimp [H1]
      convert h using 1 <;> (try rfl) <;> ring_nf <;> simp [hNumSlope0, hDen0val, hNum0val, hDenSlope0] <;> ring

    have hMapDenD :
        HasDerivAt
          (fun x : ℝ => q8804_den b x ^ 2)
          (2 * D0 * D1) 0 := by
      have h := hDen0.pow 2
      first | exact h | (have hsimpa_aux := h; simp [hDen0val] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := h; simp [hDen0val] at hsimpa_aux ⊢; exact hsimpa_aux) | simpa [hDen0val] using h

    have hMapDen0 :
        q8804_den b 0 ^ 2 = D0 ^ 2 := by
      rw [hDen0val]

    have hMapDen0ne :
        q8804_den b 0 ^ 2 ≠ 0 := by
      rw [hMapDen0]
      exact pow_ne_zero 2 hD0ne

    have hMapSlopeD :
        HasDerivAt (q8804_mapSlope b)
          M2 0 := by
      have hraw :=
        hMapNumD.div hMapDenD hMapDen0ne
      unfold q8804_mapSlope
      dsimp [M2]
      first | exact hraw | (have hsimpa_aux := hraw; simp [hMapNum0, hMapDen0] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hraw; simp [hMapNum0, hMapDen0] at hsimpa_aux ⊢; exact hsimpa_aux) | simpa [hMapNum0, hMapDen0] using hraw

    have hG1 :
        HasDerivAt (q8804_g1 b)
          (C2 - M2) 0 := by
      unfold q8804_g1
      exact hFixedProduct.sub hMapSlopeD

    have hN0 :
        N0 = (1 + s) / 2 := by
      dsimp [N0]
      unfold leadingFactor
      simp only
        [show Real.sqrt (1 + 4 * b) = s from rfl]
      rw [hBpar]
      field_simp [hs1ne]
      ring

    have hD0 :
        D0 = (1 + s) ^ 2 / 4 := by
      dsimp [D0]
      unfold leadingFactor
      simp only
        [show Real.sqrt (1 + 4 * b) = s from rfl]
      rw [hBpar]
      field_simp [hs1ne]
      ring

    have hval :
        C2 - M2 = 0 := by
      dsimp only [C2, M2, H0, H1]
      rw [hN0, hD0]
      dsimp [D2, N2, D1, N1, Kp, K, KL, A, B]
      have h5 :
          Real.rpow (1 + 4 * b) (5 / 2 : ℝ) =
            s ^ 5 := by
        simpa [s] using
          q8769_rpow_five_halves_eq_sqrt_pow_five b hbpos
      have hs5 : (s ^ 2 : ℝ) ^ (5 / 2 : ℝ) = s ^ 5 := by
        rw [show (s ^ 2 : ℝ) ^ (5 / 2 : ℝ) = Real.rpow (s ^ 2) (5 / 2) by rfl]
        rw [show Real.rpow (s ^ 2) (5 / 2) = Real.rpow (1 + 4 * b) (5 / 2) by
          rw [hsquare]]
        rw [h5]
      unfold leadingFactor
      rw [show Real.sqrt (1 + 4 * b) = s by rfl]
      rw [hBpar]
      field_simp [hsne, hs1ne, hs21]
      ring_nf
      rw [hs5]
      ring

    have hG10 :
        HasDerivAt (q8804_g1 b) 0 0 := by
      rw [hval] at hG1
      exact hG1

    rw [show (2 : ℕ) = 1 + 1 by norm_num,
      iteratedDeriv_succ, iteratedDeriv_one, hderiv]
    exact hG10.deriv


/-! ### Q8690 Lemma 20: uniform fourth derivative bound -/

/-- Positivity of the explicit cubic candidate. -/
private lemma q8772_cubicApprox_pos (a x : ℝ) :
    0 < cubicApprox a x := by
  have hlead : 0 < leadingFactor a := by
    unfold leadingFactor
    have hs : 0 ≤ Real.sqrt (1 + 4 * a) :=
      Real.sqrt_nonneg _
    have hd : 0 < 1 + Real.sqrt (1 + 4 * a) := by
      linarith
    exact div_pos (by norm_num) hd
  unfold cubicApprox
  exact mul_pos hlead (Real.exp_pos _)

/-- Joint smoothness of `cubicApprox (p z) (q z)` when the parameter
curve `p` is everywhere nonnegative. -/
private lemma q8772_cubicApprox_pair_contDiff
    {p q : ℝ × ℝ → ℝ}
    (hp : ContDiff ℝ ⊤ p)
    (hq : ContDiff ℝ ⊤ q)
    (hp_nonneg : ∀ z, 0 ≤ p z) :
    ContDiff ℝ ⊤ (fun z => cubicApprox (p z) (q z)) := by
  have h4p :
      ContDiff ℝ ⊤ (fun z => 4 * p z) := by
    exact contDiff_const.mul hp

  have hbase :
      ContDiff ℝ ⊤ (fun z => 1 + 4 * p z) := by
    exact contDiff_const.add h4p

  have hbase_pos :
      ∀ z, 0 < 1 + 4 * p z := by
    intro z
    nlinarith [hp_nonneg z]

  have hbase_ne :
      ∀ z, 1 + 4 * p z ≠ 0 :=
    fun z => (hbase_pos z).ne'

  have hsqrt :
      ContDiff ℝ ⊤
        (fun z => Real.sqrt (1 + 4 * p z)) := by
    exact hbase.sqrt hbase_ne

  have hleadDen :
      ContDiff ℝ ⊤
        (fun z => 1 + Real.sqrt (1 + 4 * p z)) := by
    exact contDiff_const.add hsqrt

  have hleadDen_ne :
      ∀ z, 1 + Real.sqrt (1 + 4 * p z) ≠ 0 := by
    intro z
    have hs : 0 ≤ Real.sqrt (1 + 4 * p z) :=
      Real.sqrt_nonneg _
    exact ne_of_gt (by linarith)

  have hleading :
      ContDiff ℝ ⊤ (fun z => leadingFactor (p z)) := by
    unfold leadingFactor
    exact contDiff_const.div hleadDen hleadDen_ne

  have h1mp :
      ContDiff ℝ ⊤ (fun z => 1 - p z) := by
    exact contDiff_const.sub hp

  have hq2 :
      ContDiff ℝ ⊤ (fun z => q z ^ 2) := by
    exact hq.pow 2

  have hq3 :
      ContDiff ℝ ⊤ (fun z => q z ^ 3) := by
    exact hq.pow 3

  have hterm1 :
      ContDiff ℝ ⊤
        (fun z => p z * q z / (1 + 4 * p z)) := by
    exact (hp.mul hq).div hbase hbase_ne

  have hrpow :
      ContDiff ℝ ⊤
        (fun z =>
          Real.rpow (1 + 4 * p z) (5 / 2 : ℝ)) := by
    exact hbase.rpow_const_of_ne
      (p := (5 / 2 : ℝ)) hbase_ne

  have hrpow_ne :
      ∀ z,
        Real.rpow (1 + 4 * p z) (5 / 2 : ℝ) ≠ 0 := by
    intro z
    exact
      (Real.rpow_pos_of_pos (hbase_pos z) (5 / 2 : ℝ)).ne'

  have hnum2 :
      ContDiff ℝ ⊤
        (fun z => p z * (1 - p z) * q z ^ 2) := by
    exact (hp.mul h1mp).mul hq2

  have hden2 :
      ContDiff ℝ ⊤
        (fun z =>
          2 * Real.rpow (1 + 4 * p z) (5 / 2 : ℝ)) := by
    exact contDiff_const.mul hrpow

  have hden2_ne :
      ∀ z,
        2 * Real.rpow (1 + 4 * p z) (5 / 2 : ℝ) ≠ 0 := by
    intro z
    exact mul_ne_zero (by norm_num) (hrpow_ne z)

  have hterm2 :
      ContDiff ℝ ⊤
        (fun z =>
          p z * (1 - p z) * q z ^ 2 /
            (2 * Real.rpow (1 + 4 * p z) (5 / 2 : ℝ))) := by
    exact hnum2.div hden2 hden2_ne

  have h14p :
      ContDiff ℝ ⊤ (fun z => 14 * p z) := by
    exact contDiff_const.mul hp

  have h1m14p :
      ContDiff ℝ ⊤ (fun z => 1 - 14 * p z) := by
    exact contDiff_const.sub h14p

  have hnum3 :
      ContDiff ℝ ⊤
        (fun z =>
          p z * (1 - p z) * (1 - 14 * p z) * q z ^ 3) := by
    exact ((hp.mul h1mp).mul h1m14p).mul hq3

  have hbase4 :
      ContDiff ℝ ⊤
        (fun z => (1 + 4 * p z) ^ 4) := by
    exact hbase.pow 4

  have hden3 :
      ContDiff ℝ ⊤
        (fun z => 6 * (1 + 4 * p z) ^ 4) := by
    exact contDiff_const.mul hbase4

  have hden3_ne :
      ∀ z, 6 * (1 + 4 * p z) ^ 4 ≠ 0 := by
    intro z
    exact mul_ne_zero (by norm_num)
      (pow_ne_zero 4 (hbase_ne z))

  have hterm3 :
      ContDiff ℝ ⊤
        (fun z =>
          p z * (1 - p z) * (1 - 14 * p z) * q z ^ 3 /
            (6 * (1 + 4 * p z) ^ 4)) := by
    exact hnum3.div hden3 hden3_ne

  have hexponent :
      ContDiff ℝ ⊤
        (fun z => exponentPrefix (p z) (q z)) := by
    unfold exponentPrefix
    exact (hterm1.sub hterm2).add hterm3

  unfold cubicApprox
  exact hleading.mul hexponent.exp

/-- The square-parameterized two-step residual is globally smooth jointly
in the square root parameter and x. -/
private lemma q8772_cubicTwoStepResidual_sq_contDiff :
    ContDiff ℝ ⊤
      (fun z : ℝ × ℝ =>
        cubicTwoStepResidual (z.1 ^ 2) z.2) := by
  have hs2 :
      ContDiff ℝ ⊤
        (fun z : ℝ × ℝ => z.1 ^ 2) := by
    fun_prop

  have hx :
      ContDiff ℝ ⊤
        (fun z : ℝ × ℝ => z.2) := by
    fun_prop

  have hexp1 :
      ContDiff ℝ ⊤
        (fun z : ℝ × ℝ => Real.exp (-z.2)) := by
    fun_prop

  have hexp2 :
      ContDiff ℝ ⊤
        (fun z : ℝ × ℝ =>
          Real.exp (-(2 : ℝ) * z.2)) := by
    fun_prop

  have hp1 :
      ContDiff ℝ ⊤
        (fun z : ℝ × ℝ =>
          z.1 ^ 2 * Real.exp (-z.2)) := by
    exact hs2.mul hexp1

  have hp2 :
      ContDiff ℝ ⊤
        (fun z : ℝ × ℝ =>
          z.1 ^ 2 * Real.exp (-(2 : ℝ) * z.2)) := by
    exact hs2.mul hexp2

  have hs2_nonneg :
      ∀ z : ℝ × ℝ, 0 ≤ z.1 ^ 2 := by
    intro z
    exact sq_nonneg _

  have hp1_nonneg :
      ∀ z : ℝ × ℝ,
        0 ≤ z.1 ^ 2 * Real.exp (-z.2) := by
    intro z
    exact mul_nonneg (sq_nonneg _) (Real.exp_pos _).le

  have hp2_nonneg :
      ∀ z : ℝ × ℝ,
        0 ≤ z.1 ^ 2 * Real.exp (-(2 : ℝ) * z.2) := by
    intro z
    exact mul_nonneg (sq_nonneg _) (Real.exp_pos _).le

  have hfixed :
      ContDiff ℝ ⊤
        (fun z : ℝ × ℝ =>
          cubicApprox (z.1 ^ 2) z.2) := by
    exact q8772_cubicApprox_pair_contDiff
      hs2 hx hs2_nonneg

  have hshifted :
      ContDiff ℝ ⊤
        (fun z : ℝ × ℝ =>
          cubicApprox
            (z.1 ^ 2 * Real.exp (-(2 : ℝ) * z.2))
            z.2) := by
    exact q8772_cubicApprox_pair_contDiff
      hp2 hx hp2_nonneg

  have hvy :
      ContDiff ℝ ⊤
        (fun z : ℝ × ℝ =>
          (z.1 ^ 2 * Real.exp (-(2 : ℝ) * z.2)) *
            cubicApprox
              (z.1 ^ 2 * Real.exp (-(2 : ℝ) * z.2))
              z.2) := by
    exact hp2.mul hshifted

  have hnum :
      ContDiff ℝ ⊤
        (fun z : ℝ × ℝ =>
          1 +
            (z.1 ^ 2 * Real.exp (-(2 : ℝ) * z.2)) *
              cubicApprox
                (z.1 ^ 2 * Real.exp (-(2 : ℝ) * z.2))
                z.2) := by
    exact contDiff_const.add hvy

  have hden :
      ContDiff ℝ ⊤
        (fun z : ℝ × ℝ =>
          1 +
            z.1 ^ 2 * Real.exp (-z.2) +
            (z.1 ^ 2 * Real.exp (-(2 : ℝ) * z.2)) *
              cubicApprox
                (z.1 ^ 2 * Real.exp (-(2 : ℝ) * z.2))
                z.2) := by
    exact (contDiff_const.add hp1).add hvy

  have hden_ne :
      ∀ z : ℝ × ℝ,
        1 +
            z.1 ^ 2 * Real.exp (-z.2) +
            (z.1 ^ 2 * Real.exp (-(2 : ℝ) * z.2)) *
              cubicApprox
                (z.1 ^ 2 * Real.exp (-(2 : ℝ) * z.2))
                z.2 ≠ 0 := by
    intro z
    have hu :
        0 ≤ z.1 ^ 2 * Real.exp (-z.2) :=
      hp1_nonneg z
    have hv :
        0 ≤ z.1 ^ 2 * Real.exp (-(2 : ℝ) * z.2) :=
      hp2_nonneg z
    have hy :
        0 ≤
          cubicApprox
            (z.1 ^ 2 * Real.exp (-(2 : ℝ) * z.2))
            z.2 :=
      (q8772_cubicApprox_pos _ _).le
    have hvy0 :
        0 ≤
          (z.1 ^ 2 * Real.exp (-(2 : ℝ) * z.2)) *
            cubicApprox
              (z.1 ^ 2 * Real.exp (-(2 : ℝ) * z.2))
              z.2 :=
      mul_nonneg hv hy
    exact ne_of_gt (by linarith)

  unfold cubicTwoStepResidual twoStepMap
  exact hfixed.sub (hnum.div hden hden_ne)

/-- The fourth derivative of a one-dimensional vertical slice is bounded
by the operator norm of the joint fourth Fréchet derivative. -/
private lemma q8772_norm_iteratedDeriv_slice_le
    (G : ℝ × ℝ → ℝ)
    (hG : ContDiff ℝ ⊤ G)
    (s x : ℝ) :
    ‖iteratedDeriv 4 (fun t : ℝ => G (s, t)) x‖ ≤
      ‖iteratedFDeriv ℝ 4 G (s, x)‖ := by
  let L : ℝ →L[ℝ] (ℝ × ℝ) :=
    ContinuousLinearMap.inr ℝ ℝ ℝ

  let H : ℝ × ℝ → ℝ :=
    fun z => G ((s, (0 : ℝ)) + z)

  have hH : ContDiff ℝ ⊤ H := by
    dsimp [H]
    exact hG.comp (by fun_prop)

  have hslice :
      (fun t : ℝ => G (s, t)) = H ∘ L := by
    funext t
    simp [H, L]

  have hcomp :
      iteratedFDeriv ℝ 4 (H ∘ L) x =
        (iteratedFDeriv ℝ 4 H (L x)).compContinuousLinearMap
          (fun _ : Fin 4 => L) := by
    exact
      ContinuousLinearMap.iteratedFDeriv_comp_right
        L hH x (i := 4) (by simp)

  have hshift :
      iteratedFDeriv ℝ 4 H (L x) =
        iteratedFDeriv ℝ 4 G (s, x) := by
    dsimp [H]
    rw [iteratedFDeriv_comp_add_left
      (𝕜 := ℝ) (f := G) 4 (s, (0 : ℝ)) (L x)]
    simp [L]

  calc
    ‖iteratedDeriv 4 (fun t : ℝ => G (s, t)) x‖
        =
          ‖iteratedFDeriv ℝ 4
            (fun t : ℝ => G (s, t)) x‖ := by
          symm
          exact norm_iteratedFDeriv_eq_norm_iteratedDeriv
    _ =
        ‖iteratedFDeriv ℝ 4 (H ∘ L) x‖ := by
          rw [hslice]
    _ =
        ‖(iteratedFDeriv ℝ 4 H (L x)).compContinuousLinearMap
          (fun _ : Fin 4 => L)‖ := by
          rw [hcomp]
    _ =
        ‖(iteratedFDeriv ℝ 4 G (s, x)).compContinuousLinearMap
          (fun _ : Fin 4 => L)‖ := by
          rw [hshift]
    _ ≤
        ‖iteratedFDeriv ℝ 4 G (s, x)‖ *
          ∏ _i : Fin 4, ‖L‖ := by
          exact
            ContinuousMultilinearMap.norm_compContinuousLinearMap_le
              _ _
    _ = ‖iteratedFDeriv ℝ 4 G (s, x)‖ := by
          simp [L, ContinuousLinearMap.norm_inr]

/-- Q8690 Lemma 20: a uniform bound for the fourth x-derivative. -/
private lemma cubicTwoStepResidual_d4_uniform
    (a : ℝ) (ha : 0 < a) :
    ∃ M : ℝ, 0 ≤ M ∧
      ∀ b ∈ Set.Icc (0 : ℝ) a,
      ∀ x ∈ Set.Icc (0 : ℝ) 1,
        ‖iteratedDeriv 4
          (fun t : ℝ => cubicTwoStepResidual b t) x‖ ≤ M := by
  let G : ℝ × ℝ → ℝ :=
    fun z => cubicTwoStepResidual (z.1 ^ 2) z.2

  have hG : ContDiff ℝ ⊤ G := by
    simpa [G] using q8772_cubicTwoStepResidual_sq_contDiff

  let K : Set (ℝ × ℝ) :=
    Set.Icc (0 : ℝ) (Real.sqrt a) ×ˢ
      Set.Icc (0 : ℝ) 1

  have hK : IsCompact K := by
    exact isCompact_Icc.prod isCompact_Icc

  have hD :
      ContinuousOn
        (fun z : ℝ × ℝ =>
          ‖iteratedFDeriv ℝ 4 G z‖) K := by
    exact
      (hG.continuous_iteratedFDeriv (by simp)).norm.continuousOn

  have hK_nonempty : K.Nonempty := by
    refine ⟨(0, 0), ?_⟩
    dsimp [K]
    constructor
    · exact ⟨le_rfl, Real.sqrt_nonneg _⟩
    · norm_num

  obtain ⟨z, hzK, hzmax⟩ :=
    hK.exists_isMaxOn hK_nonempty hD

  refine ⟨‖iteratedFDeriv ℝ 4 G z‖, norm_nonneg _, ?_⟩
  intro b hb x hx

  let s : ℝ := Real.sqrt b

  have hs_mem :
      s ∈ Set.Icc (0 : ℝ) (Real.sqrt a) := by
    constructor
    · exact Real.sqrt_nonneg _
    · exact Real.sqrt_le_sqrt hb.2

  have hsxK : (s, x) ∈ K := by
    dsimp [K]
    exact ⟨hs_mem, hx⟩

  have hjoint :
      ‖iteratedFDeriv ℝ 4 G (s, x)‖ ≤ ‖iteratedFDeriv ℝ 4 G z‖ := by
    exact hzmax hsxK

  have hslice :
      ‖iteratedDeriv 4 (fun t : ℝ => G (s, t)) x‖ ≤
        ‖iteratedFDeriv ℝ 4 G (s, x)‖ :=
    q8772_norm_iteratedDeriv_slice_le G hG s x

  have htotal :
      ‖iteratedDeriv 4 (fun t : ℝ => G (s, t)) x‖ ≤
        ‖iteratedFDeriv ℝ 4 G z‖ :=
    hslice.trans hjoint

  have hs_sq : s ^ 2 = b := by
    dsimp [s]
    exact Real.sq_sqrt hb.1

  simpa [G, hs_sq] using htotal

/-! ### Q8690 Lemma 21: uniform quartic bound -/

/-- The two-step residual is C^4 in x for nonnegative parameter. -/
private lemma cubicTwoStepResidual_contDiff_four
    (b : ℝ) (hb : 0 ≤ b) :
    ContDiff ℝ 4 (fun t : ℝ => cubicTwoStepResidual b t) := by
  have hsq :
      ContDiff ℝ ⊤
        (fun z : ℝ × ℝ => cubicTwoStepResidual (z.1 ^ 2) z.2) :=
    q8772_cubicTwoStepResidual_sq_contDiff

  let s : ℝ := Real.sqrt b

  have hslice :
      (fun t : ℝ => cubicTwoStepResidual b t) =
        (fun t : ℝ => cubicTwoStepResidual (s ^ 2) t) := by
    funext t
    rw [Real.sq_sqrt hb]

  rw [hslice]
  have hG :
      ContDiff ℝ ⊤
        (fun z : ℝ × ℝ => cubicTwoStepResidual (z.1 ^ 2) z.2) :=
    hsq
  have hconst :
      ContDiff ℝ ⊤ (fun t : ℝ => (s, t) : ℝ → ℝ × ℝ) := by
    fun_prop
  have hcomp :
      ContDiff ℝ ⊤ (fun t : ℝ => cubicTwoStepResidual (s ^ 2) t) := by
    have :
        (fun t : ℝ => cubicTwoStepResidual (s ^ 2) t) =
          (fun z : ℝ × ℝ => cubicTwoStepResidual (z.1 ^ 2) z.2) ∘
            (fun t : ℝ => (s, t)) := by
      funext t
      rfl
    rw [this]
    exact hG.comp hconst
  exact hcomp.of_le (by norm_num)

/-! ### Stability helpers (Q8691) -/

/-- The parameter shift used by the functional equation preserves positivity. -/
private lemma shifted_param_pos (a x : ℝ) (ha : 0 < a) :
    0 < a * Real.exp (-x) := by
  exact mul_pos ha (Real.exp_pos _)

/-- Functional equation with its convergence hypotheses discharged by R_converges. -/
private lemma R_functional_equation_pos
    (a x : ℝ) (ha : 0 < a) (hx : 0 < x) :
    R a x =
      1 / (1 + a * Real.exp (-x) * R (a * Real.exp (-x)) x) := by
  exact R_functional_equation a x ha hx
    (R_converges a x ha hx)
    (R_converges (a * Real.exp (-x)) x
      (shifted_param_pos a x ha) hx)

/-- Positivity of the leading factor. -/
private lemma leadingFactor_pos (a : ℝ) :
    0 < leadingFactor a := by
  unfold leadingFactor
  have hsqrt : 0 ≤ Real.sqrt (1 + 4 * a) := Real.sqrt_nonneg _
  have hden : 0 < 1 + Real.sqrt (1 + 4 * a) := by
    linarith
  exact div_pos (by norm_num) hden

/-- Positivity of the cubic approximation. -/
private lemma cubicApprox_pos (a x : ℝ) :
    0 < cubicApprox a x := by
  unfold cubicApprox
  exact mul_pos (leadingFactor_pos a) (Real.exp_pos _)

/-- The shifted parameter tends to a as x → 0+. -/
private lemma shifted_param_tendsto (a : ℝ) :
    Tendsto (fun x : ℝ => a * Real.exp (-x))
      atZeroPos (nhds a) := by
  have hnhds :
      Tendsto (fun x : ℝ => a * Real.exp (-x))
        (nhds (0 : ℝ)) (nhds a) := by
    have hcont :
        ContinuousAt (fun x : ℝ => a * Real.exp (-x)) 0 := by
      fun_prop
    simpa using hcont.tendsto
  exact hnhds.mono_left (by
    simp [atZeroPos, nhdsWithin])

/-- The cubic approximation tends to the leading factor as x → 0+. -/
private lemma cubicApprox_tendsto_leadingFactor (a : ℝ) :
    Tendsto (fun x : ℝ => cubicApprox a x)
      atZeroPos (nhds (leadingFactor a)) := by
  have hcont : ContinuousAt (fun x : ℝ => cubicApprox a x) 0 := by
    unfold cubicApprox exponentPrefix
    fun_prop
  have hnhds :
      Tendsto (fun x : ℝ => cubicApprox a x)
        (nhds 0) (nhds (cubicApprox a 0)) :=
    hcont.tendsto
  have hzero : cubicApprox a 0 = leadingFactor a := by
    simp [cubicApprox, exponentPrefix]
  rw [hzero] at hnhds
  have hle : atZeroPos ≤ nhds (0 : ℝ) := by
    simp [atZeroPos, nhdsWithin]
  exact hnhds.mono_left hle

/-- x^4 tends to zero on the right-hand filter. -/
private lemma x4_tendsto_zero_atZeroPos :
    Tendsto (fun x : ℝ => x ^ 4) atZeroPos (nhds 0) := by
  have h :
      Tendsto (fun x : ℝ => x ^ 4) (nhds (0 : ℝ))
        (nhds ((0 : ℝ) ^ 4)) :=
    (continuousAt_id.pow 4).tendsto
  have h' :
      Tendsto (fun x : ℝ => x ^ 4)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds ((0 : ℝ) ^ 4)) :=
    h.mono_left nhdsWithin_le_nhds
  simpa [atZeroPos] using h'

/-- The hypothesis forces R a x → leadingFactor a. -/
private lemma R_tendsto_leadingFactor_of_quartic_error
    (a : ℝ)
    (h :
      (fun x : ℝ => R a x - cubicApprox a x)
        =O[atZeroPos] (fun x : ℝ => x ^ 4)) :
    Tendsto (fun x : ℝ => R a x)
      atZeroPos (nhds (leadingFactor a)) := by
  have herr :
      Tendsto (fun x : ℝ => R a x - cubicApprox a x)
        atZeroPos (nhds 0) :=
    h.trans_tendsto x4_tendsto_zero_atZeroPos
  simpa using
    herr.add (cubicApprox_tendsto_leadingFactor a)

/-- A generic bounded-reciprocal lemma. -/
private lemma inv_isBigO_one_of_tendsto_ne_zero
    {f : ℝ → ℝ} {c : ℝ}
    (hf : Tendsto f atZeroPos (nhds c))
    (hc : c ≠ 0) :
    (fun x : ℝ => (f x)⁻¹)
      =O[atZeroPos] (fun _ : ℝ => (1 : ℝ)) := by
  exact (hf.inv₀ hc).isBigO_one ℝ

/-- The inverse functional-equation step. -/
private noncomputable def inverseStep (b r : ℝ) : ℝ :=
  (1 / r - 1) / b

/-- Exact algebra for the inverse step. -/
private lemma inverseStep_sub_inverseStep
    {b r s : ℝ}
    (hb : b ≠ 0) (hr : r ≠ 0) (hs : s ≠ 0) :
    inverseStep b r - inverseStep b s =
      -(r - s) * (b⁻¹ * r⁻¹ * s⁻¹) := by
  unfold inverseStep
  field_simp [hb, hr, hs] <;> ring

/-- Solve the exact functional equation backwards. -/
private lemma R_shift_eq_inverseStep
    (a x : ℝ) (ha : 0 < a) (hx : 0 < x)
    (hR : R a x ≠ 0) :
    R (a * Real.exp (-x)) x =
      inverseStep (a * Real.exp (-x)) (R a x) := by
  let b : ℝ := a * Real.exp (-x)
  have hbpos : 0 < b := by
    dsimp [b]
    positivity
  have hb : b ≠ 0 := hbpos.ne'

  have hfe := R_functional_equation a x ha hx
    (R_converges a x ha hx)
    (R_converges b x hbpos hx)
  change R a x = 1 / (1 + b * R b x) at hfe

  have hden : 1 + b * R b x ≠ 0 := by
    intro hzero
    have hz : R a x = 0 := by
      rw [hfe, hzero]
      norm_num
    exact hR hz

  have hprod : R a x * (1 + b * R b x) = 1 := by
    rw [hfe]
    field_simp [hden]

  change R b x = inverseStep b (R a x)
  unfold inverseStep
  apply (eq_div_iff hb).2
  field_simp [hR]
  nlinarith [hprod]

/-- Propagate the assumed O(x^4) error through inverseStep. -/
private lemma inverseStep_error_O_x4
    (a : ℝ) (ha : 0 < a)
    (h :
      (fun x : ℝ => R a x - cubicApprox a x)
        =O[atZeroPos] (fun x : ℝ => x ^ 4)) :
    (fun x : ℝ =>
      inverseStep (a * Real.exp (-x)) (R a x) -
      inverseStep (a * Real.exp (-x)) (cubicApprox a x))
      =O[atZeroPos] (fun x : ℝ => x ^ 4) := by
  have hlf0 : leadingFactor a ≠ 0 := (leadingFactor_pos a).ne'

  have hR :
      Tendsto (fun x : ℝ => R a x)
        atZeroPos (nhds (leadingFactor a)) :=
    R_tendsto_leadingFactor_of_quartic_error a h

  have hC :
      Tendsto (fun x : ℝ => cubicApprox a x)
        atZeroPos (nhds (leadingFactor a)) :=
    cubicApprox_tendsto_leadingFactor a

  have hshift :
      Tendsto (fun x : ℝ => a * Real.exp (-x))
        atZeroPos (nhds a) :=
    shifted_param_tendsto a

  have hshiftInv :
      Tendsto (fun x : ℝ => (a * Real.exp (-x))⁻¹)
        atZeroPos (nhds a⁻¹) :=
    hshift.inv₀ ha.ne'

  have hRInv :
      Tendsto (fun x : ℝ => (R a x)⁻¹)
        atZeroPos (nhds (leadingFactor a)⁻¹) :=
    hR.inv₀ hlf0

  have hCInv :
      Tendsto (fun x : ℝ => (cubicApprox a x)⁻¹)
        atZeroPos (nhds (leadingFactor a)⁻¹) :=
    hC.inv₀ hlf0

  have hfac_tendsto :
      Tendsto
        (fun x : ℝ =>
          -((a * Real.exp (-x))⁻¹ *
            (R a x)⁻¹ *
            (cubicApprox a x)⁻¹))
        atZeroPos
        (nhds
          (-(a⁻¹ *
            (leadingFactor a)⁻¹ *
            (leadingFactor a)⁻¹))) := by
    exact ((hshiftInv.mul hRInv).mul hCInv).neg

  have hfac :
      (fun x : ℝ =>
        -((a * Real.exp (-x))⁻¹ *
          (R a x)⁻¹ *
          (cubicApprox a x)⁻¹))
        =O[atZeroPos] (fun _ : ℝ => (1 : ℝ)) :=
    hfac_tendsto.isBigO_one ℝ

  have hprod :
      (fun x : ℝ =>
        (R a x - cubicApprox a x) *
          (-((a * Real.exp (-x))⁻¹ *
            (R a x)⁻¹ *
            (cubicApprox a x)⁻¹)))
        =O[atZeroPos] (fun x : ℝ => x ^ 4) := by
    simpa using h.mul hfac

  have hRpos : ∀ᶠ x in atZeroPos, 0 < R a x :=
    hR.eventually (lt_mem_nhds (leadingFactor_pos a))

  have heq :
      (fun x : ℝ =>
        inverseStep (a * Real.exp (-x)) (R a x) -
        inverseStep (a * Real.exp (-x)) (cubicApprox a x))
        =ᶠ[atZeroPos]
      (fun x : ℝ =>
        (R a x - cubicApprox a x) *
          (-((a * Real.exp (-x))⁻¹ *
            (R a x)⁻¹ *
            (cubicApprox a x)⁻¹))) := by
    filter_upwards [hRpos] with x hxR
    have hb : a * Real.exp (-x) ≠ 0 :=
      (mul_pos ha (Real.exp_pos _)).ne'
    have hr : R a x ≠ 0 :=
      hxR.ne'
    have hs : cubicApprox a x ≠ 0 :=
      (cubicApprox_pos a x).ne'
    rw [inverseStep_sub_inverseStep hb hr hs]
    <;> ring_nf

  exact hprod.congr' heq.symm EventuallyEq.rfl

/-- Algebraic fixed point for the leading factor. -/
private lemma leadingFactor_fixed_point
    (a : ℝ) (ha : 0 < a) :
    leadingFactor a =
      1 / (1 + a * leadingFactor a) := by
  have hrad : 0 ≤ 1 + 4 * a := by
    nlinarith
  have hsquare :
      (Real.sqrt (1 + 4 * a)) ^ 2 = 1 + 4 * a :=
    Real.sq_sqrt hrad

  have hden_pos :
      0 < 1 + Real.sqrt (1 + 4 * a) := by
    nlinarith [Real.sqrt_nonneg (1 + 4 * a)]
  have hlf_pos :
      0 < (2 : ℝ) / (1 + Real.sqrt (1 + 4 * a)) := by
    exact div_pos (by norm_num) hden_pos
  have houter_pos :
      0 < 1 + a * ((2 : ℝ) / (1 + Real.sqrt (1 + 4 * a))) := by
    have hmul :
        0 < a * ((2 : ℝ) / (1 + Real.sqrt (1 + 4 * a))) :=
      mul_pos ha hlf_pos
    linarith

  simp only [leadingFactor]
  field_simp [hden_pos.ne', houter_pos.ne']
  nlinarith [hsquare]

/-- The explicit inverse cubic residual. -/
private noncomputable def inverseCubicResidual (a x : ℝ) : ℝ :=
  inverseStep (a * Real.exp (-x)) (cubicApprox a x) -
    cubicApprox (a * Real.exp (-x)) x

/-- Smoothness of `cubicApprox` along any smooth positive parameter curve. -/
private lemma cubicApprox_param_contDiff
    {p : ℝ → ℝ}
    (hp : ContDiff ℝ ⊤ p)
    (hp_pos : ∀ x, 0 < p x) :
    ContDiff ℝ ⊤ (fun x => cubicApprox (p x) x) := by
  have h4p :
      ContDiff ℝ ⊤ (fun x => 4 * p x) := by
    exact contDiff_const.mul hp

  have hbase :
      ContDiff ℝ ⊤ (fun x => 1 + 4 * p x) := by
    exact contDiff_const.add h4p

  have hbase_pos :
      ∀ x, 0 < 1 + 4 * p x := by
    intro x
    nlinarith [hp_pos x]

  have hbase_ne :
      ∀ x, 1 + 4 * p x ≠ 0 :=
    fun x => (hbase_pos x).ne'

  have hsqrt :
      ContDiff ℝ ⊤
        (fun x => Real.sqrt (1 + 4 * p x)) := by
    exact hbase.sqrt hbase_ne

  have hleadDen :
      ContDiff ℝ ⊤
        (fun x => 1 + Real.sqrt (1 + 4 * p x)) := by
    exact contDiff_const.add hsqrt

  have hleadDen_ne :
      ∀ x, 1 + Real.sqrt (1 + 4 * p x) ≠ 0 := by
    intro x
    have hs : 0 ≤ Real.sqrt (1 + 4 * p x) :=
      Real.sqrt_nonneg _
    exact ne_of_gt (by linarith)

  have hleading :
      ContDiff ℝ ⊤ (fun x => leadingFactor (p x)) := by
    unfold leadingFactor
    exact contDiff_const.div hleadDen hleadDen_ne

  have h1mp :
      ContDiff ℝ ⊤ (fun x => 1 - p x) := by
    exact contDiff_const.sub hp

  have hx2 :
      ContDiff ℝ ⊤ (fun x : ℝ => x ^ 2) := by
    exact contDiff_id.pow 2

  have hx3 :
      ContDiff ℝ ⊤ (fun x : ℝ => x ^ 3) := by
    exact contDiff_id.pow 3

  have hterm1 :
      ContDiff ℝ ⊤
        (fun x => p x * x / (1 + 4 * p x)) := by
    exact (hp.mul contDiff_id).div hbase hbase_ne

  have hrpow :
      ContDiff ℝ ⊤
        (fun x =>
          Real.rpow (1 + 4 * p x) (5 / 2 : ℝ)) := by
    exact hbase.rpow_const_of_ne
      (p := (5 / 2 : ℝ)) hbase_ne

  have hrpow_ne :
      ∀ x,
        Real.rpow (1 + 4 * p x) (5 / 2 : ℝ) ≠ 0 := by
    intro x
    exact
      (Real.rpow_pos_of_pos (hbase_pos x) (5 / 2 : ℝ)).ne'

  have hnum2 :
      ContDiff ℝ ⊤
        (fun x => p x * (1 - p x) * x ^ 2) := by
    exact (hp.mul h1mp).mul hx2

  have hden2 :
      ContDiff ℝ ⊤
        (fun x =>
          2 * Real.rpow (1 + 4 * p x) (5 / 2 : ℝ)) := by
    exact contDiff_const.mul hrpow

  have hden2_ne :
      ∀ x,
        2 * Real.rpow (1 + 4 * p x) (5 / 2 : ℝ) ≠ 0 := by
    intro x
    exact mul_ne_zero (by norm_num) (hrpow_ne x)

  have hterm2 :
      ContDiff ℝ ⊤
        (fun x =>
          p x * (1 - p x) * x ^ 2 /
            (2 * Real.rpow (1 + 4 * p x) (5 / 2 : ℝ))) := by
    exact hnum2.div hden2 hden2_ne

  have h14p :
      ContDiff ℝ ⊤ (fun x => 14 * p x) := by
    exact contDiff_const.mul hp

  have h1m14p :
      ContDiff ℝ ⊤ (fun x => 1 - 14 * p x) := by
    exact contDiff_const.sub h14p

  have hnum3 :
      ContDiff ℝ ⊤
        (fun x =>
          p x * (1 - p x) * (1 - 14 * p x) * x ^ 3) := by
    exact ((hp.mul h1mp).mul h1m14p).mul hx3

  have hbase4 :
      ContDiff ℝ ⊤ (fun x => (1 + 4 * p x) ^ 4) := by
    exact hbase.pow 4

  have hden3 :
      ContDiff ℝ ⊤
        (fun x => 6 * (1 + 4 * p x) ^ 4) := by
    exact contDiff_const.mul hbase4

  have hden3_ne :
      ∀ x, 6 * (1 + 4 * p x) ^ 4 ≠ 0 := by
    intro x
    exact mul_ne_zero (by norm_num)
      (pow_ne_zero 4 (hbase_ne x))

  have hterm3 :
      ContDiff ℝ ⊤
        (fun x =>
          p x * (1 - p x) * (1 - 14 * p x) * x ^ 3 /
            (6 * (1 + 4 * p x) ^ 4)) := by
    exact hnum3.div hden3 hden3_ne

  have hexponent :
      ContDiff ℝ ⊤
        (fun x => exponentPrefix (p x) x) := by
    unfold exponentPrefix
    exact (hterm1.sub hterm2).add hterm3

  unfold cubicApprox
  exact hleading.mul hexponent.exp

/-- Smoothness of the inverse cubic residual. -/
private lemma inverseCubicResidual_contDiff
    (a : ℝ) (ha : 0 < a) :
    ContDiff ℝ ⊤ (inverseCubicResidual a) := by
  have hneg :
      ContDiff ℝ ⊤ (fun x : ℝ => -x) := by
    exact contDiff_id.neg

  have hexpNeg :
      ContDiff ℝ ⊤ (fun x : ℝ => Real.exp (-x)) := by
    exact hneg.exp

  have hshift :
      ContDiff ℝ ⊤
        (fun x : ℝ => a * Real.exp (-x)) := by
    exact contDiff_const.mul hexpNeg

  have hshift_pos :
      ∀ x : ℝ, 0 < a * Real.exp (-x) := by
    intro x
    exact mul_pos ha (Real.exp_pos _)

  have hshift_ne :
      ∀ x : ℝ, a * Real.exp (-x) ≠ 0 :=
    fun x => (hshift_pos x).ne'

  have hfixed :
      ContDiff ℝ ⊤ (fun x : ℝ => cubicApprox a x) := by
    simpa using
      (cubicApprox_param_contDiff
        (p := fun _ : ℝ => a)
        (contDiff_const : ContDiff ℝ ⊤ (fun _ : ℝ => a))
        (fun _ => ha))

  have hfixed_ne :
      ∀ x : ℝ, cubicApprox a x ≠ 0 :=
    fun x => (cubicApprox_pos a x).ne'

  have hshifted :
      ContDiff ℝ ⊤
        (fun x : ℝ =>
          cubicApprox (a * Real.exp (-x)) x) := by
    exact cubicApprox_param_contDiff hshift hshift_pos

  have honeDiv :
      ContDiff ℝ ⊤
        (fun x : ℝ => (1 : ℝ) / cubicApprox a x) := by
    exact contDiff_const.div hfixed hfixed_ne

  have hnum :
      ContDiff ℝ ⊤
        (fun x : ℝ => 1 / cubicApprox a x - 1) := by
    exact honeDiv.sub contDiff_const

  have hinverse :
      ContDiff ℝ ⊤
        (fun x : ℝ =>
          inverseStep (a * Real.exp (-x)) (cubicApprox a x)) := by
    unfold inverseStep
    exact hnum.div hshift hshift_ne

  unfold inverseCubicResidual
  exact hinverse.sub hshifted

/-! ## Lemma 17: First four derivatives of inverseCubicResidual vanish at zero

The inverse cubic residual has a quartic zero at x = 0, which is the key
to proving that the functional equation preserves O(x^4) error bounds.
-/

/-- Helper: exponentPrefix a 0 = 0. -/
private lemma exponentPrefix_zero (a : ℝ) :
    exponentPrefix a 0 = 0 := by
  simp [exponentPrefix]
  <;> norm_num

/-- Helper: cubicApprox a 0 = leadingFactor a. -/
private lemma cubicApprox_at_zero (a : ℝ) :
    cubicApprox a 0 = leadingFactor a := by
  simp [cubicApprox, exponentPrefix_zero, Real.exp_zero]

/-- Lemma 17a: The inverse cubic residual vanishes at x = 0. -/
private lemma inverseCubicResidual_zero
    (a : ℝ) (ha : 0 < a) :
    inverseCubicResidual a 0 = 0 := by
  unfold inverseCubicResidual
  have hexp : Real.exp (-(0 : ℝ)) = 1 := by norm_num
  rw [hexp]
  simp only [cubicApprox_at_zero]
  have hlf : leadingFactor a = 1 / (1 + a * leadingFactor a) :=
    leadingFactor_fixed_point a ha
  unfold inverseStep
  rw [hlf]
  field_simp [ha.ne']
  <;> ring

/-- Normalize the `5/2` real power appearing in `exponentPrefix`. -/
private lemma rpow_five_halves_eq_sqrt_pow_five
    (a : ℝ) (ha : 0 < a) :
    Real.rpow (1 + 4 * a) (5 / 2 : ℝ) =
      (Real.sqrt (1 + 4 * a)) ^ 5 := by
  have hbase : 0 ≤ 1 + 4 * a := by
    nlinarith
  simpa using
    (Real.rpow_div_two_eq_sqrt
      (x := 1 + 4 * a) (5 : ℝ) hbase)

/-- Lemma 17b: The first derivative of inverseCubicResidual vanishes at x = 0. -/
private lemma inverseCubicResidual_iteratedDeriv_one_zero
    (a : ℝ) (ha : 0 < a) :
    iteratedDeriv 1 (inverseCubicResidual a) 0 = 0 := by
  let s : ℝ := Real.sqrt (1 + 4 * a)

  have hDpos : 0 < 1 + 4 * a := by
    nlinarith

  have hDne : 1 + 4 * a ≠ 0 :=
    hDpos.ne'

  have hspos : 0 < s := by
    dsimp [s]
    exact Real.sqrt_pos.2 hDpos

  have hsne : s ≠ 0 :=
    hspos.ne'

  have hs1ne : 1 + s ≠ 0 := by
    linarith

  have hsquare : s ^ 2 = 1 + 4 * a := by
    dsimp [s]
    exact Real.sq_sqrt hDpos.le

  have hlfpos : 0 < leadingFactor a :=
    leadingFactor_pos a

  have hlfne : leadingFactor a ≠ 0 :=
    hlfpos.ne'

  have hx : HasDerivAt (fun x : ℝ => x) 1 0 :=
    hasDerivAt_id 0

  have hx2 : HasDerivAt (fun x : ℝ => x ^ 2) 0 0 := by
    first | exact hx.pow 2 | (have hsimpa_aux := hx.pow 2; simp at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hx.pow 2; simp at hsimpa_aux ⊢; exact hsimpa_aux) | simpa using hx.pow 2

  have hx3 : HasDerivAt (fun x : ℝ => x ^ 3) 0 0 := by
    first | exact hx.pow 3 | (have hsimpa_aux := hx.pow 3; simp at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hx.pow 3; simp at hsimpa_aux ⊢; exact hsimpa_aux) | simpa using hx.pow 3

  /- Fixed-parameter exponentPrefix. -/
  have hfixed_t1 :
      HasDerivAt
        (fun x : ℝ => a * x / (1 + 4 * a))
        (a / (1 + 4 * a)) 0 := by
    simpa using
      ((hx.const_mul a).div_const (1 + 4 * a))

  have hfixed_t2 :
      HasDerivAt
        (fun x : ℝ =>
          a * (1 - a) * x ^ 2 /
            (2 * Real.rpow (1 + 4 * a) (5 / 2 : ℝ)))
        0 0 := by
    simpa using
      ((hx2.const_mul (a * (1 - a))).div_const
        (2 * Real.rpow (1 + 4 * a) (5 / 2 : ℝ)))

  have hfixed_t3 :
      HasDerivAt
        (fun x : ℝ =>
          a * (1 - a) * (1 - 14 * a) * x ^ 3 /
            (6 * (1 + 4 * a) ^ 4))
        0 0 := by
    simpa using
      ((hx3.const_mul (a * (1 - a) * (1 - 14 * a))).div_const
        (6 * (1 + 4 * a) ^ 4))

  have hEfixed :
      HasDerivAt (exponentPrefix a)
        (a / (1 + 4 * a)) 0 := by
    unfold exponentPrefix
    first | exact (hfixed_t1.sub hfixed_t2).add hfixed_t3 | (have hsimpa_aux := (hfixed_t1.sub hfixed_t2).add hfixed_t3; simp at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := (hfixed_t1.sub hfixed_t2).add hfixed_t3; simp at hsimpa_aux ⊢; exact hsimpa_aux) | simpa using (hfixed_t1.sub hfixed_t2).add hfixed_t3

  have hExpFixed :
      HasDerivAt
        (fun x : ℝ => Real.exp (exponentPrefix a x))
        (a / (1 + 4 * a)) 0 := by
    have h :=
      (Real.hasDerivAt_exp (exponentPrefix a 0)).comp 0 hEfixed
    first | exact h | (have hsimpa_aux := h; simp [exponentPrefix_zero] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := h; simp [exponentPrefix_zero] at hsimpa_aux ⊢; exact hsimpa_aux) | simpa [exponentPrefix_zero] using h

  have hCfixed :
      HasDerivAt
        (fun x : ℝ => cubicApprox a x)
        (leadingFactor a * (a / (1 + 4 * a))) 0 := by
    unfold cubicApprox
    simpa using hExpFixed.const_mul (leadingFactor a)

  /- Shift p(x) = a * exp(-x). -/
  have hshift :
      HasDerivAt
        (fun x : ℝ => a * Real.exp (-x))
        (-a) 0 := by
    have hneg :
        HasDerivAt (fun x : ℝ => -x) (-1) 0 := by
      first | exact (hasDerivAt_id (0 : ℝ)).neg | (have hsimpa_aux := (hasDerivAt_id (0 : ℝ)).neg; simp at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := (hasDerivAt_id (0 : ℝ)).neg; simp at hsimpa_aux ⊢; exact hsimpa_aux) | simpa using (hasDerivAt_id (0 : ℝ)).neg
    have hexp :=
      (Real.hasDerivAt_exp (-(0 : ℝ))).comp 0 hneg
    convert hexp.const_mul a using 1 <;> (try rfl) <;> norm_num <;> ring

  have hbase :
      HasDerivAt
        (fun x : ℝ => 1 + 4 * (a * Real.exp (-x)))
        (-4 * a) 0 := by
    convert (hshift.const_mul 4).const_add 1 using 1 <;> (try rfl)
    ring

  have hbase0ne :
      1 + 4 * (a * Real.exp (-(0 : ℝ))) ≠ 0 := by
    norm_num
    exact hDne

  /- derivative of leadingFactor (a * exp(-x)) -/
  have hsqrt :
      HasDerivAt
        (fun x : ℝ =>
          Real.sqrt (1 + 4 * (a * Real.exp (-x))))
        ((1 / (2 * s)) * (-4 * a)) 0 := by
    have houter :
        HasDerivAt Real.sqrt
          (1 /
            (2 *
              Real.sqrt
                (1 + 4 * (a * Real.exp (-(0 : ℝ))))))
          (1 + 4 * (a * Real.exp (-(0 : ℝ)))) :=
      Real.hasDerivAt_sqrt hbase0ne
    have h := houter.comp 0 hbase
    first | exact h | (have hsimpa_aux := h; simp [s] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := h; simp [s] at hsimpa_aux ⊢; exact hsimpa_aux) | simpa [s] using h

  have hleadDen :
      HasDerivAt
        (fun x : ℝ =>
          1 + Real.sqrt (1 + 4 * (a * Real.exp (-x))))
        ((1 / (2 * s)) * (-4 * a)) 0 := by
    simpa using hsqrt.const_add 1

  have hleadDen0ne :
      1 +
          Real.sqrt
            (1 + 4 * (a * Real.exp (-(0 : ℝ))) )
        ≠ 0 := by
    norm_num
    exact hs1ne

  have htwo :
      HasDerivAt (fun _ : ℝ => (2 : ℝ)) 0 0 :=
    hasDerivAt_const 0 2

  have hlead_raw :=
    htwo.div hleadDen hleadDen0ne

  have hlead :
      HasDerivAt
        (fun x : ℝ =>
          leadingFactor (a * Real.exp (-x)))
        (4 * a / (s * (1 + s) ^ 2)) 0 := by
    unfold leadingFactor
    convert hlead_raw using 1 <;> (try rfl)
    (try simp only [neg_zero, Real.exp_zero, mul_one, one_mul, cubicApprox_at_zero, exponentPrefix_zero, one_div]) <;> (try rw [show Real.sqrt (1 + 4 * a) = s from rfl]) <;> (try field_simp [ha.ne', hlfne, hDne, hsne, hs1ne]) <;> ring

  /- shifted exponentPrefix: x ↦ exponentPrefix (a*exp(-x)) x -/
  have hOneSubShift :
      HasDerivAt
        (fun x : ℝ => 1 - a * Real.exp (-x))
        a 0 := by
    simpa [sub_eq_add_neg] using hshift.neg.const_add 1

  have h14Shift :
      HasDerivAt
        (fun x : ℝ => 14 * (a * Real.exp (-x)))
        (-14 * a) 0 := by
    convert hshift.const_mul 14 using 1 <;> (try rfl) <;> ring

  have hOneSub14Shift :
      HasDerivAt
        (fun x : ℝ => 1 - 14 * (a * Real.exp (-x)))
        (14 * a) 0 := by
    simpa [sub_eq_add_neg] using h14Shift.neg.const_add 1

  have hshift_num1 :
      HasDerivAt
        (fun x : ℝ => (a * Real.exp (-x)) * x)
        a 0 := by
    convert hshift.mul hx using 1 <;> (try rfl) <;> norm_num <;> ring

  have hshift_t1 :
      HasDerivAt
        (fun x : ℝ =>
          (a * Real.exp (-x)) * x /
            (1 + 4 * (a * Real.exp (-x))))
        (a / (1 + 4 * a)) 0 := by
    have h := hshift_num1.div hbase hbase0ne
    convert h using 1 <;> (try rfl)
    (try simp only [neg_zero, Real.exp_zero, mul_one, one_mul, cubicApprox_at_zero, exponentPrefix_zero, one_div]) <;> (try rw [show Real.sqrt (1 + 4 * a) = s from rfl]) <;> (try field_simp [ha.ne', hlfne, hDne, hsne, hs1ne]) <;> ring

  have hpow52 :
      HasDerivAt
        (fun x : ℝ =>
          Real.rpow
            (1 + 4 * (a * Real.exp (-x)))
            (5 / 2 : ℝ))
        ((-4 * a) * (5 / 2 : ℝ) *
          Real.rpow (1 + 4 * a) ((5 / 2 : ℝ) - 1)) 0 := by
    have h :=
      hbase.rpow_const (p := (5 / 2 : ℝ)) (Or.inl hbase0ne)
    simpa using h

  have hden2 :
      HasDerivAt
        (fun x : ℝ =>
          2 *
            Real.rpow
              (1 + 4 * (a * Real.exp (-x)))
              (5 / 2 : ℝ))
        (2 *
          ((-4 * a) * (5 / 2 : ℝ) *
            Real.rpow (1 + 4 * a) ((5 / 2 : ℝ) - 1))) 0 := by
    simpa using hpow52.const_mul 2

  have hden2ne :
      2 *
          Real.rpow
            (1 + 4 * (a * Real.exp (-(0 : ℝ))))
            (5 / 2 : ℝ)
        ≠ 0 := by
    have hb :
        0 <
          1 + 4 * (a * Real.exp (-(0 : ℝ))) := by
      norm_num
      exact hDpos
    exact mul_ne_zero (by norm_num)
      (Real.rpow_pos_of_pos hb (5 / 2 : ℝ)).ne'

  have hshift_num2 :
      HasDerivAt
        (fun x : ℝ =>
          (a * Real.exp (-x)) *
            (1 - a * Real.exp (-x)) * x ^ 2)
        0 0 := by
    have h := (hshift.mul hOneSubShift).mul hx2
    convert h using 1 <;> (try rfl) <;> norm_num <;> ring

  have hshift_t2 :
      HasDerivAt
        (fun x : ℝ =>
          (a * Real.exp (-x)) *
              (1 - a * Real.exp (-x)) * x ^ 2 /
            (2 *
              Real.rpow
                (1 + 4 * (a * Real.exp (-x)))
                (5 / 2 : ℝ)))
        0 0 := by
    have h := hshift_num2.div hden2 hden2ne
    convert h using 1 <;> (try rfl) <;> norm_num

  have hbase4 :
      HasDerivAt
        (fun x : ℝ =>
          (1 + 4 * (a * Real.exp (-x))) ^ 4)
        (4 * (1 + 4 * a) ^ 3 * (-4 * a)) 0 := by
    have h := hbase.pow 4
    convert h using 1 <;> (try rfl) <;> norm_num <;> ring

  have hden3 :
      HasDerivAt
        (fun x : ℝ =>
          6 * (1 + 4 * (a * Real.exp (-x))) ^ 4)
        (6 * (4 * (1 + 4 * a) ^ 3 * (-4 * a))) 0 := by
    simpa using hbase4.const_mul 6

  have hden3ne :
      6 *
          (1 + 4 * (a * Real.exp (-(0 : ℝ)))) ^ 4
        ≠ 0 := by
    norm_num
    exact hDne

  have hshift_num3 :
      HasDerivAt
        (fun x : ℝ =>
          (a * Real.exp (-x)) *
            (1 - a * Real.exp (-x)) *
            (1 - 14 * (a * Real.exp (-x))) *
            x ^ 3)
        0 0 := by
    have h :=
      ((hshift.mul hOneSubShift).mul hOneSub14Shift).mul hx3
    convert h using 1 <;> (try rfl) <;> norm_num <;> ring

  have hshift_t3 :
      HasDerivAt
        (fun x : ℝ =>
          (a * Real.exp (-x)) *
              (1 - a * Real.exp (-x)) *
              (1 - 14 * (a * Real.exp (-x))) *
              x ^ 3 /
            (6 * (1 + 4 * (a * Real.exp (-x))) ^ 4))
        0 0 := by
    have h := hshift_num3.div hden3 hden3ne
    convert h using 1 <;> (try rfl) <;> norm_num

  have hEshift :
      HasDerivAt
        (fun x : ℝ =>
          exponentPrefix (a * Real.exp (-x)) x)
        (a / (1 + 4 * a)) 0 := by
    unfold exponentPrefix
    first | exact (hshift_t1.sub hshift_t2).add hshift_t3 | (have hsimpa_aux := (hshift_t1.sub hshift_t2).add hshift_t3; simp at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := (hshift_t1.sub hshift_t2).add hshift_t3; simp at hsimpa_aux ⊢; exact hsimpa_aux) | simpa using (hshift_t1.sub hshift_t2).add hshift_t3

  have hExpShift :
      HasDerivAt
        (fun x : ℝ =>
          Real.exp
            (exponentPrefix (a * Real.exp (-x)) x))
        (a / (1 + 4 * a)) 0 := by
    have h :=
      hEshift.exp
    simpa [exponentPrefix_zero] using h

  have hCshift :
      HasDerivAt
        (fun x : ℝ =>
          cubicApprox (a * Real.exp (-x)) x)
        (4 * a / (s * (1 + s) ^ 2) +
          leadingFactor a * (a / (1 + 4 * a))) 0 := by
    unfold cubicApprox
    have h := hlead.mul hExpShift
    convert h using 1 <;> (try rfl) <;> (try simp only [neg_zero, Real.exp_zero, mul_one, one_mul, cubicApprox_at_zero, exponentPrefix_zero, one_div]) <;> (try rw [show Real.sqrt (1 + 4 * a) = s from rfl]) <;> (try field_simp [ha.ne', hlfne, hDne, hsne, hs1ne]) <;> ring

  /- Differentiate the inverseStep term. -/
  have hone :
      HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 0 :=
    hasDerivAt_const 0 1

  have honeDivC :
      HasDerivAt
        (fun x : ℝ => 1 / cubicApprox a x)
        (-a / (leadingFactor a * (1 + 4 * a))) 0 := by
    have h := hone.div hCfixed (by rw [cubicApprox_at_zero]; exact hlfne)
    convert h using 1 <;> (try rfl) <;> (try simp only [neg_zero, Real.exp_zero, mul_one, one_mul, cubicApprox_at_zero, exponentPrefix_zero, one_div]) <;> (try rw [show Real.sqrt (1 + 4 * a) = s from rfl]) <;> (try field_simp [ha.ne', hlfne, hDne, hsne, hs1ne]) <;> ring

  have hnumInv :
      HasDerivAt
        (fun x : ℝ => 1 / cubicApprox a x - 1)
        (-a / (leadingFactor a * (1 + 4 * a))) 0 := by
    simpa using honeDivC.sub_const 1

  have hinverse :
      HasDerivAt
        (fun x : ℝ =>
          inverseStep
            (a * Real.exp (-x))
            (cubicApprox a x))
        (-1 / (leadingFactor a * (1 + 4 * a)) +
          (1 / leadingFactor a - 1) / a) 0 := by
    unfold inverseStep
    have h := hnumInv.div hshift (by simp [ha.ne'])
    convert h using 1 <;> (try rfl) <;> (try simp only [neg_zero, Real.exp_zero, mul_one, one_mul, cubicApprox_at_zero, exponentPrefix_zero, one_div]) <;> (try rw [show Real.sqrt (1 + 4 * a) = s from rfl]) <;> (try field_simp [ha.ne', hlfne, hDne, hsne, hs1ne]) <;> ring

  /- Assemble the residual derivative. -/
  have hres :
      HasDerivAt
        (inverseCubicResidual a)
        ((-1 / (leadingFactor a * (1 + 4 * a)) +
            (1 / leadingFactor a - 1) / a) -
          (4 * a / (s * (1 + s) ^ 2) +
            leadingFactor a * (a / (1 + 4 * a)))) 0 := by
    unfold inverseCubicResidual
    exact hinverse.sub hCshift

  have hval :
      ((-1 / (leadingFactor a * (1 + 4 * a)) +
          (1 / leadingFactor a - 1) / a) -
        (4 * a / (s * (1 + s) ^ 2) +
          leadingFactor a * (a / (1 + 4 * a)))) = 0 := by
    unfold leadingFactor
    simp only [show Real.sqrt (1 + 4 * a) = s from rfl]
    have hA : a = (s ^ 2 - 1) / 4 := by linarith [hsquare]
    have hs21 : s ^ 2 - 1 ≠ 0 := by nlinarith [hsquare]
    have hs2p : s ^ 2 ≠ 0 := by positivity
    rw [hA]
    field_simp
    ring

  have hres0 :
      HasDerivAt (inverseCubicResidual a) 0 0 := by
    rw [hval] at hres
    exact hres

  rw [iteratedDeriv_one]
  exact hres0.deriv

/-- Global first derivative of a constant multiple of exp(-x). -/
private lemma q8790_deriv_mul_exp_neg (c : ℝ) :
    deriv (fun x : ℝ => c * Real.exp (-x)) =
      fun x : ℝ => -(c * Real.exp (-x)) := by
  funext x
  have hneg :
      HasDerivAt (fun y : ℝ => -y) (-1) x := by
    first | exact (hasDerivAt_id x).neg | (have hsimpa_aux := (hasDerivAt_id x).neg; simp at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := (hasDerivAt_id x).neg; simp at hsimpa_aux ⊢; exact hsimpa_aux) | simpa using (hasDerivAt_id x).neg
  have hexp :
      HasDerivAt (fun y : ℝ => Real.exp (-y))
        (-Real.exp (-x)) x := by
    have h :=
      (Real.hasDerivAt_exp (-x)).comp x hneg
    convert h using 1 <;> (try rfl) <;> ring
  have h :=
    (hexp.const_mul c).deriv
  convert h using 1 <;> (try rfl) <;> ring

/-- Same derivative identity, with the outer minus kept syntactically. -/
private lemma q8790_deriv_neg_mul_exp_neg (c : ℝ) :
    deriv (fun x : ℝ => -(c * Real.exp (-x))) =
      fun x : ℝ => c * Real.exp (-x) := by
  funext x
  have h :=
    congrFun (q8790_deriv_mul_exp_neg (-c)) x
  simpa only [neg_mul, neg_neg] using h

/-- Second derivative of c * exp(-x). -/
private lemma q8790_deriv2_mul_exp_neg (c : ℝ) :
    deriv (deriv (fun x : ℝ => c * Real.exp (-x))) =
      fun x : ℝ => c * Real.exp (-x) := by
  rw [q8790_deriv_mul_exp_neg c]
  exact q8790_deriv_neg_mul_exp_neg c

/-- Second derivative of -(c * exp(-x)). -/
private lemma q8790_deriv2_neg_mul_exp_neg (c : ℝ) :
    deriv (deriv (fun x : ℝ => -(c * Real.exp (-x)))) =
      fun x : ℝ => -(c * Real.exp (-x)) := by
  rw [q8790_deriv_neg_mul_exp_neg c]
  exact q8790_deriv_mul_exp_neg c

/-- Third derivative of c * exp(-x). -/
private lemma q8790_deriv3_mul_exp_neg (c : ℝ) :
    deriv (deriv (deriv (fun x : ℝ => c * Real.exp (-x)))) =
      fun x : ℝ => -(c * Real.exp (-x)) := by
  rw [q8790_deriv2_mul_exp_neg c]
  exact q8790_deriv_mul_exp_neg c

/-- Third derivative of -(c * exp(-x)). -/
private lemma q8790_deriv3_neg_mul_exp_neg (c : ℝ) :
    deriv (deriv (deriv (fun x : ℝ => -(c * Real.exp (-x))))) =
      fun x : ℝ => c * Real.exp (-x) := by
  rw [q8790_deriv2_neg_mul_exp_neg c]
  exact q8790_deriv_neg_mul_exp_neg c

/-- Lemma 17c: The second derivative of inverseCubicResidual vanishes at x = 0. -/

/- Q8792: explicit first-derivative model for inverseCubicResidual. -/


private noncomputable def q8792_shiftP (a x : ℝ) : ℝ :=
  a * Real.exp (-x)


private noncomputable def q8792_shiftD (a x : ℝ) : ℝ :=
  1 + 4 * q8792_shiftP a x


private noncomputable def q8792_shiftC1 (a x : ℝ) : ℝ :=
  q8792_shiftP a x / q8792_shiftD a x


private noncomputable def q8792_shiftC1D (a x : ℝ) : ℝ :=
  -q8792_shiftP a x / q8792_shiftD a x ^ 2


private noncomputable def q8792_shiftC2 (a x : ℝ) : ℝ :=
  q8792_shiftP a x * (1 - q8792_shiftP a x) /
    (2 * Real.rpow (q8792_shiftD a x) (5 / 2 : ℝ))


private noncomputable def q8792_shiftC2D (a x : ℝ) : ℝ :=
  ((q8792_shiftP a x * (2 * q8792_shiftP a x - 1)) *
        (2 * Real.rpow (q8792_shiftD a x) (5 / 2 : ℝ)) -
      (q8792_shiftP a x * (1 - q8792_shiftP a x)) *
        (2 *
          ((-4 * q8792_shiftP a x) * (5 / 2 : ℝ) *
            Real.rpow (q8792_shiftD a x) ((5 / 2 : ℝ) - 1)))) /
    (2 * Real.rpow (q8792_shiftD a x) (5 / 2 : ℝ)) ^ 2


private noncomputable def q8792_shiftC3 (a x : ℝ) : ℝ :=
  q8792_shiftP a x *
      (1 - q8792_shiftP a x) *
      (1 - 14 * q8792_shiftP a x) /
    (6 * q8792_shiftD a x ^ 4)


private noncomputable def q8792_shiftC3D (a x : ℝ) : ℝ :=
  ((-q8792_shiftP a x *
        (1 - 30 * q8792_shiftP a x +
          42 * q8792_shiftP a x ^ 2)) *
        (6 * q8792_shiftD a x ^ 4) -
      (q8792_shiftP a x *
          (1 - q8792_shiftP a x) *
          (1 - 14 * q8792_shiftP a x)) *
        (6 *
          (4 * q8792_shiftD a x ^ 3 *
            (-4 * q8792_shiftP a x)))) /
    (6 * q8792_shiftD a x ^ 4) ^ 2


private noncomputable def q8792_fixedSlope (a x : ℝ) : ℝ :=
  a / (1 + 4 * a) -
    a * (1 - a) * x /
      Real.rpow (1 + 4 * a) (5 / 2 : ℝ) +
    a * (1 - a) * (1 - 14 * a) * x ^ 2 /
      (2 * (1 + 4 * a) ^ 4)


private noncomputable def q8792_shiftExponentSlope (a x : ℝ) : ℝ :=
  q8792_shiftC1D a x * x + q8792_shiftC1 a x -
    (q8792_shiftC2D a x * x ^ 2 +
      q8792_shiftC2 a x * (2 * x)) +
    (q8792_shiftC3D a x * x ^ 3 +
      q8792_shiftC3 a x * (3 * x ^ 2))


private noncomputable def q8792_shiftLeadSlope (a x : ℝ) : ℝ :=
  2 * q8792_shiftP a x /
    (Real.sqrt (q8792_shiftD a x) *
      (1 + Real.sqrt (q8792_shiftD a x)))


private noncomputable def q8792_shiftSlope (a x : ℝ) : ℝ :=
  q8792_shiftLeadSlope a x + q8792_shiftExponentSlope a x


private noncomputable def q8792_inverseSlope (a x : ℝ) : ℝ :=
  (((1 - q8792_fixedSlope a x) / cubicApprox a x) - 1) /
    q8792_shiftP a x


private noncomputable def q8792_g1 (a x : ℝ) : ℝ :=
  q8792_inverseSlope a x -
    cubicApprox (q8792_shiftP a x) x * q8792_shiftSlope a x


private lemma q8792_shiftP_pos
    (a : ℝ) (ha : 0 < a) (x : ℝ) :
    0 < q8792_shiftP a x := by
  unfold q8792_shiftP
  exact mul_pos ha (Real.exp_pos _)


private lemma q8792_shiftD_pos
    (a : ℝ) (ha : 0 < a) (x : ℝ) :
    0 < q8792_shiftD a x := by
  unfold q8792_shiftD
  nlinarith [q8792_shiftP_pos a ha x]


private lemma q8792_shiftP_hasDerivAt
    (a x : ℝ) :
    HasDerivAt (q8792_shiftP a)
      (-q8792_shiftP a x) x := by
  unfold q8792_shiftP
  have hneg :
      HasDerivAt (fun y : ℝ => -y) (-1) x := by
    first | exact (hasDerivAt_id x).neg | (have hsimpa_aux := (hasDerivAt_id x).neg; simp at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := (hasDerivAt_id x).neg; simp at hsimpa_aux ⊢; exact hsimpa_aux) | simpa using (hasDerivAt_id x).neg
  have hexp :
      HasDerivAt (fun y : ℝ => Real.exp (-y))
        (-Real.exp (-x)) x := by
    have h :=
      (Real.hasDerivAt_exp (-x)).comp x hneg
    convert h using 1 <;> (try rfl) <;> ring
  convert hexp.const_mul a using 1 <;> (try rfl) <;> ring


private lemma q8792_shiftD_hasDerivAt
    (a x : ℝ) :
    HasDerivAt (q8792_shiftD a)
      (-4 * q8792_shiftP a x) x := by
  have hp := q8792_shiftP_hasDerivAt a x
  unfold q8792_shiftD
  convert (hp.const_mul 4).const_add 1 using 1 <;> (try rfl) <;> ring


private lemma q8792_shiftC1_hasDerivAt
    (a : ℝ) (ha : 0 < a) (x : ℝ) :
    HasDerivAt (q8792_shiftC1 a)
      (q8792_shiftC1D a x) x := by
  have hp := q8792_shiftP_hasDerivAt a x
  have hD := q8792_shiftD_hasDerivAt a x
  have hDne : q8792_shiftD a x ≠ 0 :=
    (q8792_shiftD_pos a ha x).ne'
  have h := hp.div hD hDne
  unfold q8792_shiftC1 q8792_shiftC1D
  convert h using 1 <;> (try rfl)
  field_simp [hDne]
  simp only [q8792_shiftD]
  ring


private lemma q8792_shiftC2_hasDerivAt
    (a : ℝ) (ha : 0 < a) (x : ℝ) :
    HasDerivAt (q8792_shiftC2 a)
      (q8792_shiftC2D a x) x := by
  have hp := q8792_shiftP_hasDerivAt a x
  have hD := q8792_shiftD_hasDerivAt a x
  have hDpos := q8792_shiftD_pos a ha x
  have hDne : q8792_shiftD a x ≠ 0 := hDpos.ne'


  have hOneSub :
      HasDerivAt
        (fun y : ℝ => 1 - q8792_shiftP a y)
        (q8792_shiftP a x) x := by
    simpa [sub_eq_add_neg] using hp.neg.const_add 1


  have hnum :
      HasDerivAt
        (fun y : ℝ =>
          q8792_shiftP a y * (1 - q8792_shiftP a y))
        (q8792_shiftP a x *
          (2 * q8792_shiftP a x - 1)) x := by
    have h := hp.mul hOneSub
    convert h using 1 <;> (try rfl) <;> ring


  have hrpow :
      HasDerivAt
        (fun y : ℝ =>
          Real.rpow (q8792_shiftD a y) (5 / 2 : ℝ))
        ((-4 * q8792_shiftP a x) * (5 / 2 : ℝ) *
          Real.rpow
            (q8792_shiftD a x) ((5 / 2 : ℝ) - 1)) x := by
    simpa using
      hD.rpow_const (p := (5 / 2 : ℝ)) (Or.inl hDne)


  have hden :
      HasDerivAt
        (fun y : ℝ =>
          2 * Real.rpow (q8792_shiftD a y) (5 / 2 : ℝ))
        (2 *
          ((-4 * q8792_shiftP a x) * (5 / 2 : ℝ) *
            Real.rpow
              (q8792_shiftD a x) ((5 / 2 : ℝ) - 1))) x := by
    simpa using hrpow.const_mul 2


  have hdenne :
      2 * Real.rpow (q8792_shiftD a x) (5 / 2 : ℝ) ≠ 0 := by
    exact mul_ne_zero (by norm_num)
      (Real.rpow_pos_of_pos hDpos (5 / 2 : ℝ)).ne'


  first | exact hnum.div hden hdenne | (have hsimpa_aux := hnum.div hden hdenne; simp [q8792_shiftC2, q8792_shiftC2D] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hnum.div hden hdenne; simp [q8792_shiftC2, q8792_shiftC2D] at hsimpa_aux ⊢; exact hsimpa_aux) | simpa [q8792_shiftC2, q8792_shiftC2D] using hnum.div hden hdenne


private lemma q8792_shiftC3_hasDerivAt
    (a : ℝ) (ha : 0 < a) (x : ℝ) :
    HasDerivAt (q8792_shiftC3 a)
      (q8792_shiftC3D a x) x := by
  have hp := q8792_shiftP_hasDerivAt a x
  have hD := q8792_shiftD_hasDerivAt a x
  have hDne : q8792_shiftD a x ≠ 0 :=
    (q8792_shiftD_pos a ha x).ne'


  have hOneSub :
      HasDerivAt
        (fun y : ℝ => 1 - q8792_shiftP a y)
        (q8792_shiftP a x) x := by
    simpa [sub_eq_add_neg] using hp.neg.const_add 1


  have h14 :
      HasDerivAt
        (fun y : ℝ => 14 * q8792_shiftP a y)
        (-14 * q8792_shiftP a x) x := by
    convert hp.const_mul 14 using 1 <;> (try rfl) <;> ring


  have hOneSub14 :
      HasDerivAt
        (fun y : ℝ => 1 - 14 * q8792_shiftP a y)
        (14 * q8792_shiftP a x) x := by
    simpa [sub_eq_add_neg] using h14.neg.const_add 1


  have hnum :
      HasDerivAt
        (fun y : ℝ =>
          q8792_shiftP a y *
            (1 - q8792_shiftP a y) *
            (1 - 14 * q8792_shiftP a y))
        (-q8792_shiftP a x *
          (1 - 30 * q8792_shiftP a x +
            42 * q8792_shiftP a x ^ 2)) x := by
    have h := (hp.mul hOneSub).mul hOneSub14
    convert h using 1 <;> (try rfl)
    simp only [Pi.mul_apply]
    ring


  have hD4 :
      HasDerivAt
        (fun y : ℝ => q8792_shiftD a y ^ 4)
        (4 * q8792_shiftD a x ^ 3 *
          (-4 * q8792_shiftP a x)) x := by
    have h := hD.pow 4
    convert h using 1 <;> (try rfl) <;> ring


  have hden :
      HasDerivAt
        (fun y : ℝ => 6 * q8792_shiftD a y ^ 4)
        (6 *
          (4 * q8792_shiftD a x ^ 3 *
            (-4 * q8792_shiftP a x))) x := by
    simpa using hD4.const_mul 6


  have hdenne :
      6 * q8792_shiftD a x ^ 4 ≠ 0 := by
    exact mul_ne_zero (by norm_num)
      (pow_ne_zero 4 hDne)


  first | exact hnum.div hden hdenne | (have hsimpa_aux := hnum.div hden hdenne; simp [q8792_shiftC3, q8792_shiftC3D] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hnum.div hden hdenne; simp [q8792_shiftC3, q8792_shiftC3D] at hsimpa_aux ⊢; exact hsimpa_aux) | simpa [q8792_shiftC3, q8792_shiftC3D] using hnum.div hden hdenne


private lemma q8792_shiftCoeffs_contDiff
    (a : ℝ) (ha : 0 < a) :
    ContDiff ℝ ⊤ (q8792_shiftC1 a) ∧
    ContDiff ℝ ⊤ (q8792_shiftC2 a) ∧
    ContDiff ℝ ⊤ (q8792_shiftC3 a) := by
  have hp :
      ContDiff ℝ ⊤ (q8792_shiftP a) := by
    unfold q8792_shiftP
    exact contDiff_const.mul contDiff_id.neg.exp


  have hD :
      ContDiff ℝ ⊤ (q8792_shiftD a) := by
    unfold q8792_shiftD
    exact contDiff_const.add (contDiff_const.mul hp)


  have hDne :
      ∀ x : ℝ, q8792_shiftD a x ≠ 0 :=
    fun x => (q8792_shiftD_pos a ha x).ne'


  have hc1 :
      ContDiff ℝ ⊤ (q8792_shiftC1 a) := by
    unfold q8792_shiftC1
    exact hp.div hD hDne


  have hOneSub :
      ContDiff ℝ ⊤
        (fun x : ℝ => 1 - q8792_shiftP a x) := by
    exact contDiff_const.sub hp


  have hnum2 :
      ContDiff ℝ ⊤
        (fun x : ℝ =>
          q8792_shiftP a x * (1 - q8792_shiftP a x)) := by
    exact hp.mul hOneSub


  have hrpow :
      ContDiff ℝ ⊤
        (fun x : ℝ =>
          Real.rpow (q8792_shiftD a x) (5 / 2 : ℝ)) := by
    exact hD.rpow_const_of_ne
      (p := (5 / 2 : ℝ)) hDne


  have hden2 :
      ContDiff ℝ ⊤
        (fun x : ℝ =>
          2 * Real.rpow (q8792_shiftD a x) (5 / 2 : ℝ)) := by
    exact contDiff_const.mul hrpow


  have hden2ne :
      ∀ x : ℝ,
        2 * Real.rpow (q8792_shiftD a x) (5 / 2 : ℝ) ≠ 0 := by
    intro x
    exact mul_ne_zero (by norm_num)
      (Real.rpow_pos_of_pos
        (q8792_shiftD_pos a ha x) (5 / 2 : ℝ)).ne'


  have hc2 :
      ContDiff ℝ ⊤ (q8792_shiftC2 a) := by
    unfold q8792_shiftC2
    exact hnum2.div hden2 hden2ne


  have h14 :
      ContDiff ℝ ⊤
        (fun x : ℝ => 14 * q8792_shiftP a x) := by
    exact contDiff_const.mul hp


  have hOneSub14 :
      ContDiff ℝ ⊤
        (fun x : ℝ => 1 - 14 * q8792_shiftP a x) := by
    exact contDiff_const.sub h14


  have hnum3 :
      ContDiff ℝ ⊤
        (fun x : ℝ =>
          q8792_shiftP a x *
            (1 - q8792_shiftP a x) *
            (1 - 14 * q8792_shiftP a x)) := by
    exact (hp.mul hOneSub).mul hOneSub14


  have hD4 :
      ContDiff ℝ ⊤
        (fun x : ℝ => q8792_shiftD a x ^ 4) := by
    exact hD.pow 4


  have hden3 :
      ContDiff ℝ ⊤
        (fun x : ℝ => 6 * q8792_shiftD a x ^ 4) := by
    exact contDiff_const.mul hD4


  have hden3ne :
      ∀ x : ℝ, 6 * q8792_shiftD a x ^ 4 ≠ 0 := by
    intro x
    exact mul_ne_zero (by norm_num)
      (pow_ne_zero 4 (hDne x))


  have hc3 :
      ContDiff ℝ ⊤ (q8792_shiftC3 a) := by
    unfold q8792_shiftC3
    exact hnum3.div hden3 hden3ne


  exact ⟨hc1, hc2, hc3⟩


private lemma q8792_fixedExponent_hasDerivAt
    (a : ℝ) (ha : 0 < a) (x : ℝ) :
    HasDerivAt (exponentPrefix a)
      (q8792_fixedSlope a x) x := by
  have hDpos : 0 < 1 + 4 * a := by
    nlinarith
  have hDne : 1 + 4 * a ≠ 0 := hDpos.ne'
  have hRne :
      Real.rpow (1 + 4 * a) (5 / 2 : ℝ) ≠ 0 :=
    (Real.rpow_pos_of_pos hDpos (5 / 2 : ℝ)).ne'


  have hx : HasDerivAt (fun y : ℝ => y) 1 x :=
    hasDerivAt_id x


  have hx2 :
      HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
    have h := hx.pow 2
    convert h using 1 <;> (try rfl) <;> ring


  have hx3 :
      HasDerivAt (fun y : ℝ => y ^ 3) (3 * x ^ 2) x := by
    have h := hx.pow 3
    convert h using 1 <;> (try rfl) <;> ring


  have h1 :
      HasDerivAt
        (fun y : ℝ => a * y / (1 + 4 * a))
        (a / (1 + 4 * a)) x := by
    simpa using
      ((hx.const_mul a).div_const (1 + 4 * a))


  have h2raw :=
    (hx2.const_mul (a * (1 - a))).div_const
      (2 * Real.rpow (1 + 4 * a) (5 / 2 : ℝ))


  have h2 :
      HasDerivAt
        (fun y : ℝ =>
          a * (1 - a) * y ^ 2 /
            (2 * Real.rpow (1 + 4 * a) (5 / 2 : ℝ)))
        (a * (1 - a) * x /
          Real.rpow (1 + 4 * a) (5 / 2 : ℝ)) x := by
    convert h2raw using 1 <;> (try rfl)
    field_simp [hRne]
    try ring


  have h3raw :=
    (hx3.const_mul (a * (1 - a) * (1 - 14 * a))).div_const
      (6 * (1 + 4 * a) ^ 4)


  have h3 :
      HasDerivAt
        (fun y : ℝ =>
          a * (1 - a) * (1 - 14 * a) * y ^ 3 /
            (6 * (1 + 4 * a) ^ 4))
        (a * (1 - a) * (1 - 14 * a) * x ^ 2 /
          (2 * (1 + 4 * a) ^ 4)) x := by
    convert h3raw using 1 <;> (try rfl)
    field_simp [hDne]
    ring


  unfold exponentPrefix q8792_fixedSlope
  first | exact (h1.sub h2).add h3 | (have hsimpa_aux := (h1.sub h2).add h3; simp at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := (h1.sub h2).add h3; simp at hsimpa_aux ⊢; exact hsimpa_aux) | simpa using (h1.sub h2).add h3


private lemma q8792_fixedCubic_hasDerivAt
    (a : ℝ) (ha : 0 < a) (x : ℝ) :
    HasDerivAt
      (fun y : ℝ => cubicApprox a y)
      (cubicApprox a x * q8792_fixedSlope a x) x := by
  have hE := q8792_fixedExponent_hasDerivAt a ha x
  have hExp := hE.exp
  unfold cubicApprox
  have h := hExp.const_mul (leadingFactor a)
  convert h using 1 <;> (try rfl) <;> ring


private lemma q8792_shiftExponent_hasDerivAt
    (a : ℝ) (ha : 0 < a) (x : ℝ) :
    HasDerivAt
      (fun y : ℝ =>
        exponentPrefix (q8792_shiftP a y) y)
      (q8792_shiftExponentSlope a x) x := by
  have hc1 := q8792_shiftC1_hasDerivAt a ha x
  have hc2 := q8792_shiftC2_hasDerivAt a ha x
  have hc3 := q8792_shiftC3_hasDerivAt a ha x


  have hx : HasDerivAt (fun y : ℝ => y) 1 x :=
    hasDerivAt_id x


  have hx2 :
      HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
    have h := hx.pow 2
    convert h using 1 <;> (try rfl) <;> ring


  have hx3 :
      HasDerivAt (fun y : ℝ => y ^ 3) (3 * x ^ 2) x := by
    have h := hx.pow 3
    convert h using 1 <;> (try rfl) <;> ring


  have h1 :
      HasDerivAt
        (fun y : ℝ => q8792_shiftC1 a y * y)
        (q8792_shiftC1D a x * x +
          q8792_shiftC1 a x) x := by
    have h := hc1.mul hx
    convert h using 1 <;> (try rfl) <;> ring


  have h2 :
      HasDerivAt
        (fun y : ℝ => q8792_shiftC2 a y * y ^ 2)
        (q8792_shiftC2D a x * x ^ 2 +
          q8792_shiftC2 a x * (2 * x)) x := by
    have h := hc2.mul hx2
    convert h using 1 <;> (try rfl) <;> ring


  have h3 :
      HasDerivAt
        (fun y : ℝ => q8792_shiftC3 a y * y ^ 3)
        (q8792_shiftC3D a x * x ^ 3 +
          q8792_shiftC3 a x * (3 * x ^ 2)) x := by
    have h := hc3.mul hx3
    convert h using 1 <;> (try rfl) <;> ring


  have hsum := (h1.sub h2).add h3
  convert hsum using 1 <;> (try rfl)
  · funext y
    simp only [exponentPrefix, q8792_shiftC1, q8792_shiftC2, q8792_shiftC3,
      q8792_shiftD, Pi.add_apply, Pi.sub_apply]
    ring


private lemma q8792_shiftLeading_hasDerivAt
    (a : ℝ) (ha : 0 < a) (x : ℝ) :
    HasDerivAt
      (fun y : ℝ =>
        leadingFactor (q8792_shiftP a y))
      (leadingFactor (q8792_shiftP a x) *
        q8792_shiftLeadSlope a x) x := by
  have hp := q8792_shiftP_hasDerivAt a x
  have hD := q8792_shiftD_hasDerivAt a x
  have hDpos := q8792_shiftD_pos a ha x
  have hDne : q8792_shiftD a x ≠ 0 := hDpos.ne'


  have hspos :
      0 < Real.sqrt (q8792_shiftD a x) :=
    Real.sqrt_pos.2 hDpos


  have hsne :
      Real.sqrt (q8792_shiftD a x) ≠ 0 :=
    hspos.ne'


  have hs1ne :
      1 + Real.sqrt (q8792_shiftD a x) ≠ 0 := by
    linarith


  have hsqrt :
      HasDerivAt
        (fun y : ℝ =>
          Real.sqrt (q8792_shiftD a y))
        ((1 / (2 * Real.sqrt (q8792_shiftD a x))) *
          (-4 * q8792_shiftP a x)) x := by
    have houter :
        HasDerivAt Real.sqrt
          (1 / (2 * Real.sqrt (q8792_shiftD a x)))
          (q8792_shiftD a x) :=
      Real.hasDerivAt_sqrt hDne
    exact houter.comp x hD


  have hden :
      HasDerivAt
        (fun y : ℝ =>
          1 + Real.sqrt (q8792_shiftD a y))
        ((1 / (2 * Real.sqrt (q8792_shiftD a x))) *
          (-4 * q8792_shiftP a x)) x := by
    simpa using hsqrt.const_add 1


  have htwo :
      HasDerivAt (fun _ : ℝ => (2 : ℝ)) 0 x :=
    hasDerivAt_const x 2


  have hraw := htwo.div hden hs1ne


  unfold leadingFactor q8792_shiftLeadSlope
  convert hraw using 1 <;> (try rfl)
  simp only [q8792_shiftD]
  field_simp [hsne, hs1ne]
  ring


private lemma q8792_shiftCubic_hasDerivAt
    (a : ℝ) (ha : 0 < a) (x : ℝ) :
    HasDerivAt
      (fun y : ℝ =>
        cubicApprox (q8792_shiftP a y) y)
      (cubicApprox (q8792_shiftP a x) x *
        q8792_shiftSlope a x) x := by
  have hlead := q8792_shiftLeading_hasDerivAt a ha x
  have hE := q8792_shiftExponent_hasDerivAt a ha x
  have hExp := hE.exp
  have h := hlead.mul hExp
  unfold cubicApprox q8792_shiftSlope
  convert h using 1 <;> (try rfl) <;> ring


private lemma q8792_inverseCubicResidual_hasDerivAt
    (a : ℝ) (ha : 0 < a) (x : ℝ) :
    HasDerivAt
      (inverseCubicResidual a)
      (q8792_g1 a x) x := by
  have hCfixed := q8792_fixedCubic_hasDerivAt a ha x
  have hCshift := q8792_shiftCubic_hasDerivAt a ha x


  have hCne : cubicApprox a x ≠ 0 :=
    (cubicApprox_pos a x).ne'


  have hp := q8792_shiftP_hasDerivAt a x
  have hpne : q8792_shiftP a x ≠ 0 :=
    (q8792_shiftP_pos a ha x).ne'


  have hone :
      HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 x :=
    hasDerivAt_const x 1


  have hrecipRaw :=
    hone.div hCfixed hCne


  have hrecip :
      HasDerivAt
        (fun y : ℝ => 1 / cubicApprox a y)
        (-(q8792_fixedSlope a x / cubicApprox a x)) x := by
    convert hrecipRaw using 1 <;> (try rfl)
    field_simp [hCne]
    ring


  have hnum :
      HasDerivAt
        (fun y : ℝ => 1 / cubicApprox a y - 1)
        (-(q8792_fixedSlope a x / cubicApprox a x)) x := by
    simpa using hrecip.sub_const 1


  have hinverseRaw :=
    hnum.div hp hpne


  have hinverse :
      HasDerivAt
        (fun y : ℝ =>
          inverseStep
            (q8792_shiftP a y)
            (cubicApprox a y))
        (q8792_inverseSlope a x) x := by
    unfold inverseStep q8792_inverseSlope
    convert hinverseRaw using 1 <;> (try rfl)
    field_simp [hCne, hpne]
    ring


  unfold inverseCubicResidual q8792_g1
  first | exact hinverse.sub hCshift | (have hsimpa_aux := hinverse.sub hCshift; simp [q8792_shiftP] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hinverse.sub hCshift; simp [q8792_shiftP] at hsimpa_aux ⊢; exact hsimpa_aux) | simpa [q8792_shiftP] using hinverse.sub hCshift


private lemma q8792_fixedSlope_zero
    (a : ℝ) :
    q8792_fixedSlope a 0 = a / (1 + 4 * a) := by
  simp [q8792_fixedSlope]


private lemma q8792_fixedSlope_hasDerivAt_zero
    (a : ℝ) (ha : 0 < a) :
    HasDerivAt
      (q8792_fixedSlope a)
      (-(a * (1 - a) /
        Real.rpow (1 + 4 * a) (5 / 2 : ℝ))) 0 := by
  have hDpos : 0 < 1 + 4 * a := by
    nlinarith
  have hDne : 1 + 4 * a ≠ 0 := hDpos.ne'
  have hRne :
      Real.rpow (1 + 4 * a) (5 / 2 : ℝ) ≠ 0 :=
    (Real.rpow_pos_of_pos hDpos (5 / 2 : ℝ)).ne'


  have hx : HasDerivAt (fun x : ℝ => x) 1 0 :=
    hasDerivAt_id 0


  have hx2 :
      HasDerivAt (fun x : ℝ => x ^ 2) 0 0 := by
    first | exact hx.pow 2 | (have hsimpa_aux := hx.pow 2; simp at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hx.pow 2; simp at hsimpa_aux ⊢; exact hsimpa_aux) | simpa using hx.pow 2


  have hconst :
      HasDerivAt
        (fun _ : ℝ => a / (1 + 4 * a))
        0 0 :=
    hasDerivAt_const 0 _


  have hlin :
      HasDerivAt
        (fun x : ℝ =>
          a * (1 - a) * x /
            Real.rpow (1 + 4 * a) (5 / 2 : ℝ))
        (a * (1 - a) /
          Real.rpow (1 + 4 * a) (5 / 2 : ℝ)) 0 := by
    simpa using
      ((hx.const_mul (a * (1 - a))).div_const
        (Real.rpow (1 + 4 * a) (5 / 2 : ℝ)))


  have hquad :
      HasDerivAt
        (fun x : ℝ =>
          a * (1 - a) * (1 - 14 * a) * x ^ 2 /
            (2 * (1 + 4 * a) ^ 4))
        0 0 := by
    simpa using
      ((hx2.const_mul
        (a * (1 - a) * (1 - 14 * a))).div_const
          (2 * (1 + 4 * a) ^ 4))


  unfold q8792_fixedSlope
  convert (hconst.sub hlin).add hquad using 1 <;> (try rfl)
  field_simp [hDne, hRne]
  ring


private lemma q8792_shiftExponentSlope_zero
    (a : ℝ) :
    q8792_shiftExponentSlope a 0 =
      a / (1 + 4 * a) := by
  simp [q8792_shiftExponentSlope, q8792_shiftC1,
    q8792_shiftP, q8792_shiftD]


private lemma q8792_shiftExponentSlope_hasDerivAt_zero
    (a : ℝ) (ha : 0 < a) :
    HasDerivAt
      (q8792_shiftExponentSlope a)
      (-2 * a / (1 + 4 * a) ^ 2 -
        a * (1 - a) /
          Real.rpow (1 + 4 * a) (5 / 2 : ℝ)) 0 := by
  rcases q8792_shiftCoeffs_contDiff a ha with
    ⟨hc1S, hc2S, hc3S⟩


  have hc1D_eq :
      deriv (q8792_shiftC1 a) = q8792_shiftC1D a := by
    funext x
    exact (q8792_shiftC1_hasDerivAt a ha x).deriv


  have hc2D_eq :
      deriv (q8792_shiftC2 a) = q8792_shiftC2D a := by
    funext x
    exact (q8792_shiftC2_hasDerivAt a ha x).deriv


  have hc3D_eq :
      deriv (q8792_shiftC3 a) = q8792_shiftC3D a := by
    funext x
    exact (q8792_shiftC3_hasDerivAt a ha x).deriv


  have hc1C2 : ContDiff ℝ 2 (q8792_shiftC1 a) :=
    hc1S.of_le (by simp)
  have hc2C2 : ContDiff ℝ 2 (q8792_shiftC2 a) :=
    hc2S.of_le (by simp)
  have hc3C2 : ContDiff ℝ 2 (q8792_shiftC3 a) :=
    hc3S.of_le (by simp)


  have hc1DDiff : Differentiable ℝ (q8792_shiftC1D a) := by
    rw [← hc1D_eq]
    exact hc1C2.differentiable_deriv_two


  have hc2DDiff : Differentiable ℝ (q8792_shiftC2D a) := by
    rw [← hc2D_eq]
    exact hc2C2.differentiable_deriv_two


  have hc3DDiff : Differentiable ℝ (q8792_shiftC3D a) := by
    rw [← hc3D_eq]
    exact hc3C2.differentiable_deriv_two


  have hc1d0 :
      HasDerivAt
        (q8792_shiftC1D a)
        (deriv (q8792_shiftC1D a) 0) 0 :=
    hc1DDiff.differentiableAt.hasDerivAt


  have hc2d0 :
      HasDerivAt
        (q8792_shiftC2D a)
        (deriv (q8792_shiftC2D a) 0) 0 :=
    hc2DDiff.differentiableAt.hasDerivAt


  have hc3d0 :
      HasDerivAt
        (q8792_shiftC3D a)
        (deriv (q8792_shiftC3D a) 0) 0 :=
    hc3DDiff.differentiableAt.hasDerivAt


  have hc1 :=
    q8792_shiftC1_hasDerivAt a ha 0
  have hc2 :=
    q8792_shiftC2_hasDerivAt a ha 0
  have hc3 :=
    q8792_shiftC3_hasDerivAt a ha 0


  have hx : HasDerivAt (fun x : ℝ => x) 1 0 :=
    hasDerivAt_id 0


  have hx2 :
      HasDerivAt (fun x : ℝ => x ^ 2) 0 0 := by
    first | exact hx.pow 2 | (have hsimpa_aux := hx.pow 2; simp at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hx.pow 2; simp at hsimpa_aux ⊢; exact hsimpa_aux) | simpa using hx.pow 2


  have hx3 :
      HasDerivAt (fun x : ℝ => x ^ 3) 0 0 := by
    first | exact hx.pow 3 | (have hsimpa_aux := hx.pow 3; simp at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hx.pow 3; simp at hsimpa_aux ⊢; exact hsimpa_aux) | simpa using hx.pow 3


  have h2x :
      HasDerivAt (fun x : ℝ => 2 * x) 2 0 := by
    convert hx.const_mul 2 using 1 <;> (try rfl) <;> norm_num <;> ring


  have h3x2 :
      HasDerivAt (fun x : ℝ => 3 * x ^ 2) 0 0 := by
    convert hx2.const_mul 3 using 1 <;> (try rfl) <;> norm_num <;> ring


  have hA :
      HasDerivAt
        (fun x : ℝ => q8792_shiftC1D a x * x)
        (q8792_shiftC1D a 0) 0 := by
    have h := hc1d0.mul hx
    convert h using 1 <;> (try rfl) <;> norm_num <;> ring


  have hB :
      HasDerivAt
        (fun x : ℝ => q8792_shiftC1 a x)
        (q8792_shiftC1D a 0) 0 :=
    hc1


  have hC :
      HasDerivAt
        (fun x : ℝ => q8792_shiftC2D a x * x ^ 2)
        0 0 := by
    have h := hc2d0.mul hx2
    convert h using 1 <;> (try rfl) <;> norm_num <;> ring


  have hD :
      HasDerivAt
        (fun x : ℝ => q8792_shiftC2 a x * (2 * x))
        (2 * q8792_shiftC2 a 0) 0 := by
    have h := hc2.mul h2x
    convert h using 1 <;> (try rfl) <;> norm_num <;> ring


  have hE :
      HasDerivAt
        (fun x : ℝ => q8792_shiftC3D a x * x ^ 3)
        0 0 := by
    have h := hc3d0.mul hx3
    convert h using 1 <;> (try rfl) <;> norm_num <;> ring


  have hF :
      HasDerivAt
        (fun x : ℝ => q8792_shiftC3 a x * (3 * x ^ 2))
        0 0 := by
    have h := hc3.mul h3x2
    convert h using 1 <;> (try rfl) <;> norm_num <;> ring


  have hraw :=
    ((hA.add hB).sub (hC.add hD)).add (hE.add hF)


  have hsimple :
      HasDerivAt
        (q8792_shiftExponentSlope a)
        (2 * q8792_shiftC1D a 0 -
          2 * q8792_shiftC2 a 0) 0 := by
    unfold q8792_shiftExponentSlope
    convert hraw using 1 <;> (try rfl)
    all_goals first
      | (funext x; simp only [Pi.add_apply, Pi.sub_apply]; ring)
      | ring


  have hDpos : 0 < 1 + 4 * a := by
    nlinarith
  have hDne : 1 + 4 * a ≠ 0 := hDpos.ne'
  have hRne :
      Real.rpow (1 + 4 * a) (5 / 2 : ℝ) ≠ 0 :=
    (Real.rpow_pos_of_pos hDpos (5 / 2 : ℝ)).ne'


  have hcoef :
      2 * q8792_shiftC1D a 0 -
          2 * q8792_shiftC2 a 0 =
        -2 * a / (1 + 4 * a) ^ 2 -
          a * (1 - a) /
            Real.rpow (1 + 4 * a) (5 / 2 : ℝ) := by
    simp [q8792_shiftC1D, q8792_shiftC2,
      q8792_shiftP, q8792_shiftD]
    field_simp [hDne, hRne]
    try ring


  rw [← hcoef]
  exact hsimple


/-- Lemma 17c: The second derivative of inverseCubicResidual vanishes at x = 0. -/
private lemma inverseCubicResidual_iteratedDeriv_two_zero
    (a : ℝ) (ha : 0 < a) :
    iteratedDeriv 2 (inverseCubicResidual a) 0 = 0 := by
  let s : ℝ := Real.sqrt (1 + 4 * a)


  have hDpos : 0 < 1 + 4 * a := by
    nlinarith


  have hDne : 1 + 4 * a ≠ 0 :=
    hDpos.ne'


  have hspos : 0 < s := by
    dsimp [s]
    exact Real.sqrt_pos.2 hDpos


  have hsne : s ≠ 0 :=
    hspos.ne'


  have hs1ne : 1 + s ≠ 0 := by
    linarith


  have hsquare : s ^ 2 = 1 + 4 * a := by
    dsimp [s]
    exact Real.sq_sqrt hDpos.le


  have hs21 : s ^ 2 - 1 ≠ 0 := by
    nlinarith [hsquare]


  have hlfpos : 0 < leadingFactor a :=
    leadingFactor_pos a


  have hlfne : leadingFactor a ≠ 0 :=
    hlfpos.ne'


  let A : ℝ :=
    a / (1 + 4 * a)


  let B : ℝ :=
    a * (1 - a) /
      Real.rpow (1 + 4 * a) (5 / 2 : ℝ)


  let KL : ℝ :=
    -2 * a / (s * (1 + s)) +
      4 * a ^ 2 * (1 + 2 * s) /
        (s ^ 3 * (1 + s) ^ 2)


  let K : ℝ :=
    2 * a / (s * (1 + s)) + A


  let Kp : ℝ :=
    KL - 2 * a / (1 + 4 * a) ^ 2 - B


  let I2 : ℝ :=
    (((B + (1 - A) ^ 2) / leadingFactor a) - 1) / a


  have hderiv :
      deriv (inverseCubicResidual a) = q8792_g1 a := by
    funext x
    exact
      (q8792_inverseCubicResidual_hasDerivAt a ha x).deriv


  have hFixedSlope0 :
      q8792_fixedSlope a 0 = A := by
    dsimp [A]
    exact q8792_fixedSlope_zero a


  have hFixedSlopeD :
      HasDerivAt (q8792_fixedSlope a) (-B) 0 := by
    dsimp [B]
    exact q8792_fixedSlope_hasDerivAt_zero a ha


  have hES0 :
      q8792_shiftExponentSlope a 0 = A := by
    dsimp [A]
    exact q8792_shiftExponentSlope_zero a


  have hp0 :
      HasDerivAt (q8792_shiftP a) (-a) 0 := by
    simpa [q8792_shiftP] using
      q8792_shiftP_hasDerivAt a 0


  have hD0 :
      HasDerivAt (q8792_shiftD a) (-4 * a) 0 := by
    simpa [q8792_shiftP] using
      q8792_shiftD_hasDerivAt a 0


  have hsqrt0 :
      HasDerivAt
        (fun x : ℝ =>
          Real.sqrt (q8792_shiftD a x))
        ((1 / (2 * s)) * (-4 * a)) 0 := by
    have houter :
        HasDerivAt Real.sqrt
          (1 / (2 * s))
          (q8792_shiftD a 0) := by
      have hD0ne :
          q8792_shiftD a 0 ≠ 0 := by
        simpa [q8792_shiftD, q8792_shiftP] using hDne
      have h :=
        Real.hasDerivAt_sqrt hD0ne
      simpa [s, q8792_shiftD, q8792_shiftP] using h
    exact houter.comp 0 hD0


  have hleadDen0 :
      HasDerivAt
        (fun x : ℝ =>
          Real.sqrt (q8792_shiftD a x) *
            (1 + Real.sqrt (q8792_shiftD a x)))
        (((1 / (2 * s)) * (-4 * a)) * (1 + s) +
          s * ((1 / (2 * s)) * (-4 * a))) 0 := by
    have h :=
      hsqrt0.mul (hsqrt0.const_add 1)
    first | exact h | (have hsimpa_aux := h; simp [s, q8792_shiftD, q8792_shiftP] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := h; simp [s, q8792_shiftD, q8792_shiftP] at hsimpa_aux ⊢; exact hsimpa_aux) | simpa [s, q8792_shiftD, q8792_shiftP] using h


  have hleadDen0ne :
      s * (1 + s) ≠ 0 :=
    mul_ne_zero hsne hs1ne


  have hleadNum0 :
      HasDerivAt
        (fun x : ℝ => 2 * q8792_shiftP a x)
        (-2 * a) 0 := by
    convert hp0.const_mul 2 using 1 <;> (try rfl) <;> ring


  have hLeadD :
      HasDerivAt
        (q8792_shiftLeadSlope a)
        KL 0 := by
    have hD00 : q8792_shiftD a 0 = 1 + 4 * a := by
      simp [q8792_shiftD, q8792_shiftP]
    have hleadDen0ne' :
        Real.sqrt (q8792_shiftD a 0) *
          (1 + Real.sqrt (q8792_shiftD a 0)) ≠ 0 := by
      rw [hD00]; exact hleadDen0ne
    have hraw :=
      hleadNum0.div hleadDen0 hleadDen0ne'
    unfold q8792_shiftLeadSlope
    dsimp [KL]
    convert hraw using 1 <;> (try rfl)
    all_goals first
      | (funext x; simp [q8792_shiftD])
      | (simp [q8792_shiftD, q8792_shiftP, s]
         field_simp [hsne, hs1ne]
         ring)


  have hLead0 :
      q8792_shiftLeadSlope a 0 =
        2 * a / (s * (1 + s)) := by
    simp [q8792_shiftLeadSlope, q8792_shiftP,
      q8792_shiftD, s]


  have hESD :
      HasDerivAt
        (q8792_shiftExponentSlope a)
        (-2 * a / (1 + 4 * a) ^ 2 - B) 0 := by
    dsimp [B]
    exact q8792_shiftExponentSlope_hasDerivAt_zero a ha


  have hShiftSlope0 :
      q8792_shiftSlope a 0 = K := by
    simp [q8792_shiftSlope, hLead0, hES0, K]


  have hShiftSlopeD :
      HasDerivAt (q8792_shiftSlope a) Kp 0 := by
    unfold q8792_shiftSlope
    have h := hLeadD.add hESD
    dsimp [Kp]
    convert h using 1 <;> (try rfl) <;> ring


  have hCfixed :
      HasDerivAt
        (fun x : ℝ => cubicApprox a x)
        (leadingFactor a * A) 0 := by
    have h := q8792_fixedCubic_hasDerivAt a ha 0
    simpa [cubicApprox_at_zero, hFixedSlope0] using h


  have hCshift :
      HasDerivAt
        (fun x : ℝ =>
          cubicApprox (q8792_shiftP a x) x)
        (leadingFactor a * K) 0 := by
    have h := q8792_shiftCubic_hasDerivAt a ha 0
    simpa [q8792_shiftP, cubicApprox_at_zero,
      hShiftSlope0] using h


  have hOneSubSlope :
      HasDerivAt
        (fun x : ℝ => 1 - q8792_fixedSlope a x)
        B 0 := by
    simpa [sub_eq_add_neg] using
      hFixedSlopeD.neg.const_add 1


  have hUdivCraw :=
    hOneSubSlope.div hCfixed
      (by rw [cubicApprox_at_zero]; exact hlfne)


  have hUdivC :
      HasDerivAt
        (fun x : ℝ =>
          (1 - q8792_fixedSlope a x) /
            cubicApprox a x)
        ((B - A * (1 - A)) / leadingFactor a) 0 := by
    convert hUdivCraw using 1 <;> (try rfl)
    simp only [hFixedSlope0, cubicApprox_at_zero]
    field_simp [hlfne]
    try ring


  have hNumInvSlope :
      HasDerivAt
        (fun x : ℝ =>
          (1 - q8792_fixedSlope a x) /
              cubicApprox a x - 1)
        ((B - A * (1 - A)) / leadingFactor a) 0 := by
    simpa using hUdivC.sub_const 1


  have hInvSlopeRaw :=
    hNumInvSlope.div hp0
      (by simp [q8792_shiftP]; exact ha.ne')


  have hInvSlope :
      HasDerivAt
        (q8792_inverseSlope a)
        I2 0 := by
    unfold q8792_inverseSlope
    dsimp [I2]
    convert hInvSlopeRaw using 1 <;> (try rfl)
    simp only [hFixedSlope0, cubicApprox_at_zero,
      q8792_shiftP, neg_zero, Real.exp_zero, mul_one]
    field_simp [ha.ne', hlfne]
    ring


  have hShiftProduct :
      HasDerivAt
        (fun x : ℝ =>
          cubicApprox (q8792_shiftP a x) x *
            q8792_shiftSlope a x)
        (leadingFactor a * (K ^ 2 + Kp)) 0 := by
    have h := hCshift.mul hShiftSlopeD
    have hc0 : cubicApprox (q8792_shiftP a 0) 0 = leadingFactor a := by
      simp only [q8792_shiftP, neg_zero, Real.exp_zero, mul_one,
        cubicApprox_at_zero]
    convert h using 1 <;> (try rfl)
    rw [hShiftSlope0, hc0]
    ring


  have hG1 :
      HasDerivAt
        (q8792_g1 a)
        (I2 - leadingFactor a * (K ^ 2 + Kp)) 0 := by
    unfold q8792_g1
    exact hInvSlope.sub hShiftProduct


  have hval :
      I2 - leadingFactor a * (K ^ 2 + Kp) = 0 := by
    dsimp [I2, K, Kp, KL, A, B]
    have h5 : (1 + 4 * a) ^ (5 / 2 : ℝ) = Real.sqrt (1 + 4 * a) ^ 5 :=
      rpow_five_halves_eq_sqrt_pow_five a ha
    rw [h5]
    unfold leadingFactor
    simp only [show Real.sqrt (1 + 4 * a) = s from rfl]
    have hA : a = (s ^ 2 - 1) / 4 := by
      linarith [hsquare]
    rw [hA]
    field_simp [hsne, hs1ne, hs21]
    ring


  have hG10 :
      HasDerivAt (q8792_g1 a) 0 0 := by
    rw [hval] at hG1
    exact hG1


  rw [show (2 : ℕ) = 1 + 1 by norm_num,
    iteratedDeriv_succ, iteratedDeriv_one, hderiv]
  exact hG10.deriv


/-- Lemma 17d: The third derivative of inverseCubicResidual vanishes at x = 0. -/
private noncomputable def q8801_fixedSlopeD (a x : ℝ) : ℝ :=
  -(a * (1 - a) /
      Real.rpow (1 + 4 * a) (5 / 2 : ℝ)) +
    a * (1 - a) * (1 - 14 * a) * x /
      (1 + 4 * a) ^ 4

private noncomputable def q8801_fixedSlopeDD (a : ℝ) : ℝ :=
  a * (1 - a) * (1 - 14 * a) / (1 + 4 * a) ^ 4

private noncomputable def q8801_fixedQuot (a x : ℝ) : ℝ :=
  (1 - q8792_fixedSlope a x) / cubicApprox a x

private noncomputable def q8801_fixedQuotD (a x : ℝ) : ℝ :=
  (-q8801_fixedSlopeD a x -
      (1 - q8792_fixedSlope a x) * q8792_fixedSlope a x) /
    cubicApprox a x

private noncomputable def q8801_fixedQuotDD (a x : ℝ) : ℝ :=
  ((-q8801_fixedSlopeDD a +
        (2 * q8792_fixedSlope a x - 1) *
          q8801_fixedSlopeD a x) -
      (-q8801_fixedSlopeD a x -
        (1 - q8792_fixedSlope a x) * q8792_fixedSlope a x) *
          q8792_fixedSlope a x) /
    cubicApprox a x

private noncomputable def q8801_inverseSlopeD (a x : ℝ) : ℝ :=
  (q8801_fixedQuotD a x + q8801_fixedQuot a x - 1) /
    q8792_shiftP a x

private noncomputable def q8801_inverseSlopeDD (a x : ℝ) : ℝ :=
  (q8801_fixedQuotDD a x +
      2 * q8801_fixedQuotD a x +
      q8801_fixedQuot a x - 1) /
    q8792_shiftP a x

private noncomputable def q8801_shiftC1DD (a x : ℝ) : ℝ :=
  q8792_shiftP a x * (1 - 4 * q8792_shiftP a x) /
    q8792_shiftD a x ^ 3

private noncomputable def q8801_shiftC2D (a x : ℝ) : ℝ :=
  -(q8792_shiftP a x *
      (1 - 8 * q8792_shiftP a x + 2 * q8792_shiftP a x ^ 2)) /
    (2 * Real.sqrt (q8792_shiftD a x) ^ 7)

private noncomputable def q8801_shiftC2DD (a x : ℝ) : ℝ :=
  q8792_shiftP a x *
      (1 - 26 * q8792_shiftP a x +
        54 * q8792_shiftP a x ^ 2 -
        4 * q8792_shiftP a x ^ 3) /
    (2 * Real.sqrt (q8792_shiftD a x) ^ 9)

private noncomputable def q8801_shiftC3D (a x : ℝ) : ℝ :=
  -(q8792_shiftP a x *
      (1 - 42 * q8792_shiftP a x +
        162 * q8792_shiftP a x ^ 2 -
        56 * q8792_shiftP a x ^ 3)) /
    (6 * q8792_shiftD a x ^ 5)

private noncomputable def q8801_shiftC3DD (a x : ℝ) : ℝ :=
  q8792_shiftP a x *
      (1 - 100 * q8792_shiftP a x +
        990 * q8792_shiftP a x ^ 2 -
        1520 * q8792_shiftP a x ^ 3 +
        224 * q8792_shiftP a x ^ 4) /
    (6 * q8792_shiftD a x ^ 6)

private noncomputable def q8801_shiftExponentSlopeD (a x : ℝ) : ℝ :=
  q8801_shiftC1DD a x * x +
      2 * q8792_shiftC1D a x -
    (q8801_shiftC2DD a x * x ^ 2 +
      4 * q8792_shiftC2D a x * x +
      2 * q8792_shiftC2 a x) +
    (q8801_shiftC3DD a x * x ^ 3 +
      6 * q8792_shiftC3D a x * x ^ 2 +
      6 * q8792_shiftC3 a x * x)

private noncomputable def q8801_shiftLeadSlopeD (a x : ℝ) : ℝ :=
  -q8792_shiftP a x /
    Real.sqrt (q8792_shiftD a x) ^ 3

private noncomputable def q8801_shiftLeadSlopeDD (a x : ℝ) : ℝ :=
  q8792_shiftP a x * (1 - 2 * q8792_shiftP a x) /
    Real.sqrt (q8792_shiftD a x) ^ 5

private noncomputable def q8801_shiftSlopeD (a x : ℝ) : ℝ :=
  q8801_shiftLeadSlopeD a x + q8801_shiftExponentSlopeD a x

private noncomputable def q8801_g2 (a x : ℝ) : ℝ :=
  q8801_inverseSlopeD a x -
    cubicApprox (q8792_shiftP a x) x *
      (q8792_shiftSlope a x ^ 2 + q8801_shiftSlopeD a x)

private lemma q8801_rpow_three_halves_eq_sqrt_pow_three
    (b : ℝ) (hb : 0 < b) :
    Real.rpow (1 + 4 * b) (3 / 2 : ℝ) =
      Real.sqrt (1 + 4 * b) ^ 3 := by
  have hbase : 0 ≤ 1 + 4 * b := by
    nlinarith
  simpa using
    (Real.rpow_div_two_eq_sqrt
      (x := 1 + 4 * b) (3 : ℝ) hbase)

private lemma q8801_fixedSlope_hasDerivAt
    (a : ℝ) (ha : 0 < a) (x : ℝ) :
    HasDerivAt (q8792_fixedSlope a)
      (q8801_fixedSlopeD a x) x := by
  have hDpos : 0 < 1 + 4 * a := by
    nlinarith
  have hDne : 1 + 4 * a ≠ 0 := hDpos.ne'
  have hx : HasDerivAt (fun y : ℝ => y) 1 x :=
    hasDerivAt_id x
  have hx2 :
      HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
    have h := hx.pow 2
    convert h using 1 <;> (try rfl) <;> ring
  have h0 :
      HasDerivAt
        (fun _ : ℝ => a / (1 + 4 * a)) 0 x :=
    hasDerivAt_const x _
  have h1 :
      HasDerivAt
        (fun y : ℝ =>
          a * (1 - a) * y /
            Real.rpow (1 + 4 * a) (5 / 2 : ℝ))
        (a * (1 - a) /
          Real.rpow (1 + 4 * a) (5 / 2 : ℝ)) x := by
    simpa using
      ((hx.const_mul (a * (1 - a))).div_const
        (Real.rpow (1 + 4 * a) (5 / 2 : ℝ)))
  have h2raw :=
    (hx2.const_mul (a * (1 - a) * (1 - 14 * a))).div_const
      (2 * (1 + 4 * a) ^ 4)
  have h2 :
      HasDerivAt
        (fun y : ℝ =>
          a * (1 - a) * (1 - 14 * a) * y ^ 2 /
            (2 * (1 + 4 * a) ^ 4))
        (a * (1 - a) * (1 - 14 * a) * x /
          (1 + 4 * a) ^ 4) x := by
    convert h2raw using 1 <;> (try rfl)
    field_simp [hDne]
  unfold q8792_fixedSlope q8801_fixedSlopeD
  convert (h0.sub h1).add h2 using 1 <;> (try rfl) <;> ring

private lemma q8801_fixedSlopeD_hasDerivAt
    (a : ℝ) (x : ℝ) :
    HasDerivAt (q8801_fixedSlopeD a)
      (q8801_fixedSlopeDD a) x := by
  have hx : HasDerivAt (fun y : ℝ => y) 1 x :=
    hasDerivAt_id x
  have h0 :
      HasDerivAt
        (fun _ : ℝ =>
          -(a * (1 - a) /
            Real.rpow (1 + 4 * a) (5 / 2 : ℝ))) 0 x :=
    hasDerivAt_const x _
  have h1 :
      HasDerivAt
        (fun y : ℝ =>
          a * (1 - a) * (1 - 14 * a) * y /
            (1 + 4 * a) ^ 4)
        (a * (1 - a) * (1 - 14 * a) /
          (1 + 4 * a) ^ 4) x := by
    simpa using
      ((hx.const_mul
        (a * (1 - a) * (1 - 14 * a))).div_const
          ((1 + 4 * a) ^ 4))
  unfold q8801_fixedSlopeD q8801_fixedSlopeDD
  convert h0.add h1 using 1 <;> (try rfl) <;> (try field_simp) <;> ring

private lemma q8801_fixedQuot_hasDerivAt
    (a : ℝ) (ha : 0 < a) (x : ℝ) :
    HasDerivAt (q8801_fixedQuot a)
      (q8801_fixedQuotD a x) x := by
  have hF := q8801_fixedSlope_hasDerivAt a ha x
  have hC := q8792_fixedCubic_hasDerivAt a ha x
  have hCne : cubicApprox a x ≠ 0 :=
    (cubicApprox_pos a x).ne'
  have hnum :
      HasDerivAt
        (fun y : ℝ => 1 - q8792_fixedSlope a y)
        (-q8801_fixedSlopeD a x) x := by
    simpa [sub_eq_add_neg] using hF.neg.const_add 1
  have hraw := hnum.div hC hCne
  unfold q8801_fixedQuot q8801_fixedQuotD
  convert hraw using 1 <;> (try rfl) <;> field_simp [hCne]

private lemma q8801_fixedQuotD_hasDerivAt
    (a : ℝ) (ha : 0 < a) (x : ℝ) :
    HasDerivAt (q8801_fixedQuotD a)
      (q8801_fixedQuotDD a x) x := by
  have hF := q8801_fixedSlope_hasDerivAt a ha x
  have hFd := q8801_fixedSlopeD_hasDerivAt a x
  have hC := q8792_fixedCubic_hasDerivAt a ha x
  have hCne : cubicApprox a x ≠ 0 :=
    (cubicApprox_pos a x).ne'
  have hOneSub :
      HasDerivAt
        (fun y : ℝ => 1 - q8792_fixedSlope a y)
        (-q8801_fixedSlopeD a x) x := by
    simpa [sub_eq_add_neg] using hF.neg.const_add 1
  have hNraw :=
    hFd.neg.sub (hOneSub.mul hF)
  have hN :
      HasDerivAt
        (fun y : ℝ =>
          -q8801_fixedSlopeD a y -
            (1 - q8792_fixedSlope a y) *
              q8792_fixedSlope a y)
        (-q8801_fixedSlopeDD a +
          (2 * q8792_fixedSlope a x - 1) *
            q8801_fixedSlopeD a x) x := by
    convert hNraw using 1 <;> (try rfl) <;> ring
  have hraw := hN.div hC hCne
  unfold q8801_fixedQuotD q8801_fixedQuotDD
  convert hraw using 1 <;> (try rfl) <;> field_simp [hCne]

private lemma q8801_inverseSlope_hasDerivAt
    (a : ℝ) (ha : 0 < a) (x : ℝ) :
    HasDerivAt (q8792_inverseSlope a)
      (q8801_inverseSlopeD a x) x := by
  have hQ := q8801_fixedQuot_hasDerivAt a ha x
  have hp := q8792_shiftP_hasDerivAt a x
  have hpne : q8792_shiftP a x ≠ 0 :=
    (q8792_shiftP_pos a ha x).ne'
  have hnum :
      HasDerivAt
        (fun y : ℝ => q8801_fixedQuot a y - 1)
        (q8801_fixedQuotD a x) x := by
    simpa using hQ.sub_const 1
  have hraw := hnum.div hp hpne
  unfold q8792_inverseSlope q8801_inverseSlopeD
  convert hraw using 1 <;> (try rfl) <;> (try field_simp [hpne]) <;> (try funext y; simp [q8801_fixedQuot]) <;> (try ring)

private lemma q8801_inverseSlopeD_hasDerivAt
    (a : ℝ) (ha : 0 < a) (x : ℝ) :
    HasDerivAt (q8801_inverseSlopeD a)
      (q8801_inverseSlopeDD a x) x := by
  have hQ := q8801_fixedQuot_hasDerivAt a ha x
  have hQd := q8801_fixedQuotD_hasDerivAt a ha x
  have hp := q8792_shiftP_hasDerivAt a x
  have hpne : q8792_shiftP a x ≠ 0 :=
    (q8792_shiftP_pos a ha x).ne'
  have hnum :
      HasDerivAt
        (fun y : ℝ =>
          q8801_fixedQuotD a y + q8801_fixedQuot a y - 1)
        (q8801_fixedQuotDD a x + q8801_fixedQuotD a x) x := by
    simpa using (hQd.add hQ).sub_const 1
  have hraw := hnum.div hp hpne
  unfold q8801_inverseSlopeD q8801_inverseSlopeDD
  convert hraw using 1 <;> (try rfl)
  field_simp [hpne]
  ring

private lemma q8801_shiftC1D_hasDerivAt
    (a : ℝ) (ha : 0 < a) (x : ℝ) :
    HasDerivAt (q8792_shiftC1D a)
      (q8801_shiftC1DD a x) x := by
  have hp := q8792_shiftP_hasDerivAt a x
  have hD := q8792_shiftD_hasDerivAt a x
  have hPpos := q8792_shiftP_pos a ha x
  have hDne : q8792_shiftD a x ≠ 0 := (q8792_shiftD_pos a ha x).ne'
  have hraw := hp.neg.div (hD.pow 2) (pow_ne_zero 2 hDne)
  have hfun : q8792_shiftC1D a = fun y => -q8792_shiftP a y / q8792_shiftD a y ^ 2 := by
    funext y; rfl
  rw [hfun]
  have hDne' : 1 + 4 * q8792_shiftP a x ≠ 0 := hDne
  convert hraw using 1 <;> (try rfl)
  simp only [Pi.pow_apply, Pi.neg_apply, q8801_shiftC1DD, q8792_shiftD] at hDne' ⊢
  field_simp
  ring

private lemma q8801_shiftC2D_eq
    (a : ℝ) (ha : 0 < a) :
    q8792_shiftC2D a = q8801_shiftC2D a := by
  funext x
  let r : ℝ := Real.sqrt (q8792_shiftD a x)
  have hPpos := q8792_shiftP_pos a ha x
  have hDpos := q8792_shiftD_pos a ha x
  have hrpos : 0 < r := by
    dsimp [r]
    exact Real.sqrt_pos.2 hDpos
  have hrne : r ≠ 0 := hrpos.ne'
  have hsquare : r ^ 2 = q8792_shiftD a x := by
    dsimp [r]
    exact Real.sq_sqrt hDpos.le
  have hP :
      q8792_shiftP a x = (r ^ 2 - 1) / 4 := by
    unfold q8792_shiftD at hsquare
    nlinarith
  have h5 :
      Real.rpow (q8792_shiftD a x) (5 / 2 : ℝ) = r ^ 5 := by
    have h :=
      rpow_five_halves_eq_sqrt_pow_five
        (q8792_shiftP a x) hPpos
    simpa [q8792_shiftD, r] using h
  have h3 :
      Real.rpow (q8792_shiftD a x) (3 / 2 : ℝ) = r ^ 3 := by
    have h :=
      q8801_rpow_three_halves_eq_sqrt_pow_three
        (q8792_shiftP a x) hPpos
    simpa [q8792_shiftD, r] using h
  have hhalf : (5 / 2 : ℝ) - 1 = 3 / 2 := by
    norm_num
  unfold q8792_shiftC2D q8801_shiftC2D
  rw [hhalf, h5, h3]
  simp only [show Real.sqrt (q8792_shiftD a x) = r from rfl]
  rw [hP]
  field_simp [hrne]
  ring

private lemma q8801_shiftC2D_hasDerivAt
    (a : ℝ) (ha : 0 < a) (x : ℝ) :
    HasDerivAt (q8792_shiftC2D a)
      (q8801_shiftC2DD a x) x := by
  rw [q8801_shiftC2D_eq a ha]
  let r : ℝ := Real.sqrt (q8792_shiftD a x)
  have hp := q8792_shiftP_hasDerivAt a x
  have hD := q8792_shiftD_hasDerivAt a x
  have hDpos := q8792_shiftD_pos a ha x
  have hDne : q8792_shiftD a x ≠ 0 := hDpos.ne'
  have hrpos : 0 < r := by
    dsimp [r]
    exact Real.sqrt_pos.2 hDpos
  have hrne : r ≠ 0 := hrpos.ne'
  have hsquare : r ^ 2 = q8792_shiftD a x := by
    dsimp [r]
    exact Real.sq_sqrt hDpos.le
  have hP :
      q8792_shiftP a x = (r ^ 2 - 1) / 4 := by
    unfold q8792_shiftD at hsquare
    nlinarith
  have hp2 := hp.pow 2
  have hpoly :
      HasDerivAt
        (fun y : ℝ =>
          1 - 8 * q8792_shiftP a y +
            2 * q8792_shiftP a y ^ 2)
        (8 * q8792_shiftP a x -
          4 * q8792_shiftP a x ^ 2) x := by
    have hA :=
      (hp.const_mul 8).neg.const_add 1
    have hB := hp2.const_mul 2
    convert hA.add hB using 1 <;> (try rfl) <;> ring
  have hnum :
      HasDerivAt
        (fun y : ℝ =>
          -(q8792_shiftP a y *
            (1 - 8 * q8792_shiftP a y +
              2 * q8792_shiftP a y ^ 2)))
        (q8792_shiftP a x *
          (1 - 16 * q8792_shiftP a x +
            6 * q8792_shiftP a x ^ 2)) x := by
    have h := hp.neg.mul hpoly
    convert h using 1 <;> (try rfl)
    · funext y; simp only [Pi.mul_apply, Pi.neg_apply]; ring
    · simp only [Pi.neg_apply]; ring
  have hsqrt :
      HasDerivAt
        (fun y : ℝ => Real.sqrt (q8792_shiftD a y))
        ((1 / (2 * r)) * (-4 * q8792_shiftP a x)) x := by
    have houter :
        HasDerivAt Real.sqrt
          (1 / (2 * r)) (q8792_shiftD a x) := by
      have h := Real.hasDerivAt_sqrt hDne
      simpa [r] using h
    exact houter.comp x hD
  have hden :
      HasDerivAt
        (fun y : ℝ =>
          2 * Real.sqrt (q8792_shiftD a y) ^ 7)
        (2 *
          (7 * r ^ 6 *
            ((1 / (2 * r)) * (-4 * q8792_shiftP a x)))) x := by
    have h := (hsqrt.pow 7).const_mul 2
    simpa [r] using h
  have hdenne :
      2 * Real.sqrt (q8792_shiftD a x) ^ 7 ≠ 0 := by
    exact mul_ne_zero (by norm_num)
      (pow_ne_zero 7 hrne)
  have hraw := hnum.div hden hdenne
  unfold q8801_shiftC2D q8801_shiftC2DD
  convert hraw using 1 <;> (try rfl)
  simp only [show Real.sqrt (q8792_shiftD a x) = r from rfl]
  rw [hP]
  field_simp [hrne]
  ring

private lemma q8801_shiftC3D_eq
    (a : ℝ) (ha : 0 < a) :
    q8792_shiftC3D a = q8801_shiftC3D a := by
  funext x
  have hPpos := q8792_shiftP_pos a ha x
  have hbaseNe :
      1 + 4 * q8792_shiftP a x ≠ 0 := by
    nlinarith
  unfold q8792_shiftC3D q8801_shiftC3D q8792_shiftD
  field_simp [hbaseNe]
  ring

private lemma q8801_shiftC3D_hasDerivAt
    (a : ℝ) (ha : 0 < a) (x : ℝ) :
    HasDerivAt (q8792_shiftC3D a)
      (q8801_shiftC3DD a x) x := by
  rw [q8801_shiftC3D_eq a ha]
  have hp := q8792_shiftP_hasDerivAt a x
  have hD := q8792_shiftD_hasDerivAt a x
  have hPpos := q8792_shiftP_pos a ha x
  have hbaseNe :
      1 + 4 * q8792_shiftP a x ≠ 0 := by
    nlinarith
  have hp2 := hp.pow 2
  have hp3 := hp.pow 3
  have hpoly :
      HasDerivAt
        (fun y : ℝ =>
          1 - 42 * q8792_shiftP a y +
            162 * q8792_shiftP a y ^ 2 -
            56 * q8792_shiftP a y ^ 3)
        (42 * q8792_shiftP a x -
          324 * q8792_shiftP a x ^ 2 +
          168 * q8792_shiftP a x ^ 3) x := by
    have hA :=
      (hp.const_mul 42).neg.const_add 1
    have hB := hp2.const_mul 162
    have hC := (hp3.const_mul 56).neg
    convert (hA.add hB).add hC using 1 <;> (try rfl) <;> ring
  have hnum :
      HasDerivAt
        (fun y : ℝ =>
          -(q8792_shiftP a y *
            (1 - 42 * q8792_shiftP a y +
              162 * q8792_shiftP a y ^ 2 -
              56 * q8792_shiftP a y ^ 3)))
        (q8792_shiftP a x *
          (1 - 84 * q8792_shiftP a x +
            486 * q8792_shiftP a x ^ 2 -
            224 * q8792_shiftP a x ^ 3)) x := by
    have h := hp.neg.mul hpoly
    convert h using 1 <;> (try rfl)
    · funext y; simp only [Pi.mul_apply, Pi.neg_apply]; ring
    · simp only [Pi.neg_apply]; ring
  have hden :
      HasDerivAt
        (fun y : ℝ => 6 * q8792_shiftD a y ^ 5)
        (6 *
          (5 * q8792_shiftD a x ^ 4 *
            (-4 * q8792_shiftP a x))) x := by
    have h := (hD.pow 5).const_mul 6
    convert h using 1 <;> (try rfl) <;> ring
  have hdenne :
      6 * q8792_shiftD a x ^ 5 ≠ 0 := by
    exact mul_ne_zero (by norm_num)
      (pow_ne_zero 5
        (q8792_shiftD_pos a ha x).ne')
  have hraw := hnum.div hden hdenne
  unfold q8801_shiftC3D q8801_shiftC3DD
  convert hraw using 1 <;> (try rfl)
  simp only [q8792_shiftD]
  field_simp [hbaseNe]
  ring

private lemma q8801_shiftCoeffDD_contDiff
    (a : ℝ) (ha : 0 < a) :
    ContDiff ℝ ⊤ (q8801_shiftC1DD a) ∧
    ContDiff ℝ ⊤ (q8801_shiftC2DD a) ∧
    ContDiff ℝ ⊤ (q8801_shiftC3DD a) := by
  have hp :
      ContDiff ℝ ⊤ (q8792_shiftP a) := by
    unfold q8792_shiftP
    exact contDiff_const.mul contDiff_id.neg.exp
  have hD :
      ContDiff ℝ ⊤ (q8792_shiftD a) := by
    unfold q8792_shiftD
    exact contDiff_const.add (contDiff_const.mul hp)
  have hDne :
      ∀ x : ℝ, q8792_shiftD a x ≠ 0 :=
    fun x => (q8792_shiftD_pos a ha x).ne'
  have hsqrt :
      ContDiff ℝ ⊤
        (fun x : ℝ => Real.sqrt (q8792_shiftD a x)) := by
    exact hD.sqrt hDne
  have hsqrtNe :
      ∀ x : ℝ, Real.sqrt (q8792_shiftD a x) ≠ 0 := by
    intro x
    exact (Real.sqrt_pos.2
      (q8792_shiftD_pos a ha x)).ne'

  have h4p :
      ContDiff ℝ ⊤
        (fun x : ℝ => 4 * q8792_shiftP a x) :=
    contDiff_const.mul hp
  have hpoly1 :
      ContDiff ℝ ⊤
        (fun x : ℝ => 1 - 4 * q8792_shiftP a x) :=
    contDiff_const.sub h4p
  have hn1 :
      ContDiff ℝ ⊤
        (fun x : ℝ =>
          q8792_shiftP a x *
            (1 - 4 * q8792_shiftP a x)) :=
    hp.mul hpoly1
  have hd1 :
      ContDiff ℝ ⊤
        (fun x : ℝ => q8792_shiftD a x ^ 3) :=
    hD.pow 3
  have hc1 :
      ContDiff ℝ ⊤ (q8801_shiftC1DD a) := by
    unfold q8801_shiftC1DD
    exact hn1.div hd1
      (fun x => pow_ne_zero 3 (hDne x))

  have hp2 := hp.pow 2
  have hp3 := hp.pow 3
  have h26p :
      ContDiff ℝ ⊤
        (fun x : ℝ => 26 * q8792_shiftP a x) :=
    contDiff_const.mul hp
  have h54p2 :
      ContDiff ℝ ⊤
        (fun x : ℝ => 54 * q8792_shiftP a x ^ 2) :=
    contDiff_const.mul hp2
  have h4p3 :
      ContDiff ℝ ⊤
        (fun x : ℝ => 4 * q8792_shiftP a x ^ 3) :=
    contDiff_const.mul hp3
  have hpoly2 :
      ContDiff ℝ ⊤
        (fun x : ℝ =>
          1 - 26 * q8792_shiftP a x +
            54 * q8792_shiftP a x ^ 2 -
            4 * q8792_shiftP a x ^ 3) :=
    (contDiff_const.sub h26p).add h54p2 |>.sub h4p3
  have hn2 :
      ContDiff ℝ ⊤
        (fun x : ℝ =>
          q8792_shiftP a x *
            (1 - 26 * q8792_shiftP a x +
              54 * q8792_shiftP a x ^ 2 -
              4 * q8792_shiftP a x ^ 3)) :=
    hp.mul hpoly2
  have hd2 :
      ContDiff ℝ ⊤
        (fun x : ℝ =>
          2 * Real.sqrt (q8792_shiftD a x) ^ 9) :=
    contDiff_const.mul (hsqrt.pow 9)
  have hc2 :
      ContDiff ℝ ⊤ (q8801_shiftC2DD a) := by
    unfold q8801_shiftC2DD
    exact hn2.div hd2
      (fun x =>
        mul_ne_zero (by norm_num)
          (pow_ne_zero 9 (hsqrtNe x)))

  have hp4 := hp.pow 4
  have h100p :
      ContDiff ℝ ⊤
        (fun x : ℝ => 100 * q8792_shiftP a x) :=
    contDiff_const.mul hp
  have h990p2 :
      ContDiff ℝ ⊤
        (fun x : ℝ => 990 * q8792_shiftP a x ^ 2) :=
    contDiff_const.mul hp2
  have h1520p3 :
      ContDiff ℝ ⊤
        (fun x : ℝ => 1520 * q8792_shiftP a x ^ 3) :=
    contDiff_const.mul hp3
  have h224p4 :
      ContDiff ℝ ⊤
        (fun x : ℝ => 224 * q8792_shiftP a x ^ 4) :=
    contDiff_const.mul hp4
  have hpoly3 :
      ContDiff ℝ ⊤
        (fun x : ℝ =>
          1 - 100 * q8792_shiftP a x +
            990 * q8792_shiftP a x ^ 2 -
            1520 * q8792_shiftP a x ^ 3 +
            224 * q8792_shiftP a x ^ 4) :=
    ((contDiff_const.sub h100p).add h990p2 |>.sub h1520p3).add h224p4
  have hn3 :
      ContDiff ℝ ⊤
        (fun x : ℝ =>
          q8792_shiftP a x *
            (1 - 100 * q8792_shiftP a x +
              990 * q8792_shiftP a x ^ 2 -
              1520 * q8792_shiftP a x ^ 3 +
              224 * q8792_shiftP a x ^ 4)) :=
    hp.mul hpoly3
  have hd3 :
      ContDiff ℝ ⊤
        (fun x : ℝ => 6 * q8792_shiftD a x ^ 6) :=
    contDiff_const.mul (hD.pow 6)
  have hc3 :
      ContDiff ℝ ⊤ (q8801_shiftC3DD a) := by
    unfold q8801_shiftC3DD
    exact hn3.div hd3
      (fun x =>
        mul_ne_zero (by norm_num)
          (pow_ne_zero 6 (hDne x)))

  exact ⟨hc1, hc2, hc3⟩

private lemma q8801_shiftExponentSlope_hasDerivAt
    (a : ℝ) (ha : 0 < a) (x : ℝ) :
    HasDerivAt (q8792_shiftExponentSlope a)
      (q8801_shiftExponentSlopeD a x) x := by
  have hc1 := q8792_shiftC1_hasDerivAt a ha x
  have hc2 := q8792_shiftC2_hasDerivAt a ha x
  have hc3 := q8792_shiftC3_hasDerivAt a ha x
  have hc1d := q8801_shiftC1D_hasDerivAt a ha x
  have hc2d := q8801_shiftC2D_hasDerivAt a ha x
  have hc3d := q8801_shiftC3D_hasDerivAt a ha x
  have hx : HasDerivAt (fun y : ℝ => y) 1 x :=
    hasDerivAt_id x
  have hx2 :
      HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
    have h := hx.pow 2
    convert h using 1 <;> (try rfl) <;> ring
  have hx3 :
      HasDerivAt (fun y : ℝ => y ^ 3) (3 * x ^ 2) x := by
    have h := hx.pow 3
    convert h using 1 <;> (try rfl) <;> ring
  have h2x :
      HasDerivAt (fun y : ℝ => 2 * y) 2 x := by
    convert hx.const_mul 2 using 1 <;> (try rfl) <;> ring
  have h3x2 :
      HasDerivAt (fun y : ℝ => 3 * y ^ 2) (6 * x) x := by
    convert hx2.const_mul 3 using 1 <;> (try rfl) <;> ring

  have h1 :=
    (hc1d.mul hx).add hc1
  have h2 :=
    (hc2d.mul hx2).add (hc2.mul h2x)
  have h3 :=
    (hc3d.mul hx3).add (hc3.mul h3x2)
  have hraw := (h1.sub h2).add h3

  unfold q8792_shiftExponentSlope q8801_shiftExponentSlopeD
  convert hraw using 1 <;> (try rfl)
  all_goals first
    | (funext y; simp only [Pi.add_apply, Pi.sub_apply]; ring)
    | ring

private lemma q8801_shiftLeadSlope_hasDerivAt
    (a : ℝ) (ha : 0 < a) (x : ℝ) :
    HasDerivAt (q8792_shiftLeadSlope a)
      (q8801_shiftLeadSlopeD a x) x := by
  let r : ℝ := Real.sqrt (q8792_shiftD a x)
  have hp := q8792_shiftP_hasDerivAt a x
  have hD := q8792_shiftD_hasDerivAt a x
  have hDpos := q8792_shiftD_pos a ha x
  have hDne : q8792_shiftD a x ≠ 0 := hDpos.ne'
  have hrpos : 0 < r := by
    dsimp [r]
    exact Real.sqrt_pos.2 hDpos
  have hrne : r ≠ 0 := hrpos.ne'
  have hr1ne : 1 + r ≠ 0 := by
    linarith
  have hsquare : r ^ 2 = q8792_shiftD a x := by
    dsimp [r]
    exact Real.sq_sqrt hDpos.le
  have hP :
      q8792_shiftP a x = (r ^ 2 - 1) / 4 := by
    unfold q8792_shiftD at hsquare
    nlinarith
  have hsqrt :
      HasDerivAt
        (fun y : ℝ => Real.sqrt (q8792_shiftD a y))
        ((1 / (2 * r)) * (-4 * q8792_shiftP a x)) x := by
    have houter :
        HasDerivAt Real.sqrt
          (1 / (2 * r)) (q8792_shiftD a x) := by
      have h := Real.hasDerivAt_sqrt hDne
      simpa [r] using h
    exact houter.comp x hD
  have hnum :
      HasDerivAt
        (fun y : ℝ => 2 * q8792_shiftP a y)
        (-2 * q8792_shiftP a x) x := by
    convert hp.const_mul 2 using 1 <;> (try rfl) <;> ring
  have hden :
      HasDerivAt
        (fun y : ℝ =>
          Real.sqrt (q8792_shiftD a y) *
            (1 + Real.sqrt (q8792_shiftD a y)))
        (((1 / (2 * r)) * (-4 * q8792_shiftP a x)) *
            (1 + r) +
          r * ((1 / (2 * r)) * (-4 * q8792_shiftP a x))) x := by
    have h := hsqrt.mul (hsqrt.const_add 1)
    first | exact h | (have hsimpa_aux := h; simp [r] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := h; simp [r] at hsimpa_aux ⊢; exact hsimpa_aux) | simpa [r] using h
  have hdenne :
      Real.sqrt (q8792_shiftD a x) *
          (1 + Real.sqrt (q8792_shiftD a x)) ≠ 0 := by
    simpa [r] using mul_ne_zero hrne hr1ne
  have hraw := hnum.div hden hdenne
  unfold q8792_shiftLeadSlope q8801_shiftLeadSlopeD
  convert hraw using 1 <;> (try rfl)
  simp only [show Real.sqrt (q8792_shiftD a x) = r from rfl]
  rw [hP]
  field_simp [hrne, hr1ne]
  ring

private lemma q8801_shiftLeadSlopeD_hasDerivAt
    (a : ℝ) (ha : 0 < a) (x : ℝ) :
    HasDerivAt (q8801_shiftLeadSlopeD a)
      (q8801_shiftLeadSlopeDD a x) x := by
  let r : ℝ := Real.sqrt (q8792_shiftD a x)
  have hp := q8792_shiftP_hasDerivAt a x
  have hD := q8792_shiftD_hasDerivAt a x
  have hDpos := q8792_shiftD_pos a ha x
  have hDne : q8792_shiftD a x ≠ 0 := hDpos.ne'
  have hrpos : 0 < r := by
    dsimp [r]
    exact Real.sqrt_pos.2 hDpos
  have hrne : r ≠ 0 := hrpos.ne'
  have hsquare : r ^ 2 = q8792_shiftD a x := by
    dsimp [r]
    exact Real.sq_sqrt hDpos.le
  have hP :
      q8792_shiftP a x = (r ^ 2 - 1) / 4 := by
    unfold q8792_shiftD at hsquare
    nlinarith
  have hsqrt :
      HasDerivAt
        (fun y : ℝ => Real.sqrt (q8792_shiftD a y))
        ((1 / (2 * r)) * (-4 * q8792_shiftP a x)) x := by
    have houter :
        HasDerivAt Real.sqrt
          (1 / (2 * r)) (q8792_shiftD a x) := by
      have h := Real.hasDerivAt_sqrt hDne
      simpa [r] using h
    exact houter.comp x hD
  have hnum :
      HasDerivAt
        (fun y : ℝ => -q8792_shiftP a y)
        (q8792_shiftP a x) x := by
    first | exact hp.neg | (have hsimpa_aux := hp.neg; simp at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hp.neg; simp at hsimpa_aux ⊢; exact hsimpa_aux) | simpa using hp.neg
  have hden :
      HasDerivAt
        (fun y : ℝ => Real.sqrt (q8792_shiftD a y) ^ 3)
        (3 * r ^ 2 *
          ((1 / (2 * r)) * (-4 * q8792_shiftP a x))) x := by
    have h := hsqrt.pow 3
    first | exact h | (have hsimpa_aux := h; simp [r] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := h; simp [r] at hsimpa_aux ⊢; exact hsimpa_aux) | simpa [r] using h
  have hdenne :
      Real.sqrt (q8792_shiftD a x) ^ 3 ≠ 0 := by
    exact pow_ne_zero 3 hrne
  have hraw := hnum.div hden hdenne
  unfold q8801_shiftLeadSlopeD q8801_shiftLeadSlopeDD
  convert hraw using 1 <;> (try rfl)
  simp only [show Real.sqrt (q8792_shiftD a x) = r from rfl]
  rw [hP]
  field_simp [hrne]
  ring

private lemma q8801_shiftSlope_hasDerivAt
    (a : ℝ) (ha : 0 < a) (x : ℝ) :
    HasDerivAt (q8792_shiftSlope a)
      (q8801_shiftSlopeD a x) x := by
  unfold q8792_shiftSlope q8801_shiftSlopeD
  exact
    (q8801_shiftLeadSlope_hasDerivAt a ha x).add
      (q8801_shiftExponentSlope_hasDerivAt a ha x)

private lemma q8801_g1_hasDerivAt
    (a : ℝ) (ha : 0 < a) (x : ℝ) :
    HasDerivAt (q8792_g1 a) (q8801_g2 a x) x := by
  have hI := q8801_inverseSlope_hasDerivAt a ha x
  have hS := q8792_shiftCubic_hasDerivAt a ha x
  have hK := q8801_shiftSlope_hasDerivAt a ha x
  have hprod := hS.mul hK
  unfold q8792_g1 q8801_g2
  convert hI.sub hprod using 1 <;> (try rfl) <;> ring

private lemma q8801_shiftExponentSlopeD_hasDerivAt_zero
    (a : ℝ) (ha : 0 < a) :
    HasDerivAt
      (q8801_shiftExponentSlopeD a)
      (3 * a * (1 - 4 * a) / (1 + 4 * a) ^ 3 +
        3 * a * (1 - 8 * a + 2 * a ^ 2) /
          Real.sqrt (1 + 4 * a) ^ 7 +
        a * (1 - a) * (1 - 14 * a) /
          (1 + 4 * a) ^ 4) 0 := by
  rcases q8801_shiftCoeffDD_contDiff a ha with
    ⟨hc1S, hc2S, hc3S⟩
  have hc1dd :
      HasDerivAt (q8801_shiftC1DD a)
        (deriv (q8801_shiftC1DD a) 0) 0 :=
    (hc1S.differentiable (by simp)).differentiableAt.hasDerivAt
  have hc2dd :
      HasDerivAt (q8801_shiftC2DD a)
        (deriv (q8801_shiftC2DD a) 0) 0 :=
    (hc2S.differentiable (by simp)).differentiableAt.hasDerivAt
  have hc3dd :
      HasDerivAt (q8801_shiftC3DD a)
        (deriv (q8801_shiftC3DD a) 0) 0 :=
    (hc3S.differentiable (by simp)).differentiableAt.hasDerivAt

  have hc1d := q8801_shiftC1D_hasDerivAt a ha 0
  have hc2d := q8801_shiftC2D_hasDerivAt a ha 0
  have hc3d := q8801_shiftC3D_hasDerivAt a ha 0
  have hc2 := q8792_shiftC2_hasDerivAt a ha 0
  have hc3 := q8792_shiftC3_hasDerivAt a ha 0

  have hx : HasDerivAt (fun x : ℝ => x) 1 0 :=
    hasDerivAt_id 0
  have hx2 : HasDerivAt (fun x : ℝ => x ^ 2) 0 0 := by
    first | exact hx.pow 2 | (have hsimpa_aux := hx.pow 2; simp at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hx.pow 2; simp at hsimpa_aux ⊢; exact hsimpa_aux) | simpa using hx.pow 2
  have hx3 : HasDerivAt (fun x : ℝ => x ^ 3) 0 0 := by
    first | exact hx.pow 3 | (have hsimpa_aux := hx.pow 3; simp at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hx.pow 3; simp at hsimpa_aux ⊢; exact hsimpa_aux) | simpa using hx.pow 3

  have hA := hc1dd.mul hx
  have hB := hc1d.const_mul 2
  have hC := hc2dd.mul hx2
  have hD := (hc2d.const_mul 4).mul hx
  have hE := hc2.const_mul 2
  have hF := hc3dd.mul hx3
  have hG := (hc3d.const_mul 6).mul hx2
  have hH := (hc3.const_mul 6).mul hx

  have hraw :=
    (hA.add hB).sub ((hC.add hD).add hE) |>
      fun h => h.add ((hF.add hG).add hH)

  have hsimple :
      HasDerivAt
        (q8801_shiftExponentSlopeD a)
        (3 * q8801_shiftC1DD a 0 -
          6 * q8792_shiftC2D a 0 +
          6 * q8792_shiftC3 a 0) 0 := by
    unfold q8801_shiftExponentSlopeD
    convert hraw using 1 <;> (try rfl)
    all_goals first
      | (funext x; simp only [Pi.add_apply, Pi.sub_apply]; ring)
      | ring

  have hc1v :
      q8801_shiftC1DD a 0 =
        a * (1 - 4 * a) / (1 + 4 * a) ^ 3 := by
    simp [q8801_shiftC1DD, q8792_shiftP, q8792_shiftD]
  have hc2v :
      q8792_shiftC2D a 0 =
        -(a * (1 - 8 * a + 2 * a ^ 2)) /
          (2 * Real.sqrt (1 + 4 * a) ^ 7) := by
    rw [q8801_shiftC2D_eq a ha]
    simp [q8801_shiftC2D, q8792_shiftP, q8792_shiftD]
  have hc3v :
      q8792_shiftC3 a 0 =
        a * (1 - a) * (1 - 14 * a) /
          (6 * (1 + 4 * a) ^ 4) := by
    simp [q8792_shiftC3, q8792_shiftP, q8792_shiftD]

  have hcoef :
      3 * q8801_shiftC1DD a 0 -
          6 * q8792_shiftC2D a 0 +
          6 * q8792_shiftC3 a 0 =
        3 * a * (1 - 4 * a) / (1 + 4 * a) ^ 3 +
          3 * a * (1 - 8 * a + 2 * a ^ 2) /
            Real.sqrt (1 + 4 * a) ^ 7 +
          a * (1 - a) * (1 - 14 * a) /
            (1 + 4 * a) ^ 4 := by
    rw [hc1v, hc2v, hc3v]
    field_simp
    ring

  rw [← hcoef]
  exact hsimple

private lemma q8801_shiftSlopeD_hasDerivAt_zero
    (a : ℝ) (ha : 0 < a) :
    HasDerivAt
      (q8801_shiftSlopeD a)
      (a * (1 - 2 * a) /
          Real.sqrt (1 + 4 * a) ^ 5 +
        3 * a * (1 - 4 * a) / (1 + 4 * a) ^ 3 +
        3 * a * (1 - 8 * a + 2 * a ^ 2) /
          Real.sqrt (1 + 4 * a) ^ 7 +
        a * (1 - a) * (1 - 14 * a) /
          (1 + 4 * a) ^ 4) 0 := by
  have hL := q8801_shiftLeadSlopeD_hasDerivAt a ha 0
  have hL' :
      HasDerivAt
        (q8801_shiftLeadSlopeD a)
        (a * (1 - 2 * a) /
          Real.sqrt (1 + 4 * a) ^ 5) 0 := by
    simpa [q8801_shiftLeadSlopeDD, q8792_shiftP,
      q8792_shiftD] using hL
  have hE := q8801_shiftExponentSlopeD_hasDerivAt_zero a ha
  have h := hL'.add hE
  unfold q8801_shiftSlopeD
  convert h using 1 <;> (try rfl)
  ring



private lemma inverseCubicResidual_iteratedDeriv_three_zero
    (a : ℝ) (ha : 0 < a) :
    iteratedDeriv 3 (inverseCubicResidual a) 0 = 0 := by
  let s : ℝ := Real.sqrt (1 + 4 * a)

  have hDpos : 0 < 1 + 4 * a := by
    nlinarith
  have hDne : 1 + 4 * a ≠ 0 := hDpos.ne'
  have hspos : 0 < s := by
    dsimp [s]
    exact Real.sqrt_pos.2 hDpos
  have hsne : s ≠ 0 := hspos.ne'
  have hs1ne : 1 + s ≠ 0 := by
    linarith
  have hsquare : s ^ 2 = 1 + 4 * a := by
    dsimp [s]
    exact Real.sq_sqrt hDpos.le
  have hs21 : s ^ 2 - 1 ≠ 0 := by
    nlinarith [hsquare]
  have hlfne : leadingFactor a ≠ 0 :=
    (leadingFactor_pos a).ne'

  let A : ℝ := a / (1 + 4 * a)
  let B : ℝ :=
    a * (1 - a) /
      Real.rpow (1 + 4 * a) (5 / 2 : ℝ)
  let J : ℝ :=
    a * (1 - a) * (1 - 14 * a) /
      (1 + 4 * a) ^ 4

  let Q0 : ℝ := (1 - A) / leadingFactor a
  let Q1 : ℝ :=
    (B - A * (1 - A)) / leadingFactor a
  let Q2 : ℝ :=
    (-J - (3 * A - 1) * B + A ^ 2 - A ^ 3) /
      leadingFactor a
  let I3 : ℝ :=
    (Q2 + 2 * Q1 + Q0 - 1) / a

  let K : ℝ :=
    2 * a / (s * (1 + s)) + A
  let Kp : ℝ :=
    -a / s ^ 3 -
      2 * a / (1 + 4 * a) ^ 2 - B
  let Kpp : ℝ :=
    a * (1 - 2 * a) / s ^ 5 +
      3 * a * (1 - 4 * a) / (1 + 4 * a) ^ 3 +
      3 * a * (1 - 8 * a + 2 * a ^ 2) / s ^ 7 +
      a * (1 - a) * (1 - 14 * a) /
        (1 + 4 * a) ^ 4

  have hderiv1 :
      deriv (inverseCubicResidual a) = q8792_g1 a := by
    funext x
    exact
      (q8792_inverseCubicResidual_hasDerivAt a ha x).deriv

  have hderiv2 :
      deriv (q8792_g1 a) = q8801_g2 a := by
    funext x
    exact (q8801_g1_hasDerivAt a ha x).deriv

  have hF0 :
      q8792_fixedSlope a 0 = A := by
    dsimp [A]
    exact q8792_fixedSlope_zero a
  have hFd0 :
      q8801_fixedSlopeD a 0 = -B := by
    dsimp [B]
    simp [q8801_fixedSlopeD]
  have hFdd0 :
      q8801_fixedSlopeDD a = J := by
    rfl

  have hQ0 :
      q8801_fixedQuot a 0 = Q0 := by
    unfold q8801_fixedQuot
    rw [hF0, cubicApprox_at_zero]
  have hQ1 :
      q8801_fixedQuotD a 0 = Q1 := by
    unfold q8801_fixedQuotD
    rw [hFd0, hF0, cubicApprox_at_zero]
    dsimp [Q1]
    ring
  have hQ2 :
      q8801_fixedQuotDD a 0 = Q2 := by
    unfold q8801_fixedQuotDD
    rw [hFdd0, hFd0, hF0, cubicApprox_at_zero]
    dsimp [Q2]
    ring
  have hI3 :
      q8801_inverseSlopeDD a 0 = I3 := by
    unfold q8801_inverseSlopeDD
    rw [hQ2, hQ1, hQ0]
    simp only [q8792_shiftP, neg_zero, Real.exp_zero, mul_one]
    rfl

  have hES0 :
      q8792_shiftExponentSlope a 0 = A := by
    dsimp [A]
    exact q8792_shiftExponentSlope_zero a
  have hLead0 :
      q8792_shiftLeadSlope a 0 =
        2 * a / (s * (1 + s)) := by
    simp [q8792_shiftLeadSlope, q8792_shiftP,
      q8792_shiftD, s]
  have hK0 :
      q8792_shiftSlope a 0 = K := by
    unfold q8792_shiftSlope
    rw [hLead0, hES0]

  have hESD0 :
      q8801_shiftExponentSlopeD a 0 =
        -2 * a / (1 + 4 * a) ^ 2 - B := by
    have hnew :=
      (q8801_shiftExponentSlope_hasDerivAt a ha 0).deriv
    have hold :=
      (q8792_shiftExponentSlope_hasDerivAt_zero a ha).deriv
    dsimp [B]
    exact hnew.symm.trans hold
  have hLeadD0 :
      q8801_shiftLeadSlopeD a 0 = -a / s ^ 3 := by
    simp [q8801_shiftLeadSlopeD, q8792_shiftP,
      q8792_shiftD, s]
  have hKp :
      q8801_shiftSlopeD a 0 = Kp := by
    unfold q8801_shiftSlopeD
    rw [hLeadD0, hESD0]
    dsimp only [Kp]
    ring

  have hInv :
      HasDerivAt (q8801_inverseSlopeD a) I3 0 := by
    have h := q8801_inverseSlopeD_hasDerivAt a ha 0
    rw [hI3] at h
    exact h

  have hS0 :
      cubicApprox (q8792_shiftP a 0) 0 =
        leadingFactor a := by
    simp [q8792_shiftP, cubicApprox_at_zero]
  have hS :
      HasDerivAt
        (fun x : ℝ =>
          cubicApprox (q8792_shiftP a x) x)
        (leadingFactor a * K) 0 := by
    have h := q8792_shiftCubic_hasDerivAt a ha 0
    rw [hS0, hK0] at h
    exact h

  have hK :
      HasDerivAt (q8792_shiftSlope a) Kp 0 := by
    have h := q8801_shiftSlope_hasDerivAt a ha 0
    rw [hKp] at h
    exact h

  have hKd :
      HasDerivAt (q8801_shiftSlopeD a) Kpp 0 := by
    dsimp [Kpp]
    simpa [s] using
      q8801_shiftSlopeD_hasDerivAt_zero a ha

  have hQ :
      HasDerivAt
        (fun x : ℝ =>
          q8792_shiftSlope a x ^ 2 +
            q8801_shiftSlopeD a x)
        (2 * K * Kp + Kpp) 0 := by
    have h := (hK.pow 2).add hKd
    first | exact h | (have hsimpa_aux := h; simp [hK0, hKp] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := h; simp [hK0, hKp] at hsimpa_aux ⊢; exact hsimpa_aux) | simpa [hK0, hKp] using h

  have hProd :
      HasDerivAt
        (fun x : ℝ =>
          cubicApprox (q8792_shiftP a x) x *
            (q8792_shiftSlope a x ^ 2 +
              q8801_shiftSlopeD a x))
        (leadingFactor a *
          (K ^ 3 + 3 * K * Kp + Kpp)) 0 := by
    have h := hS.mul hQ
    convert h using 1 <;> (try rfl)
    rw [hS0, hK0, hKp]
    ring

  have hG2 :
      HasDerivAt
        (q8801_g2 a)
        (I3 - leadingFactor a *
          (K ^ 3 + 3 * K * Kp + Kpp)) 0 := by
    unfold q8801_g2
    exact hInv.sub hProd

  have hval :
      I3 - leadingFactor a *
          (K ^ 3 + 3 * K * Kp + Kpp) = 0 := by
    dsimp [I3, Q2, Q1, Q0, K, Kp, Kpp, A, B, J]
    have h5 : (1 + 4 * a) ^ (5 / 2 : ℝ) = Real.sqrt (1 + 4 * a) ^ 5 :=
      rpow_five_halves_eq_sqrt_pow_five a ha
    rw [h5]
    unfold leadingFactor
    simp only [show Real.sqrt (1 + 4 * a) = s from rfl]
    have hA : a = (s ^ 2 - 1) / 4 := by
      linarith [hsquare]
    rw [hA]
    field_simp [hsne, hs1ne, hs21]
    ring

  have hG20 :
      HasDerivAt (q8801_g2 a) 0 0 := by
    rw [hval] at hG2
    exact hG2

  rw [show (3 : ℕ) = 2 + 1 by norm_num,
    iteratedDeriv_succ,
    show (2 : ℕ) = 1 + 1 by norm_num,
    iteratedDeriv_succ,
    iteratedDeriv_one, hderiv1, hderiv2]
  exact hG20.deriv


/-! ## Lemma 18: inverseCubicResidual is O(x^4) at zero

With the first four Taylor coefficients zero, the degree-four Taylor
polynomial is just its fourth-order monomial.
-/

/-- With the first four Taylor coefficients zero, the degree-four Taylor
polynomial is just its fourth-order monomial. -/
private lemma inverseCubicResidual_taylor4_eq
    (a : ℝ) (ha : 0 < a) (x : ℝ) :
    taylorWithinEval (inverseCubicResidual a) 4 Set.univ 0 x =
      ((24 : ℝ)⁻¹ *
        iteratedDeriv 4 (inverseCubicResidual a) 0) * x ^ 4 := by
  have h0 : inverseCubicResidual a 0 = 0 := inverseCubicResidual_zero a ha
  have h1 : iteratedDeriv 1 (inverseCubicResidual a) 0 = 0 :=
    inverseCubicResidual_iteratedDeriv_one_zero a ha
  have h2 : iteratedDeriv 2 (inverseCubicResidual a) 0 = 0 :=
    inverseCubicResidual_iteratedDeriv_two_zero a ha
  have h3 : iteratedDeriv 3 (inverseCubicResidual a) 0 = 0 :=
    inverseCubicResidual_iteratedDeriv_three_zero a ha

  rw [taylor_within_apply]
  simp only [iteratedDerivWithin_univ]
  simp only [Finset.sum_range_succ, smul_eq_mul]
  norm_num [h0, h1, h2, h3]
  <;> ring_nf

/-- Lemma 18: the explicit inverse-cubic residual is quartic at zero. -/
private lemma inverseCubicResidual_O_x4
    (a : ℝ) (ha : 0 < a) :
    (fun x : ℝ => inverseCubicResidual a x)
      =O[atZeroPos] (fun x : ℝ => x ^ 4) := by
  have hC4 :
      ContDiff ℝ 4 (inverseCubicResidual a) :=
    (inverseCubicResidual_contDiff a ha).of_le (by simp)

  have hrem_little :
      (fun x : ℝ =>
        inverseCubicResidual a x -
          taylorWithinEval (inverseCubicResidual a) 4 Set.univ 0 x)
        =o[nhds (0 : ℝ)] (fun x : ℝ => x ^ 4) := by
    have ht :=
      taylor_isLittleO
        (f := inverseCubicResidual a)
        (x₀ := (0 : ℝ))
        (n := 4)
        (s := Set.univ)
        convex_univ
        (Set.mem_univ (0 : ℝ))
        hC4.contDiffOn
    simpa using ht

  have hrem :
      (fun x : ℝ =>
        inverseCubicResidual a x -
          taylorWithinEval (inverseCubicResidual a) 4 Set.univ 0 x)
        =O[nhds (0 : ℝ)] (fun x : ℝ => x ^ 4) :=
    hrem_little.isBigO

  let c : ℝ :=
    (24 : ℝ)⁻¹ *
      iteratedDeriv 4 (inverseCubicResidual a) 0

  have hpoly :
      (fun x : ℝ =>
        taylorWithinEval (inverseCubicResidual a) 4 Set.univ 0 x)
        =O[nhds (0 : ℝ)] (fun x : ℝ => x ^ 4) := by
    rw [isBigO_iff]
    refine ⟨‖c‖, Filter.Eventually.of_forall ?_⟩
    intro x
    rw [inverseCubicResidual_taylor4_eq a ha x]
    change ‖c * x ^ 4‖ ≤ ‖c‖ * ‖x ^ 4‖
    rw [norm_mul]

  have hall :
      (fun x : ℝ => inverseCubicResidual a x)
        =O[nhds (0 : ℝ)] (fun x : ℝ => x ^ 4) := by
    simpa only [sub_add_cancel] using hrem.add hpoly

  have hle : atZeroPos ≤ nhds (0 : ℝ) := by
    simp [atZeroPos, nhdsWithin]
  exact hall.mono hle

/-! ## Lemma 19: Eventual decomposition of the shifted error

This lemma decomposes the shifted error into the inverseStep error plus
the inverseCubicResidual.
-/

/-- For positive parameter and positive x, the continued-fraction value is
nonnegative. -/
private lemma R_nonneg_of_pos
    (a x : ℝ) (ha : 0 < a) (hx : 0 < x) :
    0 ≤ R a x := by
  obtain ⟨L, hL⟩ := R_converges a x ha hx
  have hR : R a x = L := by
    rw [R]
    exact Tendsto.limUnder_eq hL
  rw [hR]
  exact ge_of_tendsto' hL (fun n => by
    have ht : 1 ≤ tail a x n 0 :=
      tail_ge_one a x ha n 0
    have ht0 : 0 ≤ tail a x n 0 := by
      linarith
    exact div_nonneg (by norm_num : (0 : ℝ) ≤ 1) ht0)

/-- In fact the continued-fraction value is strictly positive whenever
the parameter and x are positive. -/
private lemma R_pos_of_pos
    (a x : ℝ) (ha : 0 < a) (hx : 0 < x) :
    0 < R a x := by
  let b : ℝ := a * Real.exp (-x)
  have hb : 0 < b := by
    dsimp [b]
    exact mul_pos ha (Real.exp_pos _)

  have hRb : 0 ≤ R b x :=
    R_nonneg_of_pos b x hb hx

  have hfe :=
    R_functional_equation a x ha hx
      (R_converges a x ha hx)
      (R_converges b x hb hx)
  change R a x = 1 / (1 + b * R b x) at hfe

  have hmul : 0 ≤ b * R b x :=
    mul_nonneg hb.le hRb
  have hden : 0 < 1 + b * R b x := by
    linarith

  rw [hfe]
  exact div_pos (by norm_num) hden

/-- Lemma 19. Eventual exact decomposition of the shifted error. -/
private lemma shifted_error_eventuallyEq_inverse_decomposition
    (a : ℝ) (ha : 0 < a) :
    (fun x : ℝ =>
      R (a * Real.exp (-x)) x -
        cubicApprox (a * Real.exp (-x)) x)
      =ᶠ[atZeroPos]
    (fun x : ℝ =>
      (inverseStep (a * Real.exp (-x)) (R a x) -
        inverseStep (a * Real.exp (-x)) (cubicApprox a x)) +
      inverseCubicResidual a x) := by
  have hxpos : ∀ᶠ x : ℝ in atZeroPos, 0 < x := by
    change ∀ᶠ x : ℝ in 𝓝[Set.Ioi 0] 0, 0 < x
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact hx

  filter_upwards [hxpos] with x hx

  have hR : R a x ≠ 0 :=
    (R_pos_of_pos a x ha hx).ne'

  rw [R_shift_eq_inverseStep a x ha hx hR]
  unfold inverseCubicResidual
  ring

/-! ## Component 4: Stability/contraction

The functional equation is contractive near the cubic approximation,
preserving O(x^4) error.
-/

/-- Component 4: Stability/contraction argument for the functional equation.

This lemma formalizes that the functional equation
  R(a, x) = 1 / (1 + a * exp(-x) * R(a * exp(-x), x))
is contractive near the cubic approximation, preserving O(x^4) error bounds.

The proof uses:
1. Lemma 19: The shifted error equals the inverseStep error plus the inverseCubicResidual
2. Lemma 13: The inverseStep error is O(x^4)
3. Lemma 18: The inverseCubicResidual is O(x^4)
4. The sum of two O(x^4) functions is O(x^4)
-/
theorem stability_contraction (a : ℝ) (ha : 0 < a) :
    -- The functional equation preserves O(x^4) error bounds near the cubic approximation
    (fun x : ℝ => R a x - cubicApprox a x) =O[atZeroPos] (fun x : ℝ => x ^ 4) →
    (fun x : ℝ => R (a * Real.exp (-x)) x - cubicApprox (a * Real.exp (-x)) x) =O[atZeroPos] (fun x : ℝ => x ^ 4) := by
  intro h
  -- Lemma 19: decompose the shifted error
  have h19 := shifted_error_eventuallyEq_inverse_decomposition a ha
  -- Lemma 13: inverseStep error is O(x^4)
  have h13 := inverseStep_error_O_x4 a ha h
  -- Lemma 18: inverseCubicResidual is O(x^4)
  have h18 := inverseCubicResidual_O_x4 a ha
  -- The sum of two O(x^4) functions is O(x^4)
  have hsum :
      (fun x : ℝ =>
        (inverseStep (a * Real.exp (-x)) (R a x) -
          inverseStep (a * Real.exp (-x)) (cubicApprox a x)) +
        inverseCubicResidual a x)
        =O[atZeroPos] (fun x : ℝ => x ^ 4) := by
    exact h13.add h18
  -- Use the eventual equality from Lemma 19
  have heq :
      (fun x : ℝ =>
        R (a * Real.exp (-x)) x -
          cubicApprox (a * Real.exp (-x)) x)
        =ᶠ[atZeroPos]
      (fun x : ℝ =>
        (inverseStep (a * Real.exp (-x)) (R a x) -
          inverseStep (a * Real.exp (-x)) (cubicApprox a x)) +
        inverseCubicResidual a x) :=
    h19
  -- Transfer the O(x^4) bound through the eventual equality
  exact hsum.congr' heq.symm EventuallyEq.rfl

/-- Generic helper: if f and its first 3 derivatives vanish at 0,
the degree-3 Taylor polynomial on [0,1] is identically zero. -/
private theorem taylor3_Icc_zero_of_iteratedDeriv_zero
    (f : ℝ → ℝ) (hf : ContDiff ℝ 4 f)
    (h0 : f 0 = 0)
    (h1 : iteratedDeriv 1 f 0 = 0)
    (h2 : iteratedDeriv 2 f 0 = 0)
    (h3 : iteratedDeriv 3 f 0 = 0) (x : ℝ) :
    taylorWithinEval f 3 (Set.Icc (0 : ℝ) 1) 0 x = 0 := by
  have hmem : (0 : ℝ) ∈ Set.Icc 0 1 := by
    constructor <;> linarith
  have hu : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) 1) :=
    uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1)
  have h0' : iteratedDerivWithin 0 f (Set.Icc (0 : ℝ) 1) 0 = 0 := by
    simpa [iteratedDerivWithin_zero] using h0
  have h1' : iteratedDerivWithin 1 f (Set.Icc (0 : ℝ) 1) 0 = 0 := by
    rw [iteratedDerivWithin_eq_iteratedDeriv hu ((hf.of_le (by norm_num)).contDiffAt) hmem]
    exact h1
  have h2' : iteratedDerivWithin 2 f (Set.Icc (0 : ℝ) 1) 0 = 0 := by
    rw [iteratedDerivWithin_eq_iteratedDeriv hu ((hf.of_le (by norm_num)).contDiffAt) hmem]
    exact h2
  have h3' : iteratedDerivWithin 3 f (Set.Icc (0 : ℝ) 1) 0 = 0 := by
    rw [iteratedDerivWithin_eq_iteratedDeriv hu ((hf.of_le (by norm_num)).contDiffAt) hmem]
    exact h3
  rw [taylor_within_apply]
  simp [Finset.sum_range_succ, h0', h1', h2', h3']

/-- Generic helper: if Taylor3 is zero and 4th derivative is bounded by M,
then |f(x)| ≤ M/6 * x^4 on [0,1]. -/
private theorem abs_le_of_taylor3_zero_of_d4_bound'
    (f : ℝ → ℝ) (hf : ContDiff ℝ 4 f) (M : ℝ)
    (htaylor : ∀ x : ℝ, taylorWithinEval f 3 (Set.Icc (0 : ℝ) 1) 0 x = 0)
    (hM : ∀ x ∈ Set.Icc (0 : ℝ) 1, ‖iteratedDeriv 4 f x‖ ≤ M) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, |f x| ≤ M / 6 * x ^ 4 := by
  intro x hx
  have hu : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) 1) :=
    uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1)
  have hC : ∀ y ∈ Set.Icc (0 : ℝ) 1,
      ‖iteratedDerivWithin (3 + 1) f (Set.Icc (0 : ℝ) 1) y‖ ≤ M := by
    intro y hy
    rw [iteratedDerivWithin_eq_iteratedDeriv hu hf.contDiffAt hy]
    exact hM y hy
  have hrem := taylor_mean_remainder_bound (n := 3) (by norm_num : (0 : ℝ) ≤ 1)
    hf.contDiffOn hx hC
  rw [htaylor x, sub_zero, Real.norm_eq_abs] at hrem
  calc |f x| ≤ M * (x - 0) ^ (3 + 1) / (Nat.factorial 3) := hrem
    _ = M / 6 * x ^ 4 := by norm_num [Nat.factorial]; ring

/-! ### Q8690 Lemma 22: uniform bound for cubicApprox -/

/-- Q8690 Lemma 22: `cubicApprox` is uniformly bounded on
`[0,a] × [0,1]`. -/
private lemma cubicApprox_uniform_bound
    (a : ℝ) (ha : 0 < a) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ b ∈ Set.Icc (0 : ℝ) a,
      ∀ x ∈ Set.Icc (0 : ℝ) 1,
        |cubicApprox b x| ≤ B := by
  let K : Set (ℝ × ℝ) :=
    Set.Icc (0 : ℝ) a ×ˢ Set.Icc (0 : ℝ) 1

  have hKcompact : IsCompact K := by
    dsimp [K]
    exact isCompact_Icc.prod isCompact_Icc

  have hKnonempty : K.Nonempty := by
    refine ⟨(0, 0), ?_⟩
    change
      (0 : ℝ) ∈ Set.Icc (0 : ℝ) a ∧
        (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1
    exact ⟨⟨le_rfl, ha.le⟩, by norm_num⟩

  have hbase :
      Continuous
        (fun z : ℝ × ℝ => 1 + 4 * z.1) := by
    exact
      continuous_const.add
        (continuous_const.mul continuous_fst)

  have hbase_pos :
      ∀ z ∈ K, 0 < 1 + 4 * z.1 := by
    intro z hz
    change
      z.1 ∈ Set.Icc (0 : ℝ) a ∧
        z.2 ∈ Set.Icc (0 : ℝ) 1 at hz
    nlinarith [hz.1.1]

  have hpow52 :
      Continuous
        (fun z : ℝ × ℝ =>
          Real.rpow (1 + 4 * z.1) (5 / 2 : ℝ)) := by
    have hp : 0 ≤ (5 / 2 : ℝ) := by
      norm_num
    first | exact (Real.continuous_rpow_const hp).comp hbase | (have hsimpa_aux := (Real.continuous_rpow_const hp).comp hbase; simp only [Function.comp_apply] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := (Real.continuous_rpow_const hp).comp hbase; simp only [Function.comp_apply] at hsimpa_aux ⊢; exact hsimpa_aux) | simpa only [Function.comp_apply] using (Real.continuous_rpow_const hp).comp hbase

  have ht1 :
      ContinuousOn
        (fun z : ℝ × ℝ =>
          z.1 * z.2 / (1 + 4 * z.1)) K := by
    exact
      (continuous_fst.mul continuous_snd).continuousOn.div
        hbase.continuousOn
        (fun z hz => (hbase_pos z hz).ne')

  have hnum2 :
      Continuous
        (fun z : ℝ × ℝ =>
          z.1 * (1 - z.1) * z.2 ^ 2) := by
    exact
      (continuous_fst.mul
          (continuous_const.sub continuous_fst)).mul
        (continuous_snd.pow 2)

  have hden2 :
      Continuous
        (fun z : ℝ × ℝ =>
          2 *
            Real.rpow (1 + 4 * z.1) (5 / 2 : ℝ)) := by
    exact continuous_const.mul hpow52

  have hden2_ne :
      ∀ z ∈ K,
        2 *
            Real.rpow (1 + 4 * z.1) (5 / 2 : ℝ) ≠
          0 := by
    intro z hz
    have hp :
        0 <
          Real.rpow (1 + 4 * z.1) (5 / 2 : ℝ) :=
      Real.rpow_pos_of_pos (hbase_pos z hz) _
    exact mul_ne_zero (by norm_num) hp.ne'

  have ht2 :
      ContinuousOn
        (fun z : ℝ × ℝ =>
          z.1 * (1 - z.1) * z.2 ^ 2 /
            (2 *
              Real.rpow
                (1 + 4 * z.1) (5 / 2 : ℝ))) K := by
    exact
      hnum2.continuousOn.div
        hden2.continuousOn hden2_ne

  have hnum3 :
      Continuous
        (fun z : ℝ × ℝ =>
          z.1 * (1 - z.1) * (1 - 14 * z.1) *
            z.2 ^ 3) := by
    exact
      ((continuous_fst.mul
          (continuous_const.sub continuous_fst)).mul
          (continuous_const.sub
            (continuous_const.mul continuous_fst))).mul
        (continuous_snd.pow 3)

  have hden3 :
      Continuous
        (fun z : ℝ × ℝ =>
          6 * (1 + 4 * z.1) ^ 4) := by
    exact continuous_const.mul (hbase.pow 4)

  have hden3_ne :
      ∀ z ∈ K,
        6 * (1 + 4 * z.1) ^ 4 ≠ 0 := by
    intro z hz
    exact
      mul_ne_zero (by norm_num)
        (pow_ne_zero 4 (hbase_pos z hz).ne')

  have ht3 :
      ContinuousOn
        (fun z : ℝ × ℝ =>
          z.1 * (1 - z.1) * (1 - 14 * z.1) *
              z.2 ^ 3 /
            (6 * (1 + 4 * z.1) ^ 4)) K := by
    exact
      hnum3.continuousOn.div
        hden3.continuousOn hden3_ne

  have hprefix :
      ContinuousOn
        (fun z : ℝ × ℝ =>
          exponentPrefix z.1 z.2) K := by
    unfold exponentPrefix
    exact (ht1.sub ht2).add ht3

  have hleadDen :
      Continuous
        (fun z : ℝ × ℝ =>
          1 + Real.sqrt (1 + 4 * z.1)) := by
    exact
      continuous_const.add
        (Real.continuous_sqrt.comp hbase)

  have hleadDen_ne :
      ∀ z ∈ K,
        1 + Real.sqrt (1 + 4 * z.1) ≠ 0 := by
    intro z _
    have hs :
        0 ≤ Real.sqrt (1 + 4 * z.1) :=
      Real.sqrt_nonneg _
    linarith

  have hlead :
      ContinuousOn
        (fun z : ℝ × ℝ =>
          leadingFactor z.1) K := by
    unfold leadingFactor
    exact
      continuousOn_const.div
        hleadDen.continuousOn hleadDen_ne

  have hexp :
      ContinuousOn
        (fun z : ℝ × ℝ =>
          Real.exp (exponentPrefix z.1 z.2)) K := by
    first | exact Real.continuous_exp.comp_continuousOn hprefix | (have hsimpa_aux := Real.continuous_exp.comp_continuousOn hprefix; simp only [Function.comp_apply] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := Real.continuous_exp.comp_continuousOn hprefix; simp only [Function.comp_apply] at hsimpa_aux ⊢; exact hsimpa_aux) | simpa only [Function.comp_apply] using Real.continuous_exp.comp_continuousOn hprefix

  have hcubic :
      ContinuousOn
        (fun z : ℝ × ℝ =>
          cubicApprox z.1 z.2) K := by
    unfold cubicApprox
    exact hlead.mul hexp

  have habs :
      ContinuousOn
        (fun z : ℝ × ℝ =>
          |cubicApprox z.1 z.2|) K := by
    first | exact continuous_abs.comp_continuousOn hcubic | (have hsimpa_aux := continuous_abs.comp_continuousOn hcubic; simp only [Function.comp_apply] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := continuous_abs.comp_continuousOn hcubic; simp only [Function.comp_apply] at hsimpa_aux ⊢; exact hsimpa_aux) | simpa only [Function.comp_apply] using continuous_abs.comp_continuousOn hcubic

  obtain ⟨z, hzK, hzmax⟩ :=
    hKcompact.exists_isMaxOn hKnonempty habs

  refine
    ⟨|cubicApprox z.1 z.2|, abs_nonneg _, ?_⟩
  intro b hb x hx
  have hbx : (b, x) ∈ K := by
    change
      b ∈ Set.Icc (0 : ℝ) a ∧
        x ∈ Set.Icc (0 : ℝ) 1
    exact ⟨hb, hx⟩
  simpa using hzmax hbx

/-! ### Lemma 19 via the one-step residual (coordinator sprint 2026-10-01)

`cubicTwoStepResidual b x` is expressed exactly through the one-step residuals
`inverseCubicResidual b x` and `inverseCubicResidual (b e^{-x}) x`; a uniform
quartic bound for the latter gives `|residual| ≤ K x^4` on `(0,1]`, and the
Taylor remainder then forces the third derivative at zero to vanish. -/

/-- Joint smoothness of the one-step residual along the positive
parameter chart `s ↦ b e^{-s}`. -/
private lemma d3s_invG_contDiff (b : ℝ) (hb : 0 < b) :
    ContDiff ℝ ⊤
      (fun z : ℝ × ℝ => inverseCubicResidual (b * Real.exp (-z.1)) z.2) := by
  have hp : ContDiff ℝ ⊤ (fun z : ℝ × ℝ => b * Real.exp (-z.1)) :=
    contDiff_const.mul (Real.contDiff_exp.comp contDiff_fst.neg)
  have hq : ContDiff ℝ ⊤ (fun z : ℝ × ℝ => z.2) := contDiff_snd
  have hp' : ContDiff ℝ ⊤
      (fun z : ℝ × ℝ => b * Real.exp (-z.1) * Real.exp (-z.2)) :=
    hp.mul (Real.contDiff_exp.comp contDiff_snd.neg)
  have hA := q8772_cubicApprox_pair_contDiff hp hq (fun z => by positivity)
  have hA' := q8772_cubicApprox_pair_contDiff hp' hq (fun z => by positivity)
  have hApos : ∀ z : ℝ × ℝ, cubicApprox (b * Real.exp (-z.1)) z.2 ≠ 0 :=
    fun z => (q8772_cubicApprox_pos _ _).ne'
  unfold inverseCubicResidual inverseStep
  refine ContDiff.sub ?_ hA'
  refine ContDiff.div ?_ hp' (fun z => by positivity)
  exact (contDiff_const.div hA hApos).sub contDiff_const

/-- Uniform quartic bound for the one-step residual over the parameter
range `b e^{-s}`, `s ∈ [0,1]`. -/
private lemma d3s_inv_uniform_quartic (b : ℝ) (hb : 0 < b) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ Set.Icc (0 : ℝ) 1,
        |inverseCubicResidual (b * Real.exp (-s)) x| ≤ C * x ^ 4 := by
  have hG := d3s_invG_contDiff b hb
  have hK : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
    (hG.continuous_iteratedFDeriv (m := 4) (by simp)).continuousOn
  refine ⟨max M 0 / 6, by positivity, ?_⟩
  intro s hs x hx
  have ha : 0 < b * Real.exp (-s) := by positivity
  have hcd : ContDiff ℝ 4 (inverseCubicResidual (b * Real.exp (-s))) :=
    (inverseCubicResidual_contDiff _ ha).of_le (by simp)
  have htay : ∀ y : ℝ,
      taylorWithinEval (inverseCubicResidual (b * Real.exp (-s))) 3
        (Set.Icc (0 : ℝ) 1) 0 y = 0 :=
    fun y => taylor3_Icc_zero_of_iteratedDeriv_zero _ hcd
      (inverseCubicResidual_zero _ ha)
      (inverseCubicResidual_iteratedDeriv_one_zero _ ha)
      (inverseCubicResidual_iteratedDeriv_two_zero _ ha)
      (inverseCubicResidual_iteratedDeriv_three_zero _ ha) y
  have hd4 : ∀ y ∈ Set.Icc (0 : ℝ) 1,
      ‖iteratedDeriv 4 (inverseCubicResidual (b * Real.exp (-s))) y‖ ≤
        max M 0 := by
    intro y hy
    have h1 := q8772_norm_iteratedDeriv_slice_le
      (fun z : ℝ × ℝ => inverseCubicResidual (b * Real.exp (-z.1)) z.2) hG s y
    have h2 := hM (s, y) ⟨hs, hy⟩
    exact (h1.trans h2).trans (le_max_left _ _)
  have := abs_le_of_taylor3_zero_of_d4_bound' _ hcd _ htay hd4 x hx
  linarith

/-- Exact algebra: the two-step residual through the two one-step residuals,
with the resulting bound. -/
private lemma d3s_alg_bound
    (Ab Au Av u v e1 e2 b B D : ℝ)
    (hAb : 0 < Ab) (hAu : 0 < Au) (hAv : 0 < Av) (hu : 0 < u) (hv : 0 < v)
    (hb0 : 0 ≤ b) (hB0 : 0 ≤ B)
    (he1 : e1 = (1 / Ab - 1) / u - Au) (he2 : e2 = (1 / Au - 1) / v - Av)
    (hu_le : u ≤ b) (hv_le : v ≤ b) (hAb_le : Ab ≤ B) (hAu_le : Au ≤ B)
    (h1 : |e1| ≤ D) (h2 : |e2| ≤ D) :
    |Ab - (1 + v * Av) / (1 + u + v * Av)| ≤ b * B * (D + b * B * D) := by
  have hD2pos : 0 < 1 + v * Av := by nlinarith [mul_pos hv hAv]
  have hD2 : 1 ≤ 1 + v * Av := by nlinarith [mul_pos hv hAv]
  have hq0 : 0 ≤ u / (1 + v * Av) := div_nonneg hu.le hD2pos.le
  have hD1 : 1 ≤ 1 + u / (1 + v * Av) := by linarith
  have hD1pos : 0 < 1 + u / (1 + v * Av) := by linarith
  have hD3 : 1 + u + v * Av ≠ 0 := by nlinarith [mul_pos hv hAv]
  have hAbne : Ab ≠ 0 := hAb.ne'
  have hAune : Au ≠ 0 := hAu.ne'
  have hune : u ≠ 0 := hu.ne'
  have hvne : v ≠ 0 := hv.ne'
  have hD2ne : 1 + v * Av ≠ 0 := hD2pos.ne'
  have hD1ne : 1 + u / (1 + v * Av) ≠ 0 := hD1pos.ne'
  have hid : Ab - (1 + v * Av) / (1 + u + v * Av) =
      -(u * Ab / (1 + u / (1 + v * Av))) *
        (e1 - v * e2 * Au / (1 + v * Av)) := by
    subst he1 he2
    field_simp
    ring
  rw [hid, abs_mul, abs_neg]
  have hA : |u * Ab / (1 + u / (1 + v * Av))| ≤ b * B := by
    rw [abs_of_nonneg (div_nonneg (mul_pos hu hAb).le hD1pos.le)]
    calc u * Ab / (1 + u / (1 + v * Av)) ≤ u * Ab :=
          div_le_self (mul_pos hu hAb).le hD1
      _ ≤ b * B := mul_le_mul hu_le hAb_le hAb.le hb0
  have hE : |v * e2 * Au / (1 + v * Av)| ≤ b * B * D := by
    rw [abs_div, abs_mul, abs_mul, abs_of_pos hv, abs_of_pos hAu,
      abs_of_pos hD2pos]
    calc v * |e2| * Au / (1 + v * Av) ≤ v * |e2| * Au :=
          div_le_self (mul_nonneg (mul_nonneg hv.le (abs_nonneg _)) hAu.le) hD2
      _ = v * Au * |e2| := by ring
      _ ≤ b * B * D :=
          mul_le_mul (mul_le_mul hv_le hAu_le hAu.le hb0) h2 (abs_nonneg _)
            (mul_nonneg hb0 hB0)
  have hBt : |e1 - v * e2 * Au / (1 + v * Av)| ≤ D + b * B * D :=
    (abs_sub _ _).trans (add_le_add h1 hE)
  exact mul_le_mul hA hBt (abs_nonneg _) (mul_nonneg hb0 hB0)

/-- Quartic bound for the two-step residual at a fixed positive parameter. -/
private lemma d3s_residual_quartic (b : ℝ) (hb : 0 < b) :
    ∃ K : ℝ, ∀ x ∈ Set.Ioc (0 : ℝ) 1,
      |cubicTwoStepResidual b x| ≤ K * x ^ 4 := by
  obtain ⟨C, hC0, hC⟩ := d3s_inv_uniform_quartic b hb
  obtain ⟨B, hB0, hB⟩ := cubicApprox_uniform_bound b hb
  refine ⟨b * B * (C + b * B * C), ?_⟩
  intro x hx
  have hx01 : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2⟩
  have hvu : b * Real.exp (-x) * Real.exp (-x) = b * Real.exp (-(2 : ℝ) * x) := by
    rw [mul_assoc, ← Real.exp_add]
    ring_nf
  have hupos : 0 < b * Real.exp (-x) := by positivity
  have hvpos : 0 < b * Real.exp (-(2 : ℝ) * x) := by positivity
  have hu_le : b * Real.exp (-x) ≤ b :=
    mul_le_of_le_one_right hb.le (Real.exp_le_one_iff.2 (by linarith [hx.1]))
  have hv_le : b * Real.exp (-(2 : ℝ) * x) ≤ b :=
    mul_le_of_le_one_right hb.le (Real.exp_le_one_iff.2 (by linarith [hx.1]))
  have he1 : |inverseCubicResidual b x| ≤ C * x ^ 4 := by
    have := hC 0 ⟨le_rfl, zero_le_one⟩ x hx01
    simpa using this
  have he2 : |inverseCubicResidual (b * Real.exp (-x)) x| ≤ C * x ^ 4 :=
    hC x hx01 x hx01
  have hres : cubicTwoStepResidual b x =
      cubicApprox b x -
        (1 + b * Real.exp (-(2 : ℝ) * x) * cubicApprox (b * Real.exp (-(2 : ℝ) * x)) x) /
          (1 + b * Real.exp (-x) +
            b * Real.exp (-(2 : ℝ) * x) * cubicApprox (b * Real.exp (-(2 : ℝ) * x)) x) := rfl
  rw [hres]
  have hmain := d3s_alg_bound (cubicApprox b x) (cubicApprox (b * Real.exp (-x)) x)
    (cubicApprox (b * Real.exp (-(2 : ℝ) * x)) x) (b * Real.exp (-x))
    (b * Real.exp (-(2 : ℝ) * x)) (inverseCubicResidual b x)
    (inverseCubicResidual (b * Real.exp (-x)) x) b B (C * x ^ 4)
    (q8772_cubicApprox_pos _ _) (q8772_cubicApprox_pos _ _) (q8772_cubicApprox_pos _ _)
    hupos hvpos hb.le hB0 rfl
    (by simp only [inverseCubicResidual, inverseStep, hvu])
    hu_le hv_le
    ((le_abs_self _).trans (hB b ⟨hb.le, le_rfl⟩ x hx01))
    ((le_abs_self _).trans (hB _ ⟨hupos.le, hu_le⟩ x hx01))
    he1 he2
  calc _ ≤ b * B * (C * x ^ 4 + b * B * (C * x ^ 4)) := hmain
    _ = b * B * (C + b * B * C) * x ^ 4 := by ring

/-- A `C^4` function with vanishing 2-jet at zero and a quartic bound on
`(0,1]` has vanishing third derivative at zero. -/
private lemma d3s_d3_of_quartic
    (f : ℝ → ℝ) (hf : ContDiff ℝ 4 f) (M K : ℝ)
    (h0 : f 0 = 0) (h1 : iteratedDeriv 1 f 0 = 0) (h2 : iteratedDeriv 2 f 0 = 0)
    (hM : ∀ x ∈ Set.Icc (0 : ℝ) 1, ‖iteratedDeriv 4 f x‖ ≤ M)
    (hK : ∀ x ∈ Set.Ioc (0 : ℝ) 1, |f x| ≤ K * x ^ 4) :
    iteratedDeriv 3 f 0 = 0 := by
  have hu : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) 1) :=
    uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1)
  have hmem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hw : ∀ k : ℕ, k ≤ 4 → ∀ y ∈ Set.Icc (0 : ℝ) 1,
      iteratedDerivWithin k f (Set.Icc (0 : ℝ) 1) y = iteratedDeriv k f y := by
    intro k hk y hy
    exact iteratedDerivWithin_eq_iteratedDeriv hu
      ((hf.of_le (by exact_mod_cast hk)).contDiffAt) hy
  have hT : ∀ x : ℝ, taylorWithinEval f 3 (Set.Icc (0 : ℝ) 1) 0 x =
      iteratedDeriv 3 f 0 / 6 * x ^ 3 := by
    intro x
    rw [taylor_within_apply]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    rw [hw 0 (by norm_num) 0 hmem, hw 1 (by norm_num) 0 hmem,
      hw 2 (by norm_num) 0 hmem, hw 3 (by norm_num) 0 hmem]
    simp [h0, h1, h2, Nat.factorial] <;> ring
  have hbound : ∀ x ∈ Set.Ioc (0 : ℝ) 1,
      |iteratedDeriv 3 f 0| * x ^ 3 ≤ (6 * K + M) * x ^ 4 := by
    intro x hx
    have hx01 : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2⟩
    have hC : ∀ y ∈ Set.Icc (0 : ℝ) 1,
        ‖iteratedDerivWithin (3 + 1) f (Set.Icc (0 : ℝ) 1) y‖ ≤ M := by
      intro y hy
      rw [hw 4 le_rfl y hy]
      exact hM y hy
    have hrem := taylor_mean_remainder_bound (n := 3) (by norm_num : (0 : ℝ) ≤ 1)
      hf.contDiffOn hx01 hC
    rw [hT x, Real.norm_eq_abs] at hrem
    have hrem' : |f x - iteratedDeriv 3 f 0 / 6 * x ^ 3| ≤ M * x ^ 4 / 6 := by
      simpa [Nat.factorial] using hrem
    have hfx := hK x hx
    have hx3 : 0 ≤ x ^ 3 := pow_nonneg hx.1.le 3
    have htri : |iteratedDeriv 3 f 0 / 6 * x ^ 3| ≤
        |f x| + |f x - iteratedDeriv 3 f 0 / 6 * x ^ 3| := by
      have := abs_sub (f x) (f x - iteratedDeriv 3 f 0 / 6 * x ^ 3)
      simpa using this
    rw [abs_mul, abs_div, abs_of_nonneg hx3] at htri
    norm_num at htri
    nlinarith
  by_contra hne
  have hdpos : 0 < |iteratedDeriv 3 f 0| := abs_pos.2 hne
  obtain ⟨c, hc_def⟩ : ∃ c : ℝ, c = |6 * K + M| + 1 := ⟨_, rfl⟩
  have hc : 0 < c := by rw [hc_def]; positivity
  obtain ⟨x, hx_def⟩ : ∃ x : ℝ, x = min 1 (|iteratedDeriv 3 f 0| / (2 * c)) := ⟨_, rfl⟩
  have hx0 : 0 < x := by
    rw [hx_def]; exact lt_min one_pos (div_pos hdpos (by linarith))
  have hx1 : x ≤ 1 := by rw [hx_def]; exact min_le_left _ _
  have h := hbound x ⟨hx0, hx1⟩
  have hx3 : 0 < x ^ 3 := pow_pos hx0 3
  have hcK : 6 * K + M ≤ c := by rw [hc_def]; linarith [le_abs_self (6 * K + M)]
  have h' : |iteratedDeriv 3 f 0| ≤ c * x := by
    have h4 : (6 * K + M) * x ^ 4 ≤ c * x ^ 4 :=
      mul_le_mul_of_nonneg_right hcK (by positivity)
    have h5 : |iteratedDeriv 3 f 0| * x ^ 3 ≤ (c * x) * x ^ 3 := by nlinarith
    exact le_of_mul_le_mul_right h5 hx3
  have hcx : c * x ≤ |iteratedDeriv 3 f 0| / 2 := by
    have hm : x ≤ |iteratedDeriv 3 f 0| / (2 * c) := by
      rw [hx_def]; exact min_le_right _ _
    calc c * x ≤ c * (|iteratedDeriv 3 f 0| / (2 * c)) :=
          mul_le_mul_of_nonneg_left hm hc.le
      _ = |iteratedDeriv 3 f 0| / 2 := by field_simp
  linarith

/-! ### Q8690 Lemma 19: third derivative cancellation -/

/-- Q8690 Lemma 19: third-order cancellation of the two-step residual. -/
private lemma cubicTwoStepResidual_d3_zero
    (b : ℝ) (hb : 0 ≤ b) :
    iteratedDeriv 3
      (fun x : ℝ => cubicTwoStepResidual b x) 0 = 0 := by
  by_cases hb0 : b = 0
  · subst b
    have hzero :
        (fun x : ℝ => cubicTwoStepResidual 0 x) =
          (fun _ : ℝ => (0 : ℝ)) := by
      funext x
      simp [cubicTwoStepResidual, twoStepMap,
        cubicApprox, exponentPrefix, leadingFactor]
      <;> norm_num
    rw [hzero]
    simp [iteratedDeriv_succ]
  · have hbpos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
    obtain ⟨M, -, hM⟩ := cubicTwoStepResidual_d4_uniform b hbpos
    obtain ⟨K, hK⟩ := d3s_residual_quartic b hbpos
    exact d3s_d3_of_quartic _ (cubicTwoStepResidual_contDiff_four b hb) M K
      (cubicTwoStepResidual_zero b hb) (cubicTwoStepResidual_d1_zero b hb)
      (cubicTwoStepResidual_d2_zero b hb) (hM b ⟨hb, le_rfl⟩) hK

/-- The degree-three Taylor polynomial of the two-step residual at zero
vanishes identically on the fixed interval `[0,1]`. -/
private lemma cubicTwoStepResidual_taylor3_Icc_zero
    (b x : ℝ) (hb : 0 ≤ b) :
    taylorWithinEval
      (fun t : ℝ => cubicTwoStepResidual b t)
      3 (Set.Icc (0 : ℝ) 1) 0 x = 0 := by
  exact taylor3_Icc_zero_of_iteratedDeriv_zero _
    (cubicTwoStepResidual_contDiff_four b hb)
    (cubicTwoStepResidual_zero b hb)
    (cubicTwoStepResidual_d1_zero b hb)
    (cubicTwoStepResidual_d2_zero b hb)
    (cubicTwoStepResidual_d3_zero b hb) x

/-- Q8690 Lemma 21: uniform quartic bound for the explicit two-step
cubic residual. -/
private lemma cubicTwoStepResidual_quartic_bound
    (a : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ b ∈ Set.Icc (0 : ℝ) a,
      ∀ x ∈ Set.Icc (0 : ℝ) 1,
        |cubicTwoStepResidual b x| ≤ C * x ^ 4 := by
  obtain ⟨M, hM0, hM⟩ := cubicTwoStepResidual_d4_uniform a ha
  refine ⟨M / 6, by positivity, ?_⟩
  intro b hb x hx
  exact abs_le_of_taylor3_zero_of_d4_bound' _ (cubicTwoStepResidual_contDiff_four b hb.1) M
    (fun y => cubicTwoStepResidual_taylor3_Icc_zero b y hb.1) (hM b hb) x hx

/-! ### Q8690 Lemma 23: one two-step error inequality -/

/-- The cubic approximation is nonnegative for every real parameter. -/
private lemma cubicApprox_nonneg (a x : ℝ) :
    0 ≤ cubicApprox a x := by
  unfold cubicApprox leadingFactor
  have hsqrt :
      0 ≤ Real.sqrt (1 + 4 * a) :=
    Real.sqrt_nonneg _
  have hden :
      0 < 1 + Real.sqrt (1 + 4 * a) := by
    linarith
  have hlead :
      0 < (2 : ℝ) / (1 + Real.sqrt (1 + 4 * a)) := by
    exact div_pos (by norm_num) hden
  exact (mul_pos hlead (Real.exp_pos _)).le

/-- Lemma 23: one two-step error inequality. -/
private lemma cubic_error_two_step
    (a b x C : ℝ)
    (ha : 0 < a)
    (hb : 0 < b) (hba : b ≤ a)
    (hx : 0 < x) (hx1 : x ≤ 1)
    (hres : |cubicTwoStepResidual b x| ≤ C * x ^ 4) :
    |R b x - cubicApprox b x| ≤
      contractionQ a *
        |R (b * Real.exp (-(2 : ℝ) * x)) x -
          cubicApprox (b * Real.exp (-(2 : ℝ) * x)) x| +
      C * x ^ 4 := by
  let u : ℝ := b * Real.exp (-x)
  let v : ℝ := b * Real.exp (-(2 : ℝ) * x)

  have hu : 0 < u := by
    dsimp [u]
    exact mul_pos hb (Real.exp_pos _)

  have hv : 0 < v := by
    dsimp [v]
    exact mul_pos hb (Real.exp_pos _)

  have hexp_le_one :
      Real.exp (-x) ≤ 1 := by
    exact Real.exp_le_one_iff.mpr (by linarith)

  have hub : u ≤ b := by
    dsimp [u]
    exact mul_le_of_le_one_right hb.le hexp_le_one

  have hua : u ≤ a :=
    hub.trans hba

  have harg :
      -(2 : ℝ) * x ≤ -x := by
    linarith

  have hexp_two_le :
      Real.exp (-(2 : ℝ) * x) ≤ Real.exp (-x) := by
    exact Real.exp_le_exp.mpr harg

  have hvu : v ≤ u := by
    dsimp [u, v]
    exact mul_le_mul_of_nonneg_left hexp_two_le hb.le

  have hy :
      0 ≤ R v x :=
    (R_mem_Icc_zero_one v x hv hx).1

  have hz :
      0 ≤ cubicApprox v x :=
    cubicApprox_nonneg v x

  have hcontract :
      |twoStepMap u v (R v x) -
          twoStepMap u v (cubicApprox v x)| ≤
        contractionQ a * |R v x - cubicApprox v x| := by
    have h :=
      twoStepMap_lipschitz_uniform
        a u v (R v x) (cubicApprox v x)
        ha hu.le hua hv.le hvu hy hz
    simpa [contractionQ] using h

  have hRtwo :
      R b x =
        twoStepMap u v (R v x) := by
    simpa [u, v] using
      (R_two_step b x hb hx)

  have hres_abs :
      |twoStepMap u v (cubicApprox v x) -
          cubicApprox b x| =
        |cubicTwoStepResidual b x| := by
    simpa [cubicTwoStepResidual, u, v] using
      (abs_sub_comm
        (twoStepMap u v (cubicApprox v x))
        (cubicApprox b x))

  have hdecomp :
      R b x - cubicApprox b x =
        (twoStepMap u v (R v x) -
          twoStepMap u v (cubicApprox v x)) +
        (twoStepMap u v (cubicApprox v x) -
          cubicApprox b x) := by
    rw [hRtwo]
    ring

  calc
    |R b x - cubicApprox b x|
        =
        |(twoStepMap u v (R v x) -
            twoStepMap u v (cubicApprox v x)) +
          (twoStepMap u v (cubicApprox v x) -
            cubicApprox b x)| := by
          rw [hdecomp]
    _ ≤
        |twoStepMap u v (R v x) -
            twoStepMap u v (cubicApprox v x)| +
        |twoStepMap u v (cubicApprox v x) -
          cubicApprox b x| := by
          exact abs_add_le _ _
    _ ≤
        contractionQ a * |R v x - cubicApprox v x| +
          |cubicTwoStepResidual b x| := by
          exact add_le_add hcontract (le_of_eq hres_abs)
    _ ≤
        contractionQ a * |R v x - cubicApprox v x| +
          C * x ^ 4 := by
          gcongr
    _ =
        contractionQ a *
          |R (b * Real.exp (-(2 : ℝ) * x)) x -
            cubicApprox (b * Real.exp (-(2 : ℝ) * x)) x| +
        C * x ^ 4 := by
          rfl

/-- Geometric contraction along an orbit. -/
private theorem contraction_orbit_bound
    (q D K : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) (hD : 0 ≤ D)
    (E : ℕ → ℝ) (hK : ∀ n, E n ≤ K)
    (hstep : ∀ n, E n ≤ q * E (n + 1) + D) :
    E 0 ≤ D / (1 - q) := by
  have hq : 0 < 1 - q := by linarith
  have key : ∀ n m : ℕ, E m ≤ q ^ n * K + D / (1 - q) := by
    intro n
    induction n with
    | zero =>
        intro m
        have : 0 ≤ D / (1 - q) := div_nonneg hD hq.le
        simp only [pow_zero, one_mul]
        linarith [hK m]
    | succ n ih =>
        intro m
        have h1 := hstep m
        have h2 := mul_le_mul_of_nonneg_left (ih (m + 1)) hq0
        have h3 : q * (q ^ n * K + D / (1 - q)) + D = q ^ (n + 1) * K + D / (1 - q) := by
          field_simp
          ring
        linarith
  have hlim : Tendsto (fun n : ℕ => q ^ n * K + D / (1 - q)) atTop (𝓝 (0 * K + D / (1 - q))) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const K).add_const _
  rw [zero_mul, zero_add] at hlim
  exact ge_of_tendsto' hlim (fun n => key n 0)

/-- Component 3: The cubic defect is O(x^4) as x → 0+. -/
theorem cubic_defect_O_x4 (a : ℝ) (ha : 0 < a) :
    (fun x : ℝ => R a x - cubicApprox a x) =O[atZeroPos] (fun x : ℝ => x ^ 4) := by
  obtain ⟨C, hC0, hC⟩ := cubicTwoStepResidual_quartic_bound a ha
  obtain ⟨B, hB0, hB⟩ := cubicApprox_uniform_bound a ha
  obtain ⟨hq0, hq1⟩ := contractionQ_bounds a ha
  have hbound : ∀ x ∈ Set.Ioc (0 : ℝ) 1,
      |R a x - cubicApprox a x| ≤ C * x ^ 4 / (1 - contractionQ a) := by
    intro x hx
    obtain ⟨hx0, hx1⟩ := hx
    let b : ℕ → ℝ := fun n => a * Real.exp (-(2 : ℝ) * x) ^ n
    have hexp_pos : 0 < Real.exp (-(2 : ℝ) * x) := Real.exp_pos _
    have hexp_le : Real.exp (-(2 : ℝ) * x) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have hb_pos : ∀ n, 0 < b n := fun n => mul_pos ha (pow_pos hexp_pos n)
    have hb_le : ∀ n, b n ≤ a := fun n =>
      mul_le_of_le_one_right ha.le (pow_le_one₀ hexp_pos.le hexp_le)
    have hb_succ : ∀ n, b (n + 1) = b n * Real.exp (-(2 : ℝ) * x) := by
      intro n; simp only [b, pow_succ]; ring
    let E : ℕ → ℝ := fun n => |R (b n) x - cubicApprox (b n) x|
    have hx01 : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx0.le, hx1⟩
    have hK : ∀ n, E n ≤ 1 + B := by
      intro n
      have hR := R_mem_Icc_zero_one (b n) x (hb_pos n) hx0
      have hA := hB (b n) ⟨(hb_pos n).le, hb_le n⟩ x hx01
      calc E n ≤ |R (b n) x| + |cubicApprox (b n) x| := abs_sub _ _
        _ ≤ 1 + B := by
          rw [abs_of_nonneg hR.1]; linarith [hR.2]
    have hstep : ∀ n, E n ≤ contractionQ a * E (n + 1) + C * x ^ 4 := by
      intro n
      have h := cubic_error_two_step a (b n) x C ha (hb_pos n) (hb_le n) hx0 hx1
        (hC (b n) ⟨(hb_pos n).le, hb_le n⟩ x hx01)
      simpa only [E, hb_succ n] using h
    have := contraction_orbit_bound (contractionQ a) (C * x ^ 4) (1 + B) hq0 hq1
      (by positivity) E hK hstep
    simpa [E, b] using this
  refine Asymptotics.IsBigO.of_bound (C / (1 - contractionQ a)) ?_
  have hmem : Set.Ioc (0 : ℝ) 1 ∈ atZeroPos := Ioc_mem_nhdsGT (by norm_num)
  filter_upwards [hmem] with x hx
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ x ^ 4)]
  calc |R a x - cubicApprox a x| ≤ C * x ^ 4 / (1 - contractionQ a) := hbound x hx
    _ = C / (1 - contractionQ a) * x ^ 4 := by ring

end RNotes.PartI.Chapter07.Entry_7_4_1_Components


