-- Prove2me | Definitions.hex_a3.hex_84.Def_RNotesQseries_Chapter07
-- name    : RNotesQseries_Chapter07
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T08:01:41.620507+00:00
-- url     : https://prove2.me/theorems/a3849f86-6b8a-5768-9886-43488b5fe443
-- title:
--   q-series library module Chapter07 (rnote support copy)
-- statement:
--   Support module `Chapter07` of the Lean formalization of Chan, *An Invitation to $q$-Series*, copied verbatim except that the namespace `QseriesFormalization` is renamed to `RNotesQseries`. It supplies lemmas used by the formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I. It declares 7 names.
-- source:
--   H.-C. Chan, An Invitation to q-Series, World Scientific 2011; Lean module QseriesFormalization.Chapter07 of the qseries formalization, branch upgrade/lean-4.33 at 25b7e545d93bae73a6567e8998b231f301f0546a.

import Definitions.hex_1d.hex_7e.Def_RNotesQseries_Basic
import Definitions.hex_64.hex_8b.Def_RNotesQseries_Chapter04

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Chapter 7 — Part II: Rogers-Ramanujan: first proof (functional equation)

(Hei-Chi Chan, *An Invitation to q-Series*, Ch 7, pp. 47-52.)

Stub: definitions and theorem statements to be filled in as we work
through the chapter.
-/

namespace RNotesQseries
namespace PartII
namespace Ch07

section Field

variable {R : Type*} [Field R]






























































































/-! ### Theorem 7.3 — The a-deformed Rogers-Ramanujan identity (Chan Eq. 7.4)

The exponent `λ(r) = r(5r+1)/2` (Chan Eq. 7.5) and the function
`C_r(a) = 1 / ((q)_1 (q)_2 ⋯ (q)_r (aq^r)(aq^{r+1})⋯)`
(Chan Eq. 7.6). Theorem 7.3 states:
  `∑_{n≥0} q^{n²+(1-m)n} a^n / (q)_n
     = ∑_{r≥0} (-1)^r a^{2r} q^{λ(r)-mr} (1 - a^m q^{2mr}) C_r(a)`.
Setting `m = 2, a = q` recovers the first Rogers-Ramanujan identity. -/


















/-! ### Rogers-Ramanujan functional equation (Chan §7.1)

The generalized Rogers-Ramanujan function is
`J(x, q, N) = ∑_{n=0}^N x^n q^{n²} / (q;q)_n`.

The key functional equation is  `J(x) - J(xq) = xq · J(xq², N-1)`,
which holds termwise because `x^n q^{n²} (1 - q^n) / (q;q)_n`
telescopes via `(1 - q^n) / (q;q)_n = 1 / (q;q)_{n-1}`. -/





























/-! The finite functional equation:
`rrJ x q (N+1) - rrJ (x*q) q (N+1) = x*q * rrJ (x*q²) q N`

under appropriate nonvanishing of `(q;q)_n` for `n ≤ N+1`. -/







/-! #### General functional equation by induction

The finite functional equation `J(x, N+1) - J(xq, N+1) = xq · J(xq², N)`
holds for all `N` under nonvanishing of `(q;q)_m` for `m ≤ N+1`. -/









end Field

/-! ### Infinite Rogers-Ramanujan series: convergence infrastructure

For complex `q` with `‖q‖ < 1`, the finite q-Pochhammer `(q;q)_n` is nonzero,
and the terms `x^n q^{n²} / (q;q)_n` decay super-exponentially. -/

section Complex

open scoped Topology
open Filter

/-- Each factor `(1 - q^{k+1})` is nonzero when `‖q‖ < 1`. -/
theorem one_sub_pow_ne_zero_of_norm_lt_one (q : ℂ) (hq : ‖q‖ < 1) (k : ℕ) :
    (1 : ℂ) - q ^ (k + 1) ≠ 0 := by
  have hne : q ^ (k + 1) ≠ 1 := by
    intro heq
    have h1 : ‖q ^ (k + 1)‖ = 1 := by rw [heq]; simp
    rw [norm_pow] at h1
    have h2 : ‖q‖ ^ (k + 1) < 1 := by
      calc ‖q‖ ^ (k + 1) ≤ ‖q‖ ^ 1 := by
            apply pow_le_pow_of_le_one (norm_nonneg q) hq.le (by omega)
          _ < 1 := by simpa using hq
    linarith
  exact sub_ne_zero.mpr (Ne.symm hne)

/-- The finite q-Pochhammer symbol `(q;q)_n` is nonzero when `‖q‖ < 1`. -/
theorem qPochhammer_ne_zero_of_norm_lt_one (q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    qPochhammer q n ≠ 0 := by
  induction n with
  | zero => simp [qPochhammer]
  | succ n ih =>
    rw [qPochhammer_succ]
    exact mul_ne_zero ih (one_sub_pow_ne_zero_of_norm_lt_one q hq n)

















/-- The `n`-th term of J(x,q): `x^n * q^{n²} / (q;q)_n`. -/
noncomputable def rrJTerm (x q : ℂ) (n : ℕ) : ℂ :=
  x ^ n * q ^ (n * n) / qPochhammer q n



/-- The infinite Rogers-Ramanujan series `J(x, q) = ∑_{n≥0} x^n q^{n²} / (q;q)_n`. -/
noncomputable def rrJInf (x q : ℂ) : ℂ := ∑' n, rrJTerm x q n

/-- `rrJTerm` agrees with the summand in the finite `rrJ`. -/
theorem rrJTerm_eq (x q : ℂ) (n : ℕ) :
    rrJTerm x q n = x ^ n * q ^ (n * n) / qPochhammer q n := rfl











/-- Bridge: `natSum f N = ∑ n in Finset.range (N+1), f n`. -/
private theorem natSum_eq_sum_range' (f : ℕ → ℂ) (N : ℕ) :
    natSum f N = ∑ n ∈ Finset.range (N + 1), f n := by
  induction N with
  | zero => simp [natSum]
  | succ N ih => simp [natSum, ih, Finset.sum_range_succ]

















































/-! ## Rogers-Ramanujan first identity — Step 4 (conditional on Step 1 reduction)

Given the **Step 1** sum-to-theta reduction (proved separately via Schur+Tannery),
we can derive the R-R first/second product form. This conditional theorem makes
the dependency explicit. -/

/-- R-R first identity given Step 1: `rrJInf 1 q · (q;q)_∞ = ∑'_j (-1)^j q^(j(5j+1)/2)`. -/
theorem rogersRamanujan_first_given_step1
    (q : ℂ) (hq : ‖q‖ < 1) (hq_ne : q ≠ 0)
    (h_step1 :
      rrJInf 1 q * PartI.Ch04.eulerPentagonalInfiniteProduct q =
        ∑' j : ℤ, (-1 : ℂ) ^ j * q ^ (j * (5 * j + 1) / 2)) :
    rrJInf 1 q * (∏' n : ℕ, PartI.Ch04.rrMod5Factor q 1 n) *
      (∏' n : ℕ, PartI.Ch04.rrMod5Factor q 4 n) = 1 := by
  -- LHS goal · (∏'·2)·(∏'·3)·(∏'·5) = rrJInf 1 q · (q;q)_∞ = ∑'_j ... = (∏'·5)·(∏'·3)·(∏'·2).
  -- Combined: rrJInf 1 q · (∏'·1)·(∏'·4) = 1.
  have h_step2 := PartI.Ch04.theta_sum_1_eq_mod5_product q hq hq_ne
  have h_step3 := PartI.Ch04.eulerPentagonalInfiniteProduct_eq_mod5_regroup q hq
  have h_ne5 := PartI.Ch04.tprod_rrMod5Factor_ne_zero q hq 5 (by norm_num)
  have h_ne3 := PartI.Ch04.tprod_rrMod5Factor_ne_zero q hq 3 (by norm_num)
  have h_ne2 := PartI.Ch04.tprod_rrMod5Factor_ne_zero q hq 2 (by norm_num)
  -- Substitute everything; multiply both sides by (∏'·2)·(∏'·3)·(∏'·5).
  have h_combined :
      rrJInf 1 q *
        ((∏' n, PartI.Ch04.rrMod5Factor q 1 n) *
         (∏' n, PartI.Ch04.rrMod5Factor q 2 n) *
         (∏' n, PartI.Ch04.rrMod5Factor q 3 n) *
         (∏' n, PartI.Ch04.rrMod5Factor q 4 n) *
         (∏' n, PartI.Ch04.rrMod5Factor q 5 n)) =
      (∏' n, PartI.Ch04.rrMod5Factor q 5 n) *
      (∏' n, PartI.Ch04.rrMod5Factor q 3 n) *
      (∏' n, PartI.Ch04.rrMod5Factor q 2 n) := by
    rw [show
        rrJInf 1 q *
          ((∏' n, PartI.Ch04.rrMod5Factor q 1 n) *
           (∏' n, PartI.Ch04.rrMod5Factor q 2 n) *
           (∏' n, PartI.Ch04.rrMod5Factor q 3 n) *
           (∏' n, PartI.Ch04.rrMod5Factor q 4 n) *
           (∏' n, PartI.Ch04.rrMod5Factor q 5 n)) =
        (rrJInf 1 q * PartI.Ch04.eulerPentagonalInfiniteProduct q) by
      rw [h_step3]]
    rw [h_step1, h_step2]
  -- From h_combined, cancel (∏'·2)·(∏'·3)·(∏'·5) on both sides.
  have h_factor :
      (∏' n, PartI.Ch04.rrMod5Factor q 2 n) *
      (∏' n, PartI.Ch04.rrMod5Factor q 3 n) *
      (∏' n, PartI.Ch04.rrMod5Factor q 5 n) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero h_ne2 h_ne3) h_ne5
  have h_simplified :
      rrJInf 1 q * (∏' n, PartI.Ch04.rrMod5Factor q 1 n) *
        (∏' n, PartI.Ch04.rrMod5Factor q 4 n) *
      ((∏' n, PartI.Ch04.rrMod5Factor q 2 n) *
       (∏' n, PartI.Ch04.rrMod5Factor q 3 n) *
       (∏' n, PartI.Ch04.rrMod5Factor q 5 n)) =
      (∏' n, PartI.Ch04.rrMod5Factor q 2 n) *
      (∏' n, PartI.Ch04.rrMod5Factor q 3 n) *
      (∏' n, PartI.Ch04.rrMod5Factor q 5 n) := by
    have := h_combined
    linear_combination this
  -- Cancel the nonzero factor.
  have := mul_right_cancel₀ h_factor (h_simplified.trans (one_mul _).symm)
  exact this

end Complex

end Ch07
end PartII
end RNotesQseries


