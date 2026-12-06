-- Prove2me | Definitions.hex_87.hex_5e.Def_RNotesQseries_Chapter07_d2
-- name    : RNotesQseries_Chapter07_d2
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T23:19:17.815312+00:00
-- url     : https://prove2.me/theorems/875ec947-291a-560f-9a2a-dec33a2592db
-- title:
--   q-series library module Chapter07 (rnote support copy)
-- statement:
--   Support module `Chapter07` of the Lean formalization of Chan, *An Invitation to $q$-Series*, copied verbatim except that the namespace `QseriesFormalization` is renamed to `RNotesQseries`. It supplies lemmas used by the formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I. It declares 4 names.
-- source:
--   H.-C. Chan, An Invitation to q-Series, World Scientific 2011; Lean module QseriesFormalization.Chapter07 of the qseries formalization, branch upgrade/lean-4.33 at 25b7e545d93bae73a6567e8998b231f301f0546a.

import Definitions.hex_a3.hex_84.Def_RNotesQseries_Chapter07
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

















/-- Lower bound on each q-Pochhammer factor: `‖1 - q^(k+1)‖ ≥ 1 - ‖q‖`. -/
theorem norm_one_sub_pow_ge (q : ℂ) (hq : ‖q‖ < 1) (k : ℕ) :
    1 - ‖q‖ ≤ ‖(1 : ℂ) - q ^ (k + 1)‖ := by
  have hqk : ‖q‖ ^ (k + 1) ≤ ‖q‖ := by
    calc ‖q‖ ^ (k + 1) ≤ ‖q‖ ^ 1 :=
          pow_le_pow_of_le_one (norm_nonneg q) hq.le (by omega)
      _ = ‖q‖ := pow_one _
  calc 1 - ‖q‖ ≤ 1 - ‖q‖ ^ (k + 1) := by linarith
    _ = ‖(1 : ℂ)‖ - ‖q ^ (k + 1)‖ := by simp [norm_pow]
    _ ≤ ‖(1 : ℂ) - q ^ (k + 1)‖ := norm_sub_norm_le 1 (q ^ (k + 1))

/-- Lower bound on q-Pochhammer norm: `‖(q;q)_n‖ ≥ (1 - ‖q‖)^n`. -/
theorem norm_qPochhammer_ge (q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    (1 - ‖q‖) ^ n ≤ ‖qPochhammer q n‖ := by
  induction n with
  | zero => simp [qPochhammer]
  | succ n ih =>
    rw [qPochhammer_succ, norm_mul, pow_succ]
    exact mul_le_mul ih (norm_one_sub_pow_ge q hq n) (by linarith) (by positivity)



/-- The terms of J(x,q) are summable for `‖q‖ < 1`. -/
theorem summable_rrJTerm (x q : ℂ) (hq : ‖q‖ < 1) :
    Summable (rrJTerm x q) := by
  have h1q : (0 : ℝ) < 1 - ‖q‖ := by linarith
  set C := ‖x‖ / (1 - ‖q‖) with hC_def
  have hC_nn : 0 ≤ C := div_nonneg (norm_nonneg x) h1q.le
  have hqtend : Tendsto (fun n : ℕ => C * ‖q‖ ^ n) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq)
  obtain ⟨N₀, hN₀⟩ : ∃ N₀, ∀ n ≥ N₀, C * ‖q‖ ^ n < 1 / 2 :=
    (hqtend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).exists_forall_of_atTop
  have hgeom : Summable fun n : ℕ => ((1 : ℝ) / 2) ^ n :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  exact hgeom.of_norm_bounded_eventually_nat (by
    rw [Filter.eventually_atTop]
    refine ⟨N₀, fun n hn => ?_⟩
    have hqn_bound : C * ‖q‖ ^ n < 1 / 2 := hN₀ n hn
    have hden_ge : (1 - ‖q‖) ^ n ≤ ‖qPochhammer q n‖ := norm_qPochhammer_ge q hq n
    simp only [rrJTerm, norm_div, norm_mul, norm_pow]
    calc ‖x‖ ^ n * ‖q‖ ^ (n * n) / ‖qPochhammer q n‖
        ≤ ‖x‖ ^ n * ‖q‖ ^ (n * n) / (1 - ‖q‖) ^ n := by
          exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge
      _ = C ^ n * ‖q‖ ^ (n * n) := by rw [hC_def, div_pow]; ring
      _ = (C * ‖q‖ ^ n) ^ n := by rw [mul_pow]; ring_nf
      _ ≤ (1 / 2) ^ n := pow_le_pow_left₀ (by positivity) (le_of_lt hqn_bound) n)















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



end Complex

end Ch07
end PartII
end RNotesQseries


