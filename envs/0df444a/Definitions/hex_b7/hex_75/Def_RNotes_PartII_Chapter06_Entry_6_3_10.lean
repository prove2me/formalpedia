-- Prove2me | Definitions.hex_b7.hex_75.Def_RNotes_PartII_Chapter06_Entry_6_3_10
-- name    : RNotes_PartII_Chapter06_Entry_6_3_10
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T02:43:37.372516+00:00
-- url     : https://prove2.me/theorems/b775c990-df20-5117-8603-6b3bdfe6799c
-- title:
--   Lost Notebook formalization support module PartII.Chapter06.Entry_6_3_10
-- statement:
--   Support module `RNotes.PartII.Chapter06.Entry_6_3_10` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 49 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter06.Entry_6_3_10 of the rnote repository at ff7e780a.

import Definitions.hex_37.hex_03.Def_RNotes_Foundation_AnalyticQPochhammer
import Definitions.hex_3f.hex_77.Def_RNotes_Foundation_FiniteAnalyticQPochhammer
import Definitions.hex_33.hex_a8.Def_RNotes_Foundation_AnalyticQBinomial
import Definitions.hex_da.hex_18.Def_RNotes_PartII_Chapter01_EntirePochSeries
import Definitions.hex_37.hex_4b.Def_RNotes_PartII_Chapter01_Entry_1_4_3
import Definitions.hex_85.hex_e6.Def_RNotes_Upstream_QSeries
import Mathlib.Analysis.Calculus.SmoothSeries

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Part II, Entry 6.3.10

Andrews--Berndt, *Ramanujan's Lost Notebook, Part II*, Entry 6.3.10 is a
displayed identity of source kind `identity`.  The exact source record is
`AB-LN-P2-C06-ENTRY-06.03.10-P01`: notebook page 29, printed pages 123--124,
and one-based full-volume PDF pages 131--132.  The display has sums from
`n = 0` to infinity and inherits the Chapter 6 condition `‖q‖ < 1`.

The display is encoded over complex `q` because the printed line gives no
local real-variable restriction.  In the proof immediately below it, the
authors explicitly say to assume that `q` is real before replacing `q` by
`-q`; `sourceProofRestriction` records that proof-only restriction instead of
silently adding it to the displayed source domain.  Whether that proof line
has been extended to the complex statement is an explicit blocker for later
proof work.  The denominator regularity needed for an ordinary quotient
reading is kept separate in `LiteralAdmissible`.
-/

namespace RNotes.PartII.Chapter06.Entry_6_3_10

open RNotes
open scoped BigOperators

noncomputable section

/-- Stable source identifier for the sole candidate part in Entry 6.3.10. -/
def candidateSourceId : String :=
  "AB-LN-P2-C06-ENTRY-06.03.10-P01"

/-- Human-readable notebook, printed-page, and one-based PDF locators for the
source display encoded in this module. -/
def sourceLocator : String :=
  "notebook p. 29; printed pp. 123--124; full-volume PDF pp. 131--132"

/-- The source kind is a displayed infinite-series identity with a proof. -/
def sourceKind : String := "displayed identity"

/-- The source status records the proof-only real-`q` restriction and the
fact that this module does not settle its complex extension. -/
def sourceStatus : String :=
  "literal complex display retained; proof says q is real; complex proof extension is an explicit blocker"

/-! ## Source domain and ordinary quotient obligations -/

/-- The inherited Chapter 6 open disk; the display gives no additional local
condition on `q`. -/
def printedDomain (q : ℂ) : Prop :=
  ‖q‖ < 1

/-- The real-variable restriction explicitly introduced in the printed proof,
represented for a complex parameter by vanishing imaginary part. -/
def sourceProofRestriction (q : ℂ) : Prop :=
  q.im = 0

/-- Nonvanishing of the finite denominator in the left series and of the
infinite product denominator on the right. -/
def LiteralAdmissible (q : ℂ) : Prop :=
  (∀ n : ℕ,
    Upstream.finiteQPoch (-q ^ 4) (q ^ 4) n ≠ 0) ∧
  qPochhammerInfinity (q ^ 8) (q ^ 8) ≠ 0

/-- `LiteralAdmissible` is not an independent restriction: both displayed
denominator families are automatically regular throughout the printed
domain.  `‖q‖<1` gives `‖q^4‖<1` and `‖q^8‖<1`, and a finite (respectively
infinite) q-Pochhammer product with both its parameter and its base strictly
inside the open unit disk is always nonzero. -/
theorem literalAdmissible_of_printedDomain (q : ℂ) (hq : printedDomain q) :
    LiteralAdmissible q := by
  have hq4 : ‖q ^ 4‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hq8 : ‖q ^ 8‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  refine ⟨fun n => ?_, ?_⟩
  · exact finiteQPoch_ne_zero_of_norm_lt_one (-q ^ 4) (q ^ 4)
      (by simpa using hq4) hq4 n
  · exact qPochhammerInfinity_ne_zero_of_norm_lt_one (q ^ 8) (q ^ 8) hq8 hq8

/-! ## Literal source series -/

/-- The left summand in Entry 6.3.10. -/
noncomputable def leftTerm (q : ℂ) (n : ℕ) : ℂ :=
  Upstream.finiteQPoch (-q) (q ^ 2) n * q ^ (2 * n) /
    Upstream.finiteQPoch (-q ^ 4) (q ^ 4) n

/-- The left series in the source display. -/
noncomputable def leftSeries (q : ℂ) : ℂ :=
  ∑' n : ℕ, leftTerm q n

/-- The signed triangular-number summand on the first right-hand branch. -/
noncomputable def partialThetaTerm (q : ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n * q ^ (n * (n + 1) / 2)

/-- The first right-hand series in Entry 6.3.10. -/
noncomputable def partialThetaSeries (q : ℂ) : ℂ :=
  ∑' n : ℕ, partialThetaTerm q n

/-- The triangular-number series denoted by `ψ(q)` in the source. -/
noncomputable def psiTerm (q : ℂ) (n : ℕ) : ℂ :=
  q ^ (n * (n + 1) / 2)

/-- The source's `ψ(q)` series. -/
noncomputable def psi (q : ℂ) : ℂ :=
  ∑' n : ℕ, psiTerm q n

/-- The correction summand with exponent `12*n^2 + 8*n` and factor
`1 + q^(8*n+4)`. -/
noncomputable def correctionTerm (q : ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n * q ^ (12 * n ^ 2 + 8 * n) *
    (1 + q ^ (8 * n + 4))

/-- The second right-hand series in Entry 6.3.10. -/
noncomputable def correctionSeries (q : ℂ) : ℂ :=
  ∑' n : ℕ, correctionTerm q n

/-- The literal identity displayed as Entry 6.3.10.  The source factor
`q*ψ(q)/(q^8;q^8)_∞` is kept as written. -/
noncomputable def literalStatement (q : ℂ) : Prop :=
  leftSeries q =
    partialThetaSeries q +
      (q * psi q / qPochhammerInfinity (q ^ 8) (q ^ 8)) *
        correctionSeries q

/-! ## Differentiability on the printed disk

Each right-hand series has a triangular-number exponent.  The lemmas below
establish `HasDerivAt` for `psi` and `partialThetaSeries` on the whole
printed disk `‖q‖ < 1`; this is the differentiability half of the
analytic-continuation bridge needed to remove the source proof's real-`q`
restriction from `literalStatement`.  `leftSeries` and `correctionSeries`
differentiability, and the final identity-theorem application, remain the
next concrete step. -/

private theorem triangular_le_sq (n : ℕ) : RNotesQseries.triangular n ≤ n ^ 2 := by
  rw [RNotesQseries.triangular]
  rcases n with _ | m
  · simp
  · rw [Nat.div_le_iff_le_mul_add_pred (by norm_num)]
    nlinarith

private theorem n_le_triangular (n : ℕ) : n ≤ RNotesQseries.triangular n := by
  rcases n with _ | m
  · simp
  · rw [RNotesQseries.triangular_succ]
    omega

private theorem triangular_pos_of_ne_zero {n : ℕ} (hn : n ≠ 0) :
    RNotesQseries.triangular n ≠ 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [RNotesQseries.triangular_succ]
  omega

/-- The shared triangular-tail summability majorant used by every
per-term derivative bound below. -/
private theorem summable_triangular_deriv_majorant (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) :
    Summable (fun n : ℕ =>
      (1 / r) * ((RNotesQseries.triangular n : ℝ) *
        r ^ RNotesQseries.triangular n)) := by
  have hb : ∀ n : ℕ,
      (RNotesQseries.triangular n : ℝ) * r ^ RNotesQseries.triangular n ≤
        (n : ℝ) ^ 2 * r ^ n := by
    intro n
    have h1 : (RNotesQseries.triangular n : ℝ) ≤ (n : ℝ) ^ 2 := by
      exact_mod_cast triangular_le_sq n
    have h2 : r ^ RNotesQseries.triangular n ≤ r ^ n :=
      pow_le_pow_of_le_one hr0.le hr1.le (n_le_triangular n)
    calc (RNotesQseries.triangular n : ℝ) * r ^ RNotesQseries.triangular n
        ≤ (n : ℝ) ^ 2 * r ^ RNotesQseries.triangular n := by gcongr
      _ ≤ (n : ℝ) ^ 2 * r ^ n := by gcongr
  have hmajor : Summable (fun n : ℕ =>
      (RNotesQseries.triangular n : ℝ) * r ^ RNotesQseries.triangular n) := by
    apply Summable.of_nonneg_of_le (fun n => by positivity) hb
    exact summable_pow_mul_geometric_of_norm_lt_one 2
      (by rwa [Real.norm_of_nonneg hr0.le])
  exact hmajor.mul_left _

/-- Differentiability of a triangular-exponent series at a fixed point,
given each summand's coefficient is a unimodular sign. -/
private theorem hasDerivAt_signedTriangularSeries (c : ℕ → ℂ) (hc : ∀ n, ‖c n‖ ≤ 1)
    (z : ℂ) (hz : ‖z‖ < 1) :
    HasDerivAt (fun q : ℂ => ∑' n : ℕ, c n * q ^ RNotesQseries.triangular n)
      (∑' n : ℕ, c n * (RNotesQseries.triangular n : ℂ) *
        z ^ (RNotesQseries.triangular n - 1)) z := by
  set r : ℝ := (‖z‖ + 1) / 2 with hr_def
  have hzr : ‖z‖ < r := by rw [hr_def]; linarith
  have hr1 : r < 1 := by rw [hr_def]; linarith [hz]
  have hr0 : 0 < r := by rw [hr_def]; linarith [norm_nonneg z]
  have hu := summable_triangular_deriv_majorant r hr0 hr1
  have hg : ∀ n (y : ℂ), y ∈ Metric.ball (0 : ℂ) r →
      HasDerivAt (fun q : ℂ => c n * q ^ RNotesQseries.triangular n)
        (c n * (RNotesQseries.triangular n : ℂ) *
          y ^ (RNotesQseries.triangular n - 1)) y := by
    intro n y _hy
    have := (hasDerivAt_pow (RNotesQseries.triangular n) y).const_mul (c n)
    simpa [mul_assoc] using this
  have hg' : ∀ n (y : ℂ), y ∈ Metric.ball (0 : ℂ) r →
      ‖c n * (RNotesQseries.triangular n : ℂ) *
          y ^ (RNotesQseries.triangular n - 1)‖ ≤
        (1 / r) * ((RNotesQseries.triangular n : ℝ) *
          r ^ RNotesQseries.triangular n) := by
    intro n y hy
    rw [Metric.mem_ball, dist_zero_right] at hy
    have hcn : ‖c n * (RNotesQseries.triangular n : ℂ) *
        y ^ (RNotesQseries.triangular n - 1)‖ ≤
          ‖(RNotesQseries.triangular n : ℂ) *
            y ^ (RNotesQseries.triangular n - 1)‖ := by
      simp only [norm_mul]
      calc ‖c n‖ * ‖(RNotesQseries.triangular n : ℂ)‖ *
              ‖y ^ (RNotesQseries.triangular n - 1)‖
          ≤ 1 * ‖(RNotesQseries.triangular n : ℂ)‖ *
              ‖y ^ (RNotesQseries.triangular n - 1)‖ := by
            gcongr
            exact hc n
        _ = ‖(RNotesQseries.triangular n : ℂ)‖ *
              ‖y ^ (RNotesQseries.triangular n - 1)‖ := by ring
    refine hcn.trans ?_
    simp only [norm_mul, norm_pow, Complex.norm_natCast]
    rcases Nat.eq_zero_or_pos (RNotesQseries.triangular n) with htz | htpos
    · simp [htz]
    · have hpow_le : ‖y‖ ^ (RNotesQseries.triangular n - 1) ≤
          r ^ (RNotesQseries.triangular n - 1) :=
        pow_le_pow_left₀ (norm_nonneg y) hy.le _
      have hstep : r ^ RNotesQseries.triangular n =
          r ^ (RNotesQseries.triangular n - 1) * r := by
        rw [← pow_succ]
        congr 1
        omega
      rw [hstep]
      calc (RNotesQseries.triangular n : ℝ) *
            ‖y‖ ^ (RNotesQseries.triangular n - 1)
          ≤ (RNotesQseries.triangular n : ℝ) *
              r ^ (RNotesQseries.triangular n - 1) := by gcongr
        _ = (1 / r) * ((RNotesQseries.triangular n : ℝ) *
              (r ^ (RNotesQseries.triangular n - 1) * r)) := by field_simp
  have hg0 : Summable (fun n : ℕ => c n * (0 : ℂ) ^ RNotesQseries.triangular n) := by
    apply summable_of_ne_finset_zero (s := {0})
    intro n hn
    simp only [Finset.mem_singleton] at hn
    rw [zero_pow (triangular_pos_of_ne_zero hn), mul_zero]
  have hy0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) r := by simp [Metric.mem_ball, hr0]
  have hyz : z ∈ Metric.ball (0 : ℂ) r := by simp [Metric.mem_ball, dist_zero_right, hzr]
  exact hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
    (convex_ball 0 r).isPreconnected hg hg' hy0 hg0 hyz

/-- `psi` is differentiable throughout the printed disk. -/
theorem hasDerivAt_psi (z : ℂ) (hz : ‖z‖ < 1) :
    HasDerivAt psi (∑' n : ℕ, (RNotesQseries.triangular n : ℂ) *
      z ^ (RNotesQseries.triangular n - 1)) z := by
  have h := hasDerivAt_signedTriangularSeries (fun _ => 1) (fun n => by norm_num) z hz
  first | exact h | (have hsimpa_aux := h; simp [psi, psiTerm] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := h; simp [psi, psiTerm] at hsimpa_aux ⊢; exact hsimpa_aux) | simpa [psi, psiTerm] using h

/-- `partialThetaSeries` is differentiable throughout the printed disk. -/
theorem hasDerivAt_partialThetaSeries (z : ℂ) (hz : ‖z‖ < 1) :
    HasDerivAt partialThetaSeries
      (∑' n : ℕ, (-1 : ℂ) ^ n * (RNotesQseries.triangular n : ℂ) *
        z ^ (RNotesQseries.triangular n - 1)) z := by
  have h := hasDerivAt_signedTriangularSeries (fun n => (-1 : ℂ) ^ n)
    (fun n => by simp) z hz
  first | exact h | (have hsimpa_aux := h; simp [partialThetaSeries, partialThetaTerm] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := h; simp [partialThetaSeries, partialThetaTerm] at hsimpa_aux ⊢; exact hsimpa_aux) | simpa [partialThetaSeries, partialThetaTerm] using h

set_option maxHeartbeats 1000000
private theorem summable_poly_deriv_majorant (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
    (e : ℕ → ℕ) (he_ge : ∀ n, n ≤ e n) (he_le : ∀ n, (e n : ℝ) ≤ 12 * ((n:ℝ)+1)^2) :
    Summable (fun n : ℕ => (1 / r) * ((e n : ℝ) * r ^ (e n))) := by
  have hnp1 : Summable (fun n : ℕ => (12:ℝ) * (2 * ((n:ℝ)^2+1)) * r ^ n) := by
    have h1 : Summable (fun n : ℕ => (n:ℝ)^2 * r^n) :=
      summable_pow_mul_geometric_of_norm_lt_one 2 (by rwa [Real.norm_of_nonneg hr0.le])
    have h2 : Summable (fun n : ℕ => r^n) :=
      summable_geometric_of_lt_one hr0.le hr1
    have := (h1.mul_left (24:ℝ)).add (h2.mul_left (24:ℝ))
    apply this.congr
    intro n; ring
  have hb : ∀ n : ℕ, (e n : ℝ) * r ^ (e n) ≤ (12:ℝ) * (2 * ((n:ℝ)^2+1)) * r ^ n := by
    intro n
    have h1 : (e n : ℝ) ≤ 12 * ((n:ℝ)+1)^2 := he_le n
    have h2 : r ^ (e n) ≤ r ^ n := pow_le_pow_of_le_one hr0.le hr1.le (he_ge n)
    have h3 : ((n:ℝ)+1)^2 ≤ 2*((n:ℝ)^2+1) := by nlinarith [sq_nonneg ((n:ℝ)-1)]
    calc (e n : ℝ) * r ^ (e n) ≤ 12*((n:ℝ)+1)^2 * r ^ (e n) := by gcongr
      _ ≤ 12*((n:ℝ)+1)^2 * r ^ n := by gcongr
      _ ≤ 12*(2*((n:ℝ)^2+1)) * r ^ n := by gcongr
  have hmajor : Summable (fun n : ℕ => (e n : ℝ) * r ^ (e n)) :=
    Summable.of_nonneg_of_le (fun n => by positivity) hb hnp1
  exact hmajor.mul_left _

private theorem hasDerivAt_signedPolySeries (c : ℕ → ℂ) (hc : ∀ n, ‖c n‖ ≤ 1)
    (e : ℕ → ℕ) (he_ge : ∀ n, n ≤ e n) (he_le : ∀ n, (e n : ℝ) ≤ 12 * ((n:ℝ)+1)^2)
    (he_pos : ∀ n, n ≠ 0 → e n ≠ 0)
    (z : ℂ) (hz : ‖z‖ < 1) :
    HasDerivAt (fun q : ℂ => ∑' n : ℕ, c n * q ^ (e n))
      (∑' n : ℕ, c n * (e n : ℂ) * z ^ (e n - 1)) z := by
  set r : ℝ := (‖z‖ + 1) / 2 with hr_def
  have hzr : ‖z‖ < r := by rw [hr_def]; linarith
  have hr1 : r < 1 := by rw [hr_def]; linarith [hz]
  have hr0 : 0 < r := by rw [hr_def]; linarith [norm_nonneg z]
  have hu := summable_poly_deriv_majorant r hr0 hr1 e he_ge he_le
  have hg : ∀ n (y : ℂ), y ∈ Metric.ball (0 : ℂ) r →
      HasDerivAt (fun q : ℂ => c n * q ^ (e n))
        (c n * (e n : ℂ) * y ^ (e n - 1)) y := by
    intro n y _hy
    have := (hasDerivAt_pow (e n) y).const_mul (c n)
    simpa [mul_assoc] using this
  have hg' : ∀ n (y : ℂ), y ∈ Metric.ball (0 : ℂ) r →
      ‖c n * (e n : ℂ) * y ^ (e n - 1)‖ ≤
        (1 / r) * ((e n : ℝ) * r ^ (e n)) := by
    intro n y hy
    rw [Metric.mem_ball, dist_zero_right] at hy
    have hcn : ‖c n * (e n : ℂ) * y ^ (e n - 1)‖ ≤
          ‖(e n : ℂ) * y ^ (e n - 1)‖ := by
      simp only [norm_mul]
      calc ‖c n‖ * ‖(e n : ℂ)‖ * ‖y ^ (e n - 1)‖
          ≤ 1 * ‖(e n : ℂ)‖ * ‖y ^ (e n - 1)‖ := by
            gcongr
            exact hc n
        _ = ‖(e n : ℂ)‖ * ‖y ^ (e n - 1)‖ := by ring
    refine hcn.trans ?_
    simp only [norm_mul, norm_pow, Complex.norm_natCast]
    rcases Nat.eq_zero_or_pos (e n) with htz | htpos
    · simp [htz]
    · have hpow_le : ‖y‖ ^ (e n - 1) ≤ r ^ (e n - 1) :=
        pow_le_pow_left₀ (norm_nonneg y) hy.le _
      have hstep : r ^ (e n) = r ^ (e n - 1) * r := by
        rw [← pow_succ]; congr 1; omega
      rw [hstep]
      calc (e n : ℝ) * ‖y‖ ^ (e n - 1)
          ≤ (e n : ℝ) * r ^ (e n - 1) := by gcongr
        _ = (1 / r) * ((e n : ℝ) * (r ^ (e n - 1) * r)) := by field_simp
  have hg0 : Summable (fun n : ℕ => c n * (0 : ℂ) ^ (e n)) := by
    apply summable_of_ne_finset_zero (s := {0})
    intro n hn
    simp only [Finset.mem_singleton] at hn
    rw [zero_pow (he_pos n hn), mul_zero]
  have hy0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) r := by simp [Metric.mem_ball, hr0]
  have hyz : z ∈ Metric.ball (0 : ℂ) r := by simp [Metric.mem_ball, dist_zero_right, hzr]
  exact hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
    (convex_ball 0 r).isPreconnected hg hg' hy0 hg0 hyz

private theorem summable_signedPolySeries (c : ℕ → ℂ) (hc : ∀ n, ‖c n‖ ≤ 1)
    (e : ℕ → ℕ) (he_ge : ∀ n, n ≤ e n) (he_le : ∀ n, (e n : ℝ) ≤ 12 * ((n:ℝ)+1)^2)
    (he_pos : ∀ n, n ≠ 0 → e n ≠ 0)
    (z : ℂ) (hz : ‖z‖ < 1) :
    Summable (fun n : ℕ => c n * z ^ (e n)) := by
  set r : ℝ := (‖z‖ + 1) / 2 with hr_def
  have hzr : ‖z‖ < r := by rw [hr_def]; linarith
  have hr1 : r < 1 := by rw [hr_def]; linarith [hz]
  have hr0 : 0 < r := by rw [hr_def]; linarith [norm_nonneg z]
  have hu := summable_poly_deriv_majorant r hr0 hr1 e he_ge he_le
  have hg : ∀ n (y : ℂ), y ∈ Metric.ball (0 : ℂ) r →
      HasDerivAt (fun q : ℂ => c n * q ^ (e n))
        (c n * (e n : ℂ) * y ^ (e n - 1)) y := by
    intro n y _hy
    have := (hasDerivAt_pow (e n) y).const_mul (c n)
    simpa [mul_assoc] using this
  have hg' : ∀ n (y : ℂ), y ∈ Metric.ball (0 : ℂ) r →
      ‖c n * (e n : ℂ) * y ^ (e n - 1)‖ ≤
        (1 / r) * ((e n : ℝ) * r ^ (e n)) := by
    intro n y hy
    rw [Metric.mem_ball, dist_zero_right] at hy
    have hcn : ‖c n * (e n : ℂ) * y ^ (e n - 1)‖ ≤
          ‖(e n : ℂ) * y ^ (e n - 1)‖ := by
      simp only [norm_mul]
      calc ‖c n‖ * ‖(e n : ℂ)‖ * ‖y ^ (e n - 1)‖
          ≤ 1 * ‖(e n : ℂ)‖ * ‖y ^ (e n - 1)‖ := by
            gcongr
            exact hc n
        _ = ‖(e n : ℂ)‖ * ‖y ^ (e n - 1)‖ := by ring
    refine hcn.trans ?_
    simp only [norm_mul, norm_pow, Complex.norm_natCast]
    rcases Nat.eq_zero_or_pos (e n) with htz | htpos
    · simp [htz]
    · have hpow_le : ‖y‖ ^ (e n - 1) ≤ r ^ (e n - 1) :=
        pow_le_pow_left₀ (norm_nonneg y) hy.le _
      have hstep : r ^ (e n) = r ^ (e n - 1) * r := by
        rw [← pow_succ]; congr 1; omega
      rw [hstep]
      calc (e n : ℝ) * ‖y‖ ^ (e n - 1)
          ≤ (e n : ℝ) * r ^ (e n - 1) := by gcongr
        _ = (1 / r) * ((e n : ℝ) * (r ^ (e n - 1) * r)) := by field_simp
  have hg0 : Summable (fun n : ℕ => c n * (0 : ℂ) ^ (e n)) := by
    apply summable_of_ne_finset_zero (s := {0})
    intro n hn
    simp only [Finset.mem_singleton] at hn
    rw [zero_pow (he_pos n hn), mul_zero]
  have hy0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) r := by simp [Metric.mem_ball, hr0]
  have hyz : z ∈ Metric.ball (0 : ℂ) r := by simp [Metric.mem_ball, dist_zero_right, hzr]
  exact summable_of_summable_hasDerivAt_of_isPreconnected hu Metric.isOpen_ball
    (convex_ball 0 r).isPreconnected hg hg' hy0 hg0 hyz

private theorem e1_ge (n : ℕ) : n ≤ 12*n^2+8*n := by nlinarith
private theorem e1_le (n : ℕ) : ((12*n^2+8*n : ℕ):ℝ) ≤ 12*((n:ℝ)+1)^2 := by
  push_cast; nlinarith [sq_nonneg (n:ℝ)]
private theorem e1_pos (n : ℕ) (hn : n ≠ 0) : 12*n^2+8*n ≠ 0 := by positivity
private theorem e2_ge (n : ℕ) : n ≤ 12*n^2+16*n+4 := by nlinarith
private theorem e2_le (n : ℕ) : ((12*n^2+16*n+4 : ℕ):ℝ) ≤ 12*((n:ℝ)+1)^2 := by
  push_cast; nlinarith [sq_nonneg (n:ℝ)]
private theorem e2_pos (n : ℕ) (_hn : n ≠ 0) : 12*n^2+16*n+4 ≠ 0 := by positivity

theorem hasDerivAt_correctionSeries (z : ℂ) (hz : ‖z‖ < 1) :
    HasDerivAt correctionSeries
      (∑' n : ℕ, (-1:ℂ)^n * ((12*n^2+8*n : ℕ):ℂ) * z^(12*n^2+8*n-1) +
        ∑' n : ℕ, (-1:ℂ)^n * ((12*n^2+16*n+4 : ℕ):ℂ) * z^(12*n^2+16*n+4-1)) z := by
  have h1 := hasDerivAt_signedPolySeries (fun n => (-1:ℂ)^n) (fun n => by simp)
    (fun n => 12*n^2+8*n) e1_ge e1_le e1_pos z hz
  have h2 := hasDerivAt_signedPolySeries (fun n => (-1:ℂ)^n) (fun n => by simp)
    (fun n => 12*n^2+16*n+4) e2_ge e2_le e2_pos z hz
  have hcombine := h1.add h2
  have hs1 : Summable (fun n : ℕ => (-1:ℂ)^n * z^(12*n^2+8*n)) :=
    summable_signedPolySeries (fun n => (-1:ℂ)^n) (fun n => by simp)
      (fun n => 12*n^2+8*n) e1_ge e1_le e1_pos z hz
  have hs2 : Summable (fun n : ℕ => (-1:ℂ)^n * z^(12*n^2+16*n+4)) :=
    summable_signedPolySeries (fun n => (-1:ℂ)^n) (fun n => by simp)
      (fun n => 12*n^2+16*n+4) e2_ge e2_le e2_pos z hz
  have hval : correctionSeries z =
      (∑' n : ℕ, (-1:ℂ)^n * z^(12*n^2+8*n)) +
        (∑' n : ℕ, (-1:ℂ)^n * z^(12*n^2+16*n+4)) := by
    unfold correctionSeries correctionTerm
    rw [← hs1.tsum_add hs2]
    apply tsum_congr
    intro n
    have hexp : 12*n^2+16*n+4 = (12*n^2+8*n) + (8*n+4) := by ring
    rw [hexp, pow_add]
    ring
  have hcongr : correctionSeries =ᶠ[nhds z] (fun q : ℂ =>
      (∑' n : ℕ, (-1:ℂ)^n * q^(12*n^2+8*n)) +
        (∑' n : ℕ, (-1:ℂ)^n * q^(12*n^2+16*n+4))) := by
    filter_upwards [Metric.ball_mem_nhds z (by linarith [hz] : (0:ℝ) < 1 - ‖z‖)] with q hq
    have hqz : ‖q‖ < 1 := by
      have := Metric.mem_ball.mp hq
      rw [dist_eq_norm] at this
      calc ‖q‖ = ‖z + (q - z)‖ := by ring_nf
        _ ≤ ‖z‖ + ‖q - z‖ := norm_add_le _ _
        _ < ‖z‖ + (1 - ‖z‖) := by linarith
        _ = 1 := by ring
    have hs1' : Summable (fun n : ℕ => (-1:ℂ)^n * q^(12*n^2+8*n)) :=
      summable_signedPolySeries (fun n => (-1:ℂ)^n) (fun n => by simp)
        (fun n => 12*n^2+8*n) e1_ge e1_le e1_pos q hqz
    have hs2' : Summable (fun n : ℕ => (-1:ℂ)^n * q^(12*n^2+16*n+4)) :=
      summable_signedPolySeries (fun n => (-1:ℂ)^n) (fun n => by simp)
        (fun n => 12*n^2+16*n+4) e2_ge e2_le e2_pos q hqz
    unfold correctionSeries correctionTerm
    rw [← hs1'.tsum_add hs2']
    apply tsum_congr
    intro n
    have hexp : 12*n^2+16*n+4 = (12*n^2+8*n) + (8*n+4) := by ring
    rw [hexp, pow_add]
    ring
  exact hcombine.congr_of_eventuallyEq hcongr

/-! ## Toward `leftSeries` differentiability

`leftSeries` differs from the other three series: `q` appears inside the
*base* of both finite q-Pochhammer factors (`finiteQPoch (-q) (q^2) n` and
`finiteQPoch (-q^4) (q^4) n`), not just as a monomial exponent or an
auxiliary linear parameter.  No existing lemma in this repo differentiates
`finiteQPoch` in its own base.

The lemma below supplies the exact closed form via the standard
log-derivative telescoping identity: writing `P n q := finiteQPoch (-q)
(q^2) n`, the recursion `P (n+1) q = P n q * (1 + q^(2n+1))` gives
`d/dq log (P n q) = sum_{k<n} (2k+1) q^(2k) / (1+q^(2k+1))`, hence
`(P n)' = P n * (that sum)`.  This is a complete building block, but it is
not yet the differentiability of `leftSeries` itself: that still needs (a)
the analogous identity for the denominator `finiteQPoch (-q^4) (q^4) n`,
(b) a bound on both factors and the log-derivative sum that is uniform
across a whole sub-disk (not just at one point), and (c) the quotient rule
combining numerator, `q^(2n)`, and the denominator's reciprocal, before the
`hasDerivAt_tsum_of_isPreconnected` summability machinery used above can be
applied to `leftSeries` as a whole. -/

/-- The `n`-th partial log-derivative sum for `finiteQPoch (-q) (q^2) ·`. -/
private noncomputable def leftNumeratorLogDeriv (n : ℕ) (z : ℂ) : ℂ :=
  ∑ k ∈ Finset.range n, ((2 * k + 1 : ℕ) : ℂ) * z ^ (2 * k) / (1 + z ^ (2 * k + 1))

/-- Closed-form derivative of the length-`n` numerator prefix
`finiteQPoch (-q) (q^2) n`, via the telescoping log-derivative identity. -/
private theorem hasDerivAt_leftNumerator (n : ℕ) (z : ℂ) (hz : ‖z‖ < 1) :
    HasDerivAt (fun q : ℂ => Upstream.finiteQPoch (-q) (q ^ 2) n)
      (Upstream.finiteQPoch (-z) (z ^ 2) n * leftNumeratorLogDeriv n z) z := by
  induction n with
  | zero =>
    simp only [leftNumeratorLogDeriv, Finset.range_zero, Finset.sum_empty, mul_zero]
    simpa [Upstream.finiteQPoch_zero] using hasDerivAt_const z (1 : ℂ)
  | succ n ih =>
    have heq : (fun q : ℂ => Upstream.finiteQPoch (-q) (q ^ 2) (n + 1)) =
        (fun q : ℂ => Upstream.finiteQPoch (-q) (q ^ 2) n * (1 + q ^ (2 * n + 1))) := by
      funext q
      rw [Upstream.finiteQPoch_succ]
      rw [show (-q) * (q ^ 2) ^ n = -q ^ (2 * n + 1) by rw [← pow_mul]; ring]
      ring
    rw [heq]
    have hfactor : HasDerivAt (fun q : ℂ => (1 : ℂ) + q ^ (2 * n + 1))
        ((2 * n + 1 : ℕ) * z ^ (2 * n)) z := by
      simpa using (hasDerivAt_pow (2 * n + 1) z).const_add (1 : ℂ)
    have hprod := ih.mul hfactor
    have hdenom : (1 : ℂ) + z ^ (2 * n + 1) ≠ 0 := by
      intro hc
      have hz1 : z ^ (2 * n + 1) = -1 := by linear_combination hc
      have h1 : ‖z ^ (2 * n + 1)‖ < 1 := by
        rw [norm_pow]
        exact pow_lt_one₀ (norm_nonneg z) hz (by omega)
      rw [hz1] at h1
      simp at h1
    have hval : Upstream.finiteQPoch (-z) (z ^ 2) n * leftNumeratorLogDeriv n z *
          (1 + z ^ (2 * n + 1)) +
        Upstream.finiteQPoch (-z) (z ^ 2) n * ((2 * n + 1 : ℕ) * z ^ (2 * n)) =
        Upstream.finiteQPoch (-z) (z ^ 2) (n + 1) * leftNumeratorLogDeriv (n + 1) z := by
      have hstep : Upstream.finiteQPoch (-z) (z ^ 2) (n + 1) =
          Upstream.finiteQPoch (-z) (z ^ 2) n * (1 + z ^ (2 * n + 1)) := by
        rw [Upstream.finiteQPoch_succ]
        rw [show (-z) * (z ^ 2) ^ n = -z ^ (2 * n + 1) by rw [← pow_mul]; ring]
        ring
      rw [hstep]
      simp only [leftNumeratorLogDeriv, Finset.sum_range_succ]
      rw [mul_add]
      field_simp
    rw [← hval]
    exact hprod

/-- Termwise majorant: substituting the real bound `r ≥ ‖z‖` for both
q-Pochhammer slots only increases every factor's norm. -/
private theorem norm_leftNumerator_le (r : ℝ) (hr0 : 0 ≤ r) (z : ℂ) (hz : ‖z‖ ≤ r) (n : ℕ) :
    ‖Upstream.finiteQPoch (-z) (z ^ 2) n‖ ≤
      ‖Upstream.finiteQPoch (-(r : ℂ)) ((r : ℂ) ^ 2) n‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Upstream.finiteQPoch_succ, Upstream.finiteQPoch_succ, norm_mul, norm_mul]
    have hz2 : ‖z ^ 2‖ ≤ r ^ 2 := by
      rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg z) hz 2
    have hfactor : ‖(1 : ℂ) - (-z) * (z ^ 2) ^ n‖ ≤
        ‖(1 : ℂ) - (-(r : ℂ)) * ((r : ℂ) ^ 2) ^ n‖ := by
      have heval : ‖(1 : ℂ) - (-(r : ℂ)) * ((r : ℂ) ^ 2) ^ n‖ = 1 + r * r ^ (2 * n) := by
        rw [show (1 : ℂ) - (-(r : ℂ)) * ((r : ℂ) ^ 2) ^ n =
            (((1 + r * r ^ (2 * n) : ℝ)) : ℂ) by push_cast; ring]
        rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      rw [heval, show (1 : ℂ) - (-z) * (z ^ 2) ^ n = 1 + z * (z ^ 2) ^ n by ring]
      calc ‖(1 : ℂ) + z * (z ^ 2) ^ n‖ ≤ ‖(1 : ℂ)‖ + ‖z * (z ^ 2) ^ n‖ := norm_add_le _ _
        _ = 1 + ‖z‖ * ‖z ^ 2‖ ^ n := by rw [norm_one, norm_mul, norm_pow]
        _ ≤ 1 + r * (r ^ 2) ^ n := by gcongr
        _ = 1 + r * r ^ (2 * n) := by rw [← pow_mul]
    calc ‖Upstream.finiteQPoch (-z) (z ^ 2) n‖ * ‖(1 : ℂ) - (-z) * (z ^ 2) ^ n‖
        ≤ ‖Upstream.finiteQPoch (-(r : ℂ)) ((r : ℂ) ^ 2) n‖ *
            ‖(1 : ℂ) - (-z) * (z ^ 2) ^ n‖ := by gcongr
      _ ≤ ‖Upstream.finiteQPoch (-(r : ℂ)) ((r : ℂ) ^ 2) n‖ *
            ‖(1 : ℂ) - (-(r : ℂ)) * ((r : ℂ) ^ 2) ^ n‖ := by gcongr

/-- `leftNumerator` stays uniformly bounded across a closed sub-disk and
all prefix lengths `n`, by comparing against the (increasing, convergent)
real-substituted majorant. -/
private theorem exists_uniform_leftNumerator_bound (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∃ C : ℝ, ∀ (z : ℂ), ‖z‖ ≤ r → ∀ n : ℕ,
      ‖Upstream.finiteQPoch (-z) (z ^ 2) n‖ ≤ C := by
  have hr2 : ‖(r : ℂ) ^ 2‖ < 1 := by
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0]
    exact pow_lt_one₀ hr0 hr1 (by norm_num)
  obtain ⟨C, hC⟩ := PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_norm_bound
    (-(r : ℂ)) ((r : ℂ) ^ 2) hr2
  exact ⟨C, fun z hz n => (norm_leftNumerator_le r hr0 z hz n).trans (hC n)⟩

/-- The log-derivative sum is also uniformly bounded across a closed
sub-disk and all prefix lengths, since its terms decay like a
polynomial-times-geometric series (comparing the denominator away from
zero via the reverse triangle inequality). -/
private theorem exists_uniform_logDeriv_bound (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∃ M : ℝ, ∀ (z : ℂ), ‖z‖ ≤ r → ∀ n : ℕ, ‖leftNumeratorLogDeriv n z‖ ≤ M := by
  have hr2 : ‖r^2‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact pow_lt_one₀ hr0 hr1 (by norm_num)
  have hsum : Summable (fun k : ℕ => (2*(k:ℝ)+1) * r^(2*k)) := by
    have h1 : Summable (fun k : ℕ => (k:ℝ)^1 * (r^2)^k) :=
      summable_pow_mul_geometric_of_norm_lt_one 1 hr2
    have h2 : Summable (fun k : ℕ => (r^2)^k) :=
      summable_geometric_of_norm_lt_one hr2
    have := (h1.mul_left 2).add h2
    apply this.congr
    intro k
    rw [← pow_mul]
    ring
  set M : ℝ := (1/(1-r)) * ∑' k : ℕ, (2*(k:ℝ)+1) * r^(2*k) with hM_def
  refine ⟨M, fun z hz n => ?_⟩
  have hbound : ∀ k, ‖((2*k+1:ℕ):ℂ) * z^(2*k) / (1+z^(2*k+1))‖ ≤
      (1/(1-r)) * ((2*(k:ℝ)+1) * r^(2*k)) := by
    intro k
    have hzk : ‖z^(2*k+1)‖ ≤ r := by
      calc ‖z^(2*k+1)‖ = ‖z‖^(2*k+1) := norm_pow z (2*k+1)
        _ ≤ r^(2*k+1) := pow_le_pow_left₀ (norm_nonneg z) hz _
        _ ≤ r^1 := pow_le_pow_of_le_one hr0 hr1.le (by omega)
        _ = r := pow_one r
    have hdenom_lb : (1:ℝ) - r ≤ ‖(1:ℂ)+z^(2*k+1)‖ := by
      have htri := norm_add_le (1 + z^(2*k+1)) (-(z^(2*k+1)))
      simp only [add_neg_cancel_right, norm_neg] at htri
      have h1 : ‖(1:ℂ)‖ = 1 := norm_one
      linarith [htri, hzk]
    have hdenom_pos : (0:ℝ) < ‖(1:ℂ)+z^(2*k+1)‖ := by linarith
    rw [norm_div, norm_mul, Complex.norm_natCast, norm_pow]
    rw [div_le_iff₀ hdenom_pos]
    have h1 : ((2*k+1:ℕ):ℝ) * ‖z‖^(2*k) ≤ (2*(k:ℝ)+1) * r^(2*k) := by
      push_cast
      gcongr
    have hr_ne : (1:ℝ) - r ≠ 0 := by linarith
    have hinv_nonneg : (0:ℝ) ≤ 1/(1-r) := by
      apply div_nonneg (by norm_num); linarith
    have hcoef_nonneg : (0:ℝ) ≤ (1/(1-r)) * ((2*(k:ℝ)+1)*r^(2*k)) := by
      apply mul_nonneg hinv_nonneg
      positivity
    calc ((2*k+1:ℕ):ℝ) * ‖z‖^(2*k) ≤ (2*(k:ℝ)+1) * r^(2*k) := h1
      _ = (1/(1-r)) * ((2*(k:ℝ)+1)*r^(2*k)) * (1-r) := by field_simp
      _ ≤ (1/(1-r)) * ((2*(k:ℝ)+1)*r^(2*k)) * ‖(1:ℂ)+z^(2*k+1)‖ :=
          mul_le_mul_of_nonneg_left hdenom_lb hcoef_nonneg
  calc ‖leftNumeratorLogDeriv n z‖ ≤ ∑ k ∈ Finset.range n,
        ‖((2*k+1:ℕ):ℂ) * z^(2*k) / (1+z^(2*k+1))‖ :=
      norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.range n, (1/(1-r)) * ((2*(k:ℝ)+1) * r^(2*k)) :=
      Finset.sum_le_sum (fun k _ => hbound k)
    _ ≤ M := by
        rw [hM_def, ← Finset.mul_sum]
        have hinv_nonneg' : (0:ℝ) ≤ 1/(1-r) := by
          apply div_nonneg (by norm_num); linarith
        apply mul_le_mul_of_nonneg_left _ hinv_nonneg'
        exact hsum.sum_le_tsum (Finset.range n) (fun k _ => by positivity)

/-- Mirror of `leftNumeratorLogDeriv`'s telescoping technique for the
denominator `finiteQPoch (-q^4) (q^4) n`: the shift and ratio coincide
(`-q^4`, `q^4`), giving factors `1+q^(4k+4)` instead of `1+q^(2k+1)`. -/
private noncomputable def rightDenominatorLogDeriv (n : ℕ) (z : ℂ) : ℂ :=
  ∑ k ∈ Finset.range n, ((4 * k + 4 : ℕ) : ℂ) * z ^ (4 * k + 3) / (1 + z ^ (4 * k + 4))

private theorem hasDerivAt_rightDenominator (n : ℕ) (z : ℂ) (hz : ‖z‖ < 1) :
    HasDerivAt (fun q : ℂ => Upstream.finiteQPoch (-(q ^ 4)) (q ^ 4) n)
      (Upstream.finiteQPoch (-(z ^ 4)) (z ^ 4) n * rightDenominatorLogDeriv n z) z := by
  induction n with
  | zero =>
    simp only [rightDenominatorLogDeriv, Finset.range_zero, Finset.sum_empty, mul_zero]
    simpa [Upstream.finiteQPoch_zero] using hasDerivAt_const z (1 : ℂ)
  | succ n ih =>
    have heq : (fun q : ℂ => Upstream.finiteQPoch (-(q ^ 4)) (q ^ 4) (n + 1)) =
        (fun q : ℂ => Upstream.finiteQPoch (-(q ^ 4)) (q ^ 4) n * (1 + q ^ (4 * n + 4))) := by
      funext q
      rw [Upstream.finiteQPoch_succ]
      rw [show (-(q^4)) * (q ^ 4) ^ n = -q ^ (4 * n + 4) by rw [← pow_mul]; ring]
      ring
    rw [heq]
    have hfactor : HasDerivAt (fun q : ℂ => (1 : ℂ) + q ^ (4 * n + 4))
        ((4 * n + 4 : ℕ) * z ^ (4 * n + 3)) z := by
      simpa using (hasDerivAt_pow (4 * n + 4) z).const_add (1 : ℂ)
    have hprod := ih.mul hfactor
    have hdenom : (1 : ℂ) + z ^ (4 * n + 4) ≠ 0 := by
      intro hc
      have hz1 : z ^ (4 * n + 4) = -1 := by linear_combination hc
      have h1 : ‖z ^ (4 * n + 4)‖ < 1 := by
        rw [norm_pow]
        exact pow_lt_one₀ (norm_nonneg z) hz (by omega)
      rw [hz1] at h1
      simp at h1
    have hval : Upstream.finiteQPoch (-(z ^ 4)) (z ^ 4) n * rightDenominatorLogDeriv n z *
          (1 + z ^ (4 * n + 4)) +
        Upstream.finiteQPoch (-(z ^ 4)) (z ^ 4) n * ((4 * n + 4 : ℕ) * z ^ (4 * n + 3)) =
        Upstream.finiteQPoch (-(z ^ 4)) (z ^ 4) (n + 1) * rightDenominatorLogDeriv (n + 1) z := by
      have hstep : Upstream.finiteQPoch (-(z ^ 4)) (z ^ 4) (n + 1) =
          Upstream.finiteQPoch (-(z ^ 4)) (z ^ 4) n * (1 + z ^ (4 * n + 4)) := by
        rw [Upstream.finiteQPoch_succ]
        rw [show (-(z^4)) * (z ^ 4) ^ n = -z ^ (4 * n + 4) by rw [← pow_mul]; ring]
        ring
      rw [hstep]
      simp only [rightDenominatorLogDeriv, Finset.sum_range_succ]
      rw [mul_add]
      field_simp
    rw [← hval]
    exact hprod

private theorem norm_rightDenominator_le (r : ℝ) (_hr0 : 0 ≤ r) (z : ℂ) (hz : ‖z‖ ≤ r) (n : ℕ) :
    ‖Upstream.finiteQPoch (-(z ^ 4)) (z ^ 4) n‖ ≤
      ‖Upstream.finiteQPoch (-((r:ℂ) ^ 4)) ((r:ℂ) ^ 4) n‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Upstream.finiteQPoch_succ, Upstream.finiteQPoch_succ, norm_mul, norm_mul]
    have hz4 : ‖z ^ 4‖ ≤ r ^ 4 := by
      rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg z) hz 4
    have hfactor : ‖(1 : ℂ) - (-(z^4)) * (z ^ 4) ^ n‖ ≤
        ‖(1 : ℂ) - (-((r:ℂ)^4)) * ((r:ℂ) ^ 4) ^ n‖ := by
      have heval : ‖(1 : ℂ) - (-((r:ℂ)^4)) * ((r:ℂ) ^ 4) ^ n‖ = 1 + r^4 * (r^4) ^ n := by
        rw [show (1 : ℂ) - (-((r:ℂ)^4)) * ((r:ℂ) ^ 4) ^ n =
            (((1 + r^4 * (r^4)^n : ℝ)) : ℂ) by push_cast; ring]
        rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      rw [heval, show (1 : ℂ) - (-(z^4)) * (z ^ 4) ^ n = 1 + z^4 * (z ^ 4) ^ n by ring]
      calc ‖(1 : ℂ) + z^4 * (z ^ 4) ^ n‖ ≤ ‖(1 : ℂ)‖ + ‖z^4 * (z ^ 4) ^ n‖ := norm_add_le _ _
        _ = 1 + ‖z‖^4 * (‖z‖^4) ^ n := by
            simp only [norm_one, norm_mul, norm_pow]
        _ ≤ 1 + r^4 * (r ^ 4) ^ n := by gcongr
    calc ‖Upstream.finiteQPoch (-(z^4)) (z ^ 4) n‖ * ‖(1 : ℂ) - (-(z^4)) * (z ^ 4) ^ n‖
        ≤ ‖Upstream.finiteQPoch (-((r:ℂ)^4)) ((r:ℂ) ^ 4) n‖ *
            ‖(1 : ℂ) - (-(z^4)) * (z ^ 4) ^ n‖ := by gcongr
      _ ≤ ‖Upstream.finiteQPoch (-((r:ℂ)^4)) ((r:ℂ) ^ 4) n‖ *
            ‖(1 : ℂ) - (-((r:ℂ)^4)) * ((r:ℂ) ^ 4) ^ n‖ := by gcongr

private theorem exists_uniform_rightDenominator_bound (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∃ C : ℝ, ∀ (z : ℂ), ‖z‖ ≤ r → ∀ n : ℕ,
      ‖Upstream.finiteQPoch (-(z ^ 4)) (z ^ 4) n‖ ≤ C := by
  have hr4 : ‖(r : ℂ) ^ 4‖ < 1 := by
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0]
    exact pow_lt_one₀ hr0 hr1 (by norm_num)
  obtain ⟨C, hC⟩ := PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_norm_bound
    (-((r : ℂ) ^ 4)) ((r : ℂ) ^ 4) hr4
  exact ⟨C, fun z hz n => (norm_rightDenominator_le r hr0 z hz n).trans (hC n)⟩

private theorem exists_uniform_rightDenominatorLogDeriv_bound
    (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∃ M : ℝ, ∀ (z : ℂ), ‖z‖ ≤ r → ∀ n : ℕ, ‖rightDenominatorLogDeriv n z‖ ≤ M := by
  have hr4 : ‖r^4‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact pow_lt_one₀ hr0 hr1 (by norm_num)
  have hsum : Summable (fun k : ℕ => (4*(k:ℝ)+4) * r^(4*k)) := by
    have h1 : Summable (fun k : ℕ => (k:ℝ)^1 * (r^4)^k) :=
      summable_pow_mul_geometric_of_norm_lt_one 1 hr4
    have h2 : Summable (fun k : ℕ => (r^4)^k) :=
      summable_geometric_of_norm_lt_one hr4
    have := (h1.mul_left 4).add (h2.mul_left 4)
    apply this.congr
    intro k
    rw [← pow_mul]
    ring
  set M : ℝ := (1/(1-r)) * ∑' k : ℕ, (4*(k:ℝ)+4) * r^(4*k) with hM_def
  refine ⟨M, fun z hz n => ?_⟩
  have hbound : ∀ k, ‖((4*k+4:ℕ):ℂ) * z^(4*k+3) / (1+z^(4*k+4))‖ ≤
      (1/(1-r)) * ((4*(k:ℝ)+4) * r^(4*k)) := by
    intro k
    have hzk : ‖z^(4*k+4)‖ ≤ r := by
      calc ‖z^(4*k+4)‖ = ‖z‖^(4*k+4) := norm_pow z (4*k+4)
        _ ≤ r^(4*k+4) := pow_le_pow_left₀ (norm_nonneg z) hz _
        _ ≤ r^1 := pow_le_pow_of_le_one hr0 hr1.le (by omega)
        _ = r := pow_one r
    have hdenom_lb : (1:ℝ) - r ≤ ‖(1:ℂ)+z^(4*k+4)‖ := by
      have htri := norm_add_le (1 + z^(4*k+4)) (-(z^(4*k+4)))
      simp only [add_neg_cancel_right, norm_neg] at htri
      have h1 : ‖(1:ℂ)‖ = 1 := norm_one
      linarith [htri, hzk]
    have hdenom_pos : (0:ℝ) < ‖(1:ℂ)+z^(4*k+4)‖ := by linarith
    rw [norm_div, norm_mul, Complex.norm_natCast, norm_pow]
    rw [div_le_iff₀ hdenom_pos]
    have h1 : ((4*k+4:ℕ):ℝ) * ‖z‖^(4*k+3) ≤ (4*(k:ℝ)+4) * r^(4*k) := by
      have hz43 : ‖z‖^(4*k+3) ≤ r^(4*k) := by
        calc ‖z‖^(4*k+3) ≤ r^(4*k+3) := pow_le_pow_left₀ (norm_nonneg z) hz _
          _ ≤ r^(4*k) := pow_le_pow_of_le_one hr0 hr1.le (by omega)
      push_cast
      gcongr
    have hr_ne : (1:ℝ) - r ≠ 0 := by linarith
    have hinv_nonneg : (0:ℝ) ≤ 1/(1-r) := by
      apply div_nonneg (by norm_num); linarith
    have hcoef_nonneg : (0:ℝ) ≤ (1/(1-r)) * ((4*(k:ℝ)+4)*r^(4*k)) := by
      apply mul_nonneg hinv_nonneg
      positivity
    calc ((4*k+4:ℕ):ℝ) * ‖z‖^(4*k+3) ≤ (4*(k:ℝ)+4) * r^(4*k) := h1
      _ = (1/(1-r)) * ((4*(k:ℝ)+4)*r^(4*k)) * (1-r) := by field_simp
      _ ≤ (1/(1-r)) * ((4*(k:ℝ)+4)*r^(4*k)) * ‖(1:ℂ)+z^(4*k+4)‖ :=
          mul_le_mul_of_nonneg_left hdenom_lb hcoef_nonneg
  calc ‖rightDenominatorLogDeriv n z‖ ≤ ∑ k ∈ Finset.range n,
        ‖((4*k+4:ℕ):ℂ) * z^(4*k+3) / (1+z^(4*k+4))‖ :=
      norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.range n, (1/(1-r)) * ((4*(k:ℝ)+4) * r^(4*k)) :=
      Finset.sum_le_sum (fun k _ => hbound k)
    _ ≤ M := by
        rw [hM_def, ← Finset.mul_sum]
        have hinv_nonneg' : (0:ℝ) ≤ 1/(1-r) := by
          apply div_nonneg (by norm_num); linarith
        apply mul_le_mul_of_nonneg_left _ hinv_nonneg'
        exact hsum.sum_le_tsum (Finset.range n) (fun k _ => by positivity)

/-- Real-positive-shift minorant: substituting `r^4` (with the shift now
POSITIVE, unlike the majorant) into both slots gives a factorwise lower
bound, mirroring `norm_rightDenominator_le`. -/
private theorem norm_rightDenominator_ge (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (z : ℂ) (hz : ‖z‖ ≤ r) (n : ℕ) :
    ‖Upstream.finiteQPoch ((r:ℂ)^4) ((r:ℂ)^4) n‖ ≤
      ‖Upstream.finiteQPoch (-(z ^ 4)) (z ^ 4) n‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Upstream.finiteQPoch_succ, Upstream.finiteQPoch_succ, norm_mul, norm_mul]
    have hz4 : ‖z^4‖ ≤ r^4 := by
      rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg z) hz 4
    have hr4 : r^4 < 1 := pow_lt_one₀ hr0 hr1 (by norm_num)
    have hr4n : r^4 * (r^4)^n ≤ 1 := by
      have : (r^4)^n ≤ 1 := pow_le_one₀ (by positivity) hr4.le
      nlinarith [pow_nonneg (show (0:ℝ) ≤ r^4 by positivity) n]
    have hfactor : ‖(1:ℂ) - ((r:ℂ)^4) * ((r:ℂ)^4)^n‖ ≤ ‖(1:ℂ) - (-(z^4))*(z^4)^n‖ := by
      have heval : ‖(1:ℂ) - ((r:ℂ)^4) * ((r:ℂ)^4)^n‖ = 1 - r^4*(r^4)^n := by
        rw [show (1:ℂ) - ((r:ℂ)^4) * ((r:ℂ)^4)^n =
            (((1 - r^4*(r^4)^n : ℝ)):ℂ) by push_cast; ring]
        rw [Complex.norm_real, Real.norm_of_nonneg (by nlinarith)]
      rw [heval, show (1:ℂ) - (-(z^4))*(z^4)^n = 1 + z^4*(z^4)^n by ring]
      have hznorm : ‖z^4*(z^4)^n‖ = ‖z^4‖*‖z^4‖^n := by
        simp only [norm_mul, norm_pow]
      have h2 : ‖z^4‖*‖z^4‖^n ≤ r^4*(r^4)^n := by gcongr
      have htri := norm_add_le (1 + z^4*(z^4)^n) (-(z^4*(z^4)^n))
      simp only [add_neg_cancel_right, norm_neg] at htri
      have h1 : ‖(1:ℂ)‖ = 1 := norm_one
      linarith [htri]
    calc ‖Upstream.finiteQPoch ((r:ℂ)^4) ((r:ℂ)^4) n‖ *
        ‖(1:ℂ) - ((r:ℂ)^4) * ((r:ℂ)^4)^n‖
        ≤ ‖Upstream.finiteQPoch (-(z^4)) (z^4) n‖ *
            ‖(1:ℂ) - ((r:ℂ)^4) * ((r:ℂ)^4)^n‖ := by gcongr
      _ ≤ ‖Upstream.finiteQPoch (-(z^4)) (z^4) n‖ *
            ‖(1:ℂ) - (-(z^4))*(z^4)^n‖ := by gcongr

private theorem exists_uniform_rightDenominator_lower_bound (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (z : ℂ), ‖z‖ ≤ r → ∀ n : ℕ,
      ε ≤ ‖Upstream.finiteQPoch (-(z ^ 4)) (z ^ 4) n‖ := by
  have hr4 : ‖(r:ℂ)^4‖ < 1 := by
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0]
    exact pow_lt_one₀ hr0 hr1 (by norm_num)
  have hne : qPochhammerInfinity ((r:ℂ)^4) ((r:ℂ)^4) ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one _ _ hr4 hr4
  obtain ⟨C, hC⟩ := PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
    ((r:ℂ)^4) ((r:ℂ)^4) hr4 hne
  have hCpos : 0 < C := by
    have h0 := hC 0
    rw [Upstream.finiteQPoch_zero, inv_one, norm_one] at h0
    linarith
  refine ⟨1/C, by positivity, fun z hz n => ?_⟩
  have hminorant := norm_rightDenominator_ge r hr0 hr1 z hz n
  have hden_ne : Upstream.finiteQPoch ((r:ℂ)^4) ((r:ℂ)^4) n ≠ 0 :=
    finiteQPoch_ne_zero_of_norm_lt_one _ _ hr4 hr4 n
  have hden_pos : (0:ℝ) < ‖Upstream.finiteQPoch ((r:ℂ)^4) ((r:ℂ)^4) n‖ :=
    norm_pos_iff.mpr hden_ne
  have hinv : ‖Upstream.finiteQPoch ((r:ℂ)^4) ((r:ℂ)^4) n‖⁻¹ ≤ C := by
    rw [← norm_inv]; exact hC n
  rw [inv_eq_one_div, div_le_iff₀ hden_pos] at hinv
  have hstep : (1:ℝ)/C ≤ ‖Upstream.finiteQPoch ((r:ℂ)^4) ((r:ℂ)^4) n‖ := by
    rw [div_le_iff₀ hCpos]
    linarith [hinv]
  exact hstep.trans hminorant

/-! ## leftSeries differentiability: final assembly

Combining the numerator and denominator derivative/bound infrastructure
above via the quotient rule closes the last piece needed for the
complex identity theorem. -/

noncomputable def leftTermDeriv (n : ℕ) (y : ℂ) : ℂ :=
  ((Upstream.finiteQPoch (-y) (y^2) n * leftNumeratorLogDeriv n y * y^(2*n) +
      Upstream.finiteQPoch (-y) (y^2) n * ((2*n:ℕ) * y^(2*n-1))) *
        Upstream.finiteQPoch (-(y^4)) (y^4) n -
      (Upstream.finiteQPoch (-y) (y^2) n * y^(2*n)) *
        (Upstream.finiteQPoch (-(y^4)) (y^4) n * rightDenominatorLogDeriv n y)) /
    (Upstream.finiteQPoch (-(y^4)) (y^4) n)^2

theorem hasDerivAt_leftTerm' (n : ℕ) (y : ℂ) (hy : ‖y‖ < 1) :
    HasDerivAt (fun q : ℂ => leftTerm q n) (leftTermDeriv n y) y := by
  have hden_ne : Upstream.finiteQPoch (-(y^4)) (y^4) n ≠ 0 := by
    apply finiteQPoch_ne_zero_of_norm_lt_one
    · rw [norm_neg, norm_pow]
      exact pow_lt_one₀ (norm_nonneg y) hy (by norm_num)
    · rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg y) hy (by norm_num)
  have hpow2n : HasDerivAt (fun q : ℂ => q^(2*n)) ((2*n:ℕ) * y^(2*n-1)) y :=
    hasDerivAt_pow (2*n) y
  have hnum : HasDerivAt (fun q : ℂ => Upstream.finiteQPoch (-q) (q^2) n * q^(2*n))
      (Upstream.finiteQPoch (-y) (y^2) n * leftNumeratorLogDeriv n y * y^(2*n) +
        Upstream.finiteQPoch (-y) (y^2) n * ((2*n:ℕ) * y^(2*n-1))) y :=
    (hasDerivAt_leftNumerator n y hy).mul hpow2n
  have hden : HasDerivAt (fun q : ℂ => Upstream.finiteQPoch (-(q^4)) (q^4) n)
      (Upstream.finiteQPoch (-(y^4)) (y^4) n * rightDenominatorLogDeriv n y) y :=
    hasDerivAt_rightDenominator n y hy
  exact hnum.div hden hden_ne

theorem norm_leftTermDeriv_le (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
    (CN MN CD MD ε : ℝ) (hCN0 : 0 ≤ CN) (hMN0 : 0 ≤ MN) (hCD0 : 0 ≤ CD)
    (hMD0 : 0 ≤ MD) (hε : 0 < ε)
    (y : ℂ) (hy : ‖y‖ ≤ r) (n : ℕ)
    (hNy : ‖Upstream.finiteQPoch (-y) (y^2) n‖ ≤ CN)
    (hLNy : ‖leftNumeratorLogDeriv n y‖ ≤ MN)
    (hDy : ‖Upstream.finiteQPoch (-(y^4)) (y^4) n‖ ≤ CD)
    (hLDy : ‖rightDenominatorLogDeriv n y‖ ≤ MD)
    (hDlow : ε ≤ ‖Upstream.finiteQPoch (-(y^4)) (y^4) n‖) :
    ‖leftTermDeriv n y‖ ≤
      ((CN*MN*r^(2*n) + CN*(2*(n:ℝ))*(r^(2*n)/r))*CD + CN*r^(2*n)*(CD*MD)) / ε^2 := by
  have hy2n : ‖y^(2*n)‖ ≤ r^(2*n) := by
    rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg y) hy _
  have hy2n1 : ‖y^(2*n-1)‖ ≤ r^(2*n)/r := by
    rw [norm_pow]
    rcases Nat.eq_zero_or_pos n with hn0 | hnpos
    · subst hn0
      simp only [Nat.mul_zero, Nat.zero_sub, pow_zero]
      rw [le_div_iff₀ hr0, one_mul]
      linarith
    · have hstep : ‖y‖^(2*n-1) ≤ r^(2*n-1) := pow_le_pow_left₀ (norm_nonneg y) hy _
      have heq : r^(2*n) = r^(2*n-1) * r := by
        conv_lhs => rw [show 2*n = (2*n-1)+1 from by omega]
        rw [pow_succ]
      rw [heq, le_div_iff₀ hr0]
      exact mul_le_mul_of_nonneg_right hstep hr0.le
  have hDsq_pos : (0:ℝ) < ‖Upstream.finiteQPoch (-(y^4)) (y^4) n‖^2 := by
    have : (0:ℝ) < ε^2 := by positivity
    linarith [pow_le_pow_left₀ hε.le hDlow 2]
  have h2n : (‖((2*n:ℕ):ℂ)‖:ℝ) = 2*(n:ℝ) := by
    rw [Complex.norm_natCast]; push_cast; ring
  unfold leftTermDeriv
  rw [norm_div, norm_pow, div_le_div_iff₀ hDsq_pos (by positivity)]
  have hnum_bound : ‖(Upstream.finiteQPoch (-y) (y^2) n * leftNumeratorLogDeriv n y * y^(2*n) +
        Upstream.finiteQPoch (-y) (y^2) n * ((2*n:ℕ) * y^(2*n-1))) *
          Upstream.finiteQPoch (-(y^4)) (y^4) n -
        (Upstream.finiteQPoch (-y) (y^2) n * y^(2*n)) *
          (Upstream.finiteQPoch (-(y^4)) (y^4) n * rightDenominatorLogDeriv n y)‖ ≤
      (CN*MN*r^(2*n) + CN*(2*(n:ℝ))*(r^(2*n)/r))*CD + CN*r^(2*n)*(CD*MD) := by
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul]
      refine mul_le_mul ?_ hDy (norm_nonneg _) (by positivity)
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul, norm_mul]
        exact mul_le_mul (mul_le_mul hNy hLNy (norm_nonneg _) hCN0) hy2n (norm_nonneg _)
          (by positivity)
      · rw [norm_mul, norm_mul, h2n, show CN*(2*(n:ℝ))*(r^(2*n)/r) = CN*(2*(n:ℝ)*(r^(2*n)/r)) by ring]
        exact mul_le_mul hNy (mul_le_mul_of_nonneg_left hy2n1 (by positivity))
          (by positivity) hCN0
    · rw [norm_mul, norm_mul, norm_mul]
      exact mul_le_mul (mul_le_mul hNy hy2n (norm_nonneg _) hCN0)
        (mul_le_mul hDy hLDy (norm_nonneg _) hCD0) (by positivity) (by positivity)
  calc ‖(Upstream.finiteQPoch (-y) (y^2) n * leftNumeratorLogDeriv n y * y^(2*n) +
        Upstream.finiteQPoch (-y) (y^2) n * ((2*n:ℕ) * y^(2*n-1))) *
          Upstream.finiteQPoch (-(y^4)) (y^4) n -
        (Upstream.finiteQPoch (-y) (y^2) n * y^(2*n)) *
          (Upstream.finiteQPoch (-(y^4)) (y^4) n * rightDenominatorLogDeriv n y)‖ * ε^2
      ≤ ((CN*MN*r^(2*n) + CN*(2*(n:ℝ))*(r^(2*n)/r))*CD + CN*r^(2*n)*(CD*MD)) * ε^2 := by
        apply mul_le_mul_of_nonneg_right hnum_bound (by positivity)
    _ ≤ ((CN*MN*r^(2*n) + CN*(2*(n:ℝ))*(r^(2*n)/r))*CD + CN*r^(2*n)*(CD*MD)) *
          ‖Upstream.finiteQPoch (-(y^4)) (y^4) n‖^2 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact pow_le_pow_left₀ hε.le hDlow 2

theorem summable_leftTermDeriv_bound (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
    (CN MN CD MD ε : ℝ) (_hε : 0 < ε) :
    Summable (fun n : ℕ =>
      ((CN*MN*r^(2*n) + CN*(2*(n:ℝ))*(r^(2*n)/r))*CD + CN*r^(2*n)*(CD*MD)) / ε^2) := by
  have hr2 : ‖r^2‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact pow_lt_one₀ hr0.le hr1 (by norm_num)
  have h1 : Summable (fun n : ℕ => r^(2*n)) := by
    have := summable_geometric_of_norm_lt_one hr2
    apply this.congr
    intro n; rw [← pow_mul]
  have h2 : Summable (fun n : ℕ => (n:ℝ) * r^(2*n)) := by
    have := summable_pow_mul_geometric_of_norm_lt_one 1 hr2
    apply this.congr
    intro n
    rw [← pow_mul]
    ring
  apply Summable.div_const
  apply Summable.add
  · apply Summable.mul_right
    apply Summable.add
    · have := h1.mul_left (CN*MN)
      exact this.congr (fun n => by ring)
    · have := h2.mul_left (CN*2/r)
      exact this.congr (fun n => by ring)
  · have := h1.mul_left (CN*(CD*MD))
    exact this.congr (fun n => by ring)

theorem hasDerivAt_leftSeries (z : ℂ) (hz : ‖z‖ < 1) :
    HasDerivAt leftSeries (∑' n : ℕ, leftTermDeriv n z) z := by
  set r : ℝ := (‖z‖ + 1) / 2 with hr_def
  have hzr : ‖z‖ < r := by rw [hr_def]; linarith
  have hr1 : r < 1 := by rw [hr_def]; linarith [hz]
  have hr0 : 0 < r := by rw [hr_def]; linarith [norm_nonneg z]
  obtain ⟨CN, hCN⟩ := exists_uniform_leftNumerator_bound r hr0.le hr1
  obtain ⟨MN, hMN⟩ := exists_uniform_logDeriv_bound r hr0.le hr1
  obtain ⟨CD, hCD⟩ := exists_uniform_rightDenominator_bound r hr0.le hr1
  obtain ⟨MD, hMD⟩ := exists_uniform_rightDenominatorLogDeriv_bound r hr0.le hr1
  obtain ⟨ε, hε, hεb⟩ := exists_uniform_rightDenominator_lower_bound r hr0.le hr1
  have hCN0 : 0 ≤ CN := le_trans (norm_nonneg _) (hCN 0 (by simp [hr0.le]) 0)
  have hCD0 : 0 ≤ CD := le_trans (norm_nonneg _) (hCD 0 (by simp [hr0.le]) 0)
  have hMN0 : 0 ≤ MN := le_trans (norm_nonneg _) (hMN 0 (by simp [hr0.le]) 0)
  have hMD0 : 0 ≤ MD := le_trans (norm_nonneg _) (hMD 0 (by simp [hr0.le]) 0)
  have hu := summable_leftTermDeriv_bound r hr0 hr1 CN MN CD MD ε hε
  have hg : ∀ n (y : ℂ), y ∈ Metric.ball (0:ℂ) r →
      HasDerivAt (fun q : ℂ => leftTerm q n) (leftTermDeriv n y) y := by
    intro n y hy
    rw [Metric.mem_ball, dist_zero_right] at hy
    exact hasDerivAt_leftTerm' n y (hy.trans_le hr1.le)
  have hg' : ∀ n (y : ℂ), y ∈ Metric.ball (0:ℂ) r →
      ‖leftTermDeriv n y‖ ≤
        ((CN*MN*r^(2*n) + CN*(2*(n:ℝ))*(r^(2*n)/r))*CD + CN*r^(2*n)*(CD*MD)) / ε^2 := by
    intro n y hy
    rw [Metric.mem_ball, dist_zero_right] at hy
    exact norm_leftTermDeriv_le r hr0 hr1 CN MN CD MD ε hCN0 hMN0 hCD0 hMD0 hε
      y hy.le n (hCN y hy.le n) (hMN y hy.le n) (hCD y hy.le n) (hMD y hy.le n) (hεb y hy.le n)
  have hg0 : Summable (fun n : ℕ => leftTerm (0:ℂ) n) := by
    apply summable_of_ne_finset_zero (s := {0})
    intro n hn
    simp only [Finset.mem_singleton] at hn
    unfold leftTerm
    rw [zero_pow (by omega : 2*n ≠ 0), mul_zero, zero_div]
  have hy0 : (0:ℂ) ∈ Metric.ball (0:ℂ) r := by simp [Metric.mem_ball, hr0]
  have hyz : z ∈ Metric.ball (0:ℂ) r := by simp [Metric.mem_ball, dist_zero_right, hzr]
  exact hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
    (convex_ball 0 r).isPreconnected hg hg' hy0 hg0 hyz

end

end RNotes.PartII.Chapter06.Entry_6_3_10


