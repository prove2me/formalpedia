-- Prove2me | Definitions.hex_b0.hex_9d.Def_RNotes_PartII_Chapter06_Entry_6_5_3_Expansion
-- name    : RNotes_PartII_Chapter06_Entry_6_5_3_Expansion
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T03:00:26.422131+00:00
-- url     : https://prove2.me/theorems/b09d02a5-8b6c-581e-a1dc-a70e2420a8c2
-- title:
--   Lost Notebook formalization support module PartII.Chapter06.Entry_6_5_3_Expansion
-- statement:
--   Support module `RNotes.PartII.Chapter06.Entry_6_5_3_Expansion` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 16 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter06.Entry_6_5_3_Expansion of the rnote repository at ff7e780a.

import Definitions.hex_cb.hex_cb.Def_RNotes_PartII_Chapter06_Entry_6_5_3
import Definitions.hex_86.hex_33.Def_RNotes_PartII_Chapter01_Entry_1_4_8
import Definitions.hex_8f.hex_50.Def_RNotes_PartII_Chapter04_Entry_4_2_1_Continuity

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Euler expansion of the complementary tails in Entry 6.5.3

All parameter-dependent denominators are replaced by infinite product tails.
Euler's entire expansion then separates the two summation indices. Only the
q-only finite products remain in denominators. The temporary reciprocal base
parameter is used on the punctured disk; the zero base is evaluated separately.
-/

namespace RNotes.PartII.Chapter06.Entry_6_5_3_Expansion
open RNotes Filter
open scoped BigOperators
noncomputable section

/-- The complementary tail after removing the first `n` odd factors. -/
def tail (a q : ℂ) (n : ℕ) : ℂ :=
  qPochhammerInfinity (a*q^(2*n+1)) (q^2)

/-- Euler's coefficient before its mixed `q^(2*n*m)` factor. -/
def coefficient (a q : ℂ) (m : ℕ) : ℂ :=
  Chapter01.Entry_1_4_6.eulerParameterTerm (q^2) (-a/q) m

/-- The coefficient's source normalization has an integral square exponent.
The proof cancels only a power of the nonzero base. -/
theorem coefficient_eq (a q : ℂ) (hq0 : q ≠ 0) (m : ℕ) :
    coefficient a q m = (-1:ℂ)^m*a^m*q^(m^2) /
      Upstream.finiteQPoch (q^2) (q^2) m := by
  unfold coefficient Chapter01.Entry_1_4_6.eulerParameterTerm
  have ht : 2*RNotesQseries.triangular m = m^2+m := by
    rw [RNotesQseries.two_mul_triangular]
    ring
  rw [div_pow, neg_pow, ← pow_mul, ht, pow_add]
  field_simp

/-- Euler coefficients are absolutely summable for every parameter, since
Euler's product expansion is entire in that parameter. -/
theorem coefficient_summable (a q : ℂ) (hq : ‖q‖ < 1) :
    Summable (coefficient a q) :=
  Chapter01.Entry_1_4_8.eulerParameterSeries_summable (q^2) (-a/q)
    (Chapter01.Heine.norm_sq_lt_one q hq)

/-- A shifted Euler parameter exposes the mixed power without any division
by a parameter-dependent factor. -/
theorem coefficient_shift (a q : ℂ) (n m : ℕ) :
    Chapter01.Entry_1_4_6.eulerParameterTerm (q^2) ((-a/q)*q^(2*n)) m =
      coefficient a q m*q^(2*n*m) := by
  unfold coefficient Chapter01.Entry_1_4_6.eulerParameterTerm
  rw [mul_pow, ← pow_mul]
  ring

/-- Euler evaluates the actual product tail on the punctured base disk. -/
theorem tail_eq_tsum (a q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (n : ℕ) :
    tail a q n = ∑' m : ℕ, coefficient a q m*q^(2*n*m) := by
  have he := Chapter01.Entry_1_4_6.eulerParameterSeries_eq_product
    (q^2) ((-a/q)*q^(2*n)) (Chapter01.Heine.norm_sq_lt_one q hq)
  have hp : -((-a/q)*q^(2*n))*q^2 = a*q^(2*n+1) := by
    rw [pow_add, pow_one]
    field_simp
  rw [hp] at he
  exact he.symm.trans (tsum_congr (coefficient_shift a q n))

/-- The sole finite denominator in the continued left row is nonzero on
the disk, independently of the source parameter. -/
theorem negative_prefix_ne_zero (q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    Upstream.finiteQPoch (-q) q n ≠ 0 :=
  finiteQPoch_ne_zero_of_norm_lt_one (-q) q (by simpa using hq) hq n

/-- Reciprocal negative prefixes are uniformly bounded, by convergence to
the inverse of their nonzero infinite product. -/
theorem inverse_prefix_bound (q : ℂ) (hq : ‖q‖ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      ‖(Upstream.finiteQPoch (-q) q n)⁻¹‖ ≤ C := by
  have hz := qPochhammerInfinity_ne_zero_of_finiteQPoch (-q) q hq
    (negative_prefix_ne_zero q hq)
  have ht := (tendsto_finiteQPoch_atTop (-q) q hq).inv₀ hz
  obtain ⟨C,hC⟩ := (Metric.isBounded_range_of_tendsto _ ht).exists_norm_le
  exact ⟨C,(norm_nonneg _).trans (hC _ ⟨0,rfl⟩),fun n => hC _ ⟨n,rfl⟩⟩

/-- The expanded left row separates a geometric index and an entire Euler
coefficient; this form makes its absolute double summability explicit. -/
def leftDoubleTerm (a q : ℂ) (n m : ℕ) : ℂ :=
  q^n*coefficient a q m*q^(2*n*m)/(Upstream.finiteQPoch (-q) q n)

/-- A product of a geometric majorant and the absolute Euler coefficients
justifies interchanging the two infinite sums for every fixed parameter. -/
theorem leftDoubleTerm_summable (a q : ℂ) (hq : ‖q‖ < 1) :
    Summable (Function.uncurry (leftDoubleTerm a q)) := by
  obtain ⟨C,hC0,hC⟩ := inverse_prefix_bound q hq
  have hg := (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left C
  have he := (coefficient_summable a q hq).norm
  have hm := hg.mul_of_nonneg he
    (fun n => mul_nonneg hC0 (pow_nonneg (norm_nonneg q) n)) (fun _ => norm_nonneg _)
  apply hm.of_norm_bounded
  rintro ⟨n,m⟩
  have hx : ‖q‖^(2*n*m) ≤ 1 := pow_le_one₀ (norm_nonneg q) hq.le
  simp only [Function.uncurry_apply_pair,leftDoubleTerm,div_eq_mul_inv,norm_mul,norm_pow]
  calc
    _ ≤ ‖q‖^n*‖coefficient a q m‖*1*C := by gcongr; exact hC n
    _ = (C*‖q‖^n)*‖coefficient a q m‖ := by ring

/-- The left row after clearing the source's parameter-dependent product. -/
def continuedLeftTerm (a q : ℂ) (n : ℕ) : ℂ :=
  q^n*tail a q n/(Upstream.finiteQPoch (-q) q n)

/-- Euler's row sum recovers the continued left summand. -/
theorem leftDouble_row (a q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (n : ℕ) :
    (∑' m : ℕ, leftDoubleTerm a q n m) = continuedLeftTerm a q n := by
  rw [continuedLeftTerm,tail_eq_tsum a q hq hq0 n,← tsum_mul_left,← tsum_div_const]
  apply tsum_congr
  intro m
  unfold leftDoubleTerm
  ring

/-- The first continued right row, before its outer factor two. -/
def continuedRightTerm (a q : ℂ) (n : ℕ) : ℂ :=
  a^n*q^(2*n^2)*tail a q n

/-- Euler expansion of the first continued right row. Its antidiagonals are
exactly the finite convolution supplied by the triangular identity. -/
def rightDoubleTerm (a q : ℂ) (n m : ℕ) : ℂ :=
  a^n*q^(2*n^2)*coefficient a q m*q^(2*n*m)

/-- A product of two Gaussian majorants proves absolute double summability;
there is no restriction on the size of the source parameter. -/
theorem rightDoubleTerm_summable (a q : ℂ) (hq : ‖q‖ < 1) :
    Summable (Function.uncurry (rightDoubleTerm a q)) := by
  have hg := Chapter04.Entry_4_2_1.summable_pow_mul_square ‖a‖ q (norm_nonneg a) hq
  simp only [norm_pow] at hg
  have he := (coefficient_summable a q hq).norm
  have hm := hg.mul_of_nonneg he (fun n => by positivity) (fun _ => norm_nonneg _)
  apply hm.of_norm_bounded
  rintro ⟨n,m⟩
  have hx : ‖q‖^(2*n*m) ≤ 1 := pow_le_one₀ (norm_nonneg q) hq.le
  have hn : ‖q‖^(2*n^2) ≤ ‖q‖^(n^2) :=
    pow_le_pow_of_le_one (norm_nonneg q) hq.le (by omega)
  simp only [Function.uncurry_apply_pair,rightDoubleTerm,norm_mul,norm_pow]
  calc
    _ ≤ ‖a‖^n*‖q‖^(n^2)*‖coefficient a q m‖*1 := by gcongr
    _ = (‖a‖^n*‖q‖^(n^2))*‖coefficient a q m‖ := by ring

/-- The right Euler row sums to the actual complementary product. -/
theorem rightDouble_row (a q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (n : ℕ) :
    (∑' m : ℕ, rightDoubleTerm a q n m) = continuedRightTerm a q n := by
  rw [continuedRightTerm,tail_eq_tsum a q hq hq0 n,← tsum_mul_left]
  apply tsum_congr
  intro m
  unfold rightDoubleTerm
  ring

end
end RNotes.PartII.Chapter06.Entry_6_5_3_Expansion


