-- Prove2me | Definitions.hex_e9.hex_88.Def_RNotes_PartII_Chapter05_Entry_5_4_4_Regrouping
-- name    : RNotes_PartII_Chapter05_Entry_5_4_4_Regrouping
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T02:59:57.820293+00:00
-- url     : https://prove2.me/theorems/e98814a7-a121-5751-8f8d-96d7455d8cee
-- title:
--   Lost Notebook formalization support module PartII.Chapter05.Entry_5_4_4_Regrouping
-- statement:
--   Support module `RNotes.PartII.Chapter05.Entry_5_4_4_Regrouping` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 21 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter05.Entry_5_4_4_Regrouping of the rnote repository at ff7e780a.

import Definitions.hex_a8.hex_33.Def_RNotes_PartII_Chapter05_Entry_5_4_4_Finite

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Part II, Entry 5.4.4: finite adjacent regrouping

This module proves the fixed-outer-index content of equation (5.4.9).  The
zero-extended centered Gaussian coefficient avoids truncated natural
subtraction at the endpoint of the source's bilateral sum.
-/

namespace RNotes.PartII.Chapter05.Entry_5_4_4

open RNotes

noncomputable section

/-- The numerator product at a fixed outer index. -/
noncomputable def finiteNumerator (a q : ℂ) (N : ℕ) : ℂ :=
  Upstream.finiteQPoch (a * q) (q ^ 2) N *
    Upstream.finiteQPoch (q / a) (q ^ 2) N

/-- The centered Gaussian coefficient, extended by zero past its support. -/
noncomputable def centeredGaussianCoefficient (q : ℂ) (N j : ℕ) : ℂ :=
  Upstream.gaussianBinomial (q ^ 2) (2 * N) (N + j)

/-- The adjacent bracket occurring in equation (5.4.9). -/
noncomputable def adjacentGaussianKernel (q : ℂ) (N j : ℕ) : ℂ :=
  centeredGaussianCoefficient q N j -
    q ^ (2 * j + 1) * centeredGaussianCoefficient q N (j + 1)

noncomputable def centeredLaurentTerm
    (a q : ℂ) (N j : ℕ) : ℂ :=
  (-1 : ℂ) ^ j * a ^ j * q ^ (j ^ 2) *
    centeredGaussianCoefficient q N j

noncomputable def centeredLaurentSum
    (a q : ℂ) (N : ℕ) : ℂ :=
  ∑ j ∈ Finset.range (N + 1), centeredLaurentTerm a q N j

noncomputable def centeredLaurentTail
    (a q : ℂ) (N : ℕ) : ℂ :=
  ∑ j ∈ Finset.range N, centeredLaurentTerm a q N (j + 1)

noncomputable def adjacentLaurentTerm
    (a q : ℂ) (N j : ℕ) : ℂ :=
  (-1 : ℂ) ^ j * a ^ j * q ^ (j ^ 2) *
    adjacentGaussianKernel q N j

noncomputable def adjacentLaurentSum
    (a q : ℂ) (N : ℕ) : ℂ :=
  ∑ j ∈ Finset.range (N + 1), adjacentLaurentTerm a q N j

/-- Inside the support, symmetry recovers the source's `N-j` orientation. -/
theorem centeredGaussianCoefficient_eq_source_of_le
    (q : ℂ) (N j : ℕ) (hj : j ≤ N) :
    centeredGaussianCoefficient q N j =
      Upstream.gaussianBinomial (q ^ 2) (2 * N) (N - j) := by
  have hsymm := Upstream.gaussianBinomial_symm
    (q ^ 2) (2 * N) (N + j) (by omega)
  have hsub : 2 * N - (N + j) = N - j := by omega
  simpa [centeredGaussianCoefficient, hsub] using hsymm

/-- The centered coefficient vanishes beyond its finite support. -/
theorem centeredGaussianCoefficient_zero_of_lt
    (q : ℂ) (N j : ℕ) (hj : N < j) :
    centeredGaussianCoefficient q N j = 0 := by
  unfold centeredGaussianCoefficient
  exact Upstream.gaussianBinomial_eq_zero_of_lt (q ^ 2) (by omega)

/-- The adjacent bracket in the source's lower-index orientation away from
the endpoint, where both natural subtractions are genuine. -/
theorem adjacentGaussianKernel_eq_source_of_lt
    (q : ℂ) (N j : ℕ) (hj : j < N) :
    adjacentGaussianKernel q N j =
      Upstream.gaussianBinomial (q ^ 2) (2 * N) (N - j) -
        q ^ (2 * j + 1) *
          Upstream.gaussianBinomial (q ^ 2) (2 * N) (N - j - 1) := by
  rw [adjacentGaussianKernel,
    centeredGaussianCoefficient_eq_source_of_le q N j (by omega),
    centeredGaussianCoefficient_eq_source_of_le q N (j + 1) (by omega)]
  have hsub : N - (j + 1) = N - j - 1 := by omega
  rw [hsub]

/-- At the diagonal the second, out-of-range coefficient is zero. -/
@[simp] theorem adjacentGaussianKernel_diag (q : ℂ) (N : ℕ) :
    adjacentGaussianKernel q N N = 1 := by
  rw [adjacentGaussianKernel,
    centeredGaussianCoefficient_zero_of_lt q N (N + 1) (by omega)]
  have hadd : N + N = 2 * N := by omega
  simp [centeredGaussianCoefficient, hadd]

/-- The effective lower limit of the later inner series is `N=j`. -/
@[simp] theorem adjacentGaussianKernel_zero_of_lt
    (q : ℂ) (N j : ℕ) (hN : N < j) :
    adjacentGaussianKernel q N j = 0 := by
  rw [adjacentGaussianKernel,
    centeredGaussianCoefficient_zero_of_lt q N j hN,
    centeredGaussianCoefficient_zero_of_lt q N (j + 1) (by omega)]
  ring

@[simp] theorem centeredLaurentTerm_boundary
    (a q : ℂ) (N : ℕ) :
    centeredLaurentTerm a q N (N + 1) = 0 := by
  rw [centeredLaurentTerm,
    centeredGaussianCoefficient_zero_of_lt q N (N + 1) (by omega)]
  ring

/-- Equation (5.4.8) in the split notation used by the regrouping proof. -/
theorem finiteLaurentExpansion_split
    (a q : ℂ) (N : ℕ) (ha : a ≠ 0) :
    finiteNumerator a q N =
      centeredLaurentSum a q N + centeredLaurentTail a⁻¹ q N := by
  simpa [finiteNumerator, centeredLaurentSum, centeredLaurentTail,
    centeredLaurentTerm, centeredGaussianCoefficient, Nat.add_assoc] using
      finiteLaurentExpansion a q N ha

/-- Multiplication by `a⁻¹` shifts one Laurent coefficient and creates
the adjacent bracket in (5.4.9). -/
theorem adjacentLaurentTerm_eq_shifted
    (a q : ℂ) (N j : ℕ) (ha : a ≠ 0) :
    adjacentLaurentTerm a q N j =
      centeredLaurentTerm a q N j +
        a⁻¹ * centeredLaurentTerm a q N (j + 1) := by
  have hsign : (-1 : ℂ) ^ (j + 1) = -((-1 : ℂ) ^ j) := by
    rw [pow_succ]
    ring
  have hsquare : (j + 1) ^ 2 = j ^ 2 + (2 * j + 1) := by ring
  unfold adjacentLaurentTerm adjacentGaussianKernel centeredLaurentTerm
  rw [hsign, hsquare, pow_add, pow_succ a j]
  field_simp [ha]
  ring

private theorem shiftedCenteredLaurentSum (a q : ℂ) (N : ℕ) :
    (∑ j ∈ Finset.range (N + 1), centeredLaurentTerm a q N (j + 1)) =
      centeredLaurentTail a q N := by
  unfold centeredLaurentTail
  rw [Finset.sum_range_succ, centeredLaurentTerm_boundary]
  simp

/-- Sum-level adjacent coefficient shift. -/
theorem adjacentLaurentSum_eq
    (a q : ℂ) (N : ℕ) (ha : a ≠ 0) :
    adjacentLaurentSum a q N =
      centeredLaurentSum a q N + a⁻¹ * centeredLaurentTail a q N := by
  calc
    adjacentLaurentSum a q N =
        ∑ j ∈ Finset.range (N + 1),
          (centeredLaurentTerm a q N j +
            a⁻¹ * centeredLaurentTerm a q N (j + 1)) := by
      apply Finset.sum_congr rfl
      intro j _hj
      exact adjacentLaurentTerm_eq_shifted a q N j ha
    _ =
        (∑ j ∈ Finset.range (N + 1), centeredLaurentTerm a q N j) +
          ∑ j ∈ Finset.range (N + 1),
            a⁻¹ * centeredLaurentTerm a q N (j + 1) := by
      rw [Finset.sum_add_distrib]
    _ = centeredLaurentSum a q N +
        a⁻¹ * (∑ j ∈ Finset.range (N + 1),
          centeredLaurentTerm a q N (j + 1)) := by
      rw [← Finset.mul_sum]
      rfl
    _ = centeredLaurentSum a q N +
        a⁻¹ * centeredLaurentTail a q N := by
      rw [shiftedCenteredLaurentSum]

/-- The finite numerator is invariant under `a ↦ a⁻¹`. -/
@[simp] theorem finiteNumerator_inv (a q : ℂ) (N : ℕ) :
    finiteNumerator a⁻¹ q N = finiteNumerator a q N := by
  have hfirst : a⁻¹ * q = q / a := by
    simp [div_eq_mul_inv, mul_comm]
  have hsecond : q / a⁻¹ = a * q := by
    simp [div_eq_mul_inv, mul_comm]
  unfold finiteNumerator
  rw [hfirst, hsecond]
  ring

/-- Complete fixed-outer-index regrouping underlying equation (5.4.9). -/
theorem finiteAdjacentRegrouping
    (a q : ℂ) (N : ℕ) (ha : a ≠ 0) :
    (1 + a⁻¹) * finiteNumerator a q N =
      adjacentLaurentSum a q N +
        a⁻¹ * adjacentLaurentSum a⁻¹ q N := by
  have hai : a⁻¹ ≠ 0 := inv_ne_zero ha
  have hsplit := finiteLaurentExpansion_split a q N ha
  have hsplitInv := finiteLaurentExpansion_split a⁻¹ q N hai
  rw [adjacentLaurentSum_eq a q N ha,
    adjacentLaurentSum_eq a⁻¹ q N hai]
  simp only [inv_inv]
  calc
    (1 + a⁻¹) * finiteNumerator a q N =
        finiteNumerator a q N + a⁻¹ * finiteNumerator a q N := by ring
    _ = finiteNumerator a q N +
        a⁻¹ * finiteNumerator a⁻¹ q N := by
      rw [finiteNumerator_inv]
    _ =
        (centeredLaurentSum a q N + centeredLaurentTail a⁻¹ q N) +
          a⁻¹ *
            (centeredLaurentSum a⁻¹ q N + centeredLaurentTail a q N) := by
      rw [hsplit, hsplitInv]
      simp
    _ =
        (centeredLaurentSum a q N +
          a⁻¹ * centeredLaurentTail a q N) +
        a⁻¹ *
          (centeredLaurentSum a⁻¹ q N +
            a * centeredLaurentTail a⁻¹ q N) := by
      field_simp [ha]
      ring

/-- The literal finite outer-row equality inserted before the Fubini step. -/
theorem equation_5_4_9_fixedOuter
    (a q : ℂ) (N : ℕ) (ha : a ≠ 0) :
    (1 + a⁻¹) *
        (finiteNumerator a q N * q ^ N /
          Upstream.finiteQPoch (-q) q (2 * N + 1)) =
      (adjacentLaurentSum a q N +
          a⁻¹ * adjacentLaurentSum a⁻¹ q N) *
        q ^ N / Upstream.finiteQPoch (-q) q (2 * N + 1) := by
  rw [show
    (1 + a⁻¹) *
        (finiteNumerator a q N * q ^ N /
          Upstream.finiteQPoch (-q) q (2 * N + 1)) =
      ((1 + a⁻¹) * finiteNumerator a q N) * q ^ N /
        Upstream.finiteQPoch (-q) q (2 * N + 1) by ring,
    finiteAdjacentRegrouping a q N ha]

end

end RNotes.PartII.Chapter05.Entry_5_4_4


