-- Prove2me | Definitions.hex_46.hex_68.Def_RNotes_Upstream_FiniteQBinomial
-- name    : RNotes_Upstream_FiniteQBinomial
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-04T21:59:39.089336+00:00
-- url     : https://prove2.me/theorems/4668dda8-4439-5a7a-82c9-23099bb6c3ab
-- title:
--   Lost Notebook formalization support module Upstream.FiniteQBinomial
-- statement:
--   Support module `RNotes.Upstream.FiniteQBinomial` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 7 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.Upstream.FiniteQBinomial of the rnote repository at 163a232e.

import Definitions.hex_85.hex_e6.Def_RNotes_Upstream_QSeries
import Definitions.hex_78.hex_3c.Def_RNotesQseries_Chapter03

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
The larger Chapter 3 import is isolated from the basic q-Pochhammer facade.
-/

namespace RNotes.Upstream

theorem finiteQBinomialTheorem {R : Type*} [CommSemiring R]
    (q x : R) (n : ℕ) :
    RNotesQseries.PartI.Ch03.qBinomialLHS q x n =
      RNotesQseries.PartI.Ch03.qBinomialRHS q x n :=
  RNotesQseries.PartI.Ch03.finiteQBinomialTheorem q x n

/-- The Pascal recurrence oriented so that the lower index is incremented. -/
theorem gaussianBinomial_pascal {R : Type*} [CommSemiring R]
    (q : R) (n k : ℕ) (hk : k ≤ n) :
    gaussianBinomial q (n + 1) (k + 1) =
      q ^ (k + 1) * gaussianBinomial q n (k + 1) +
        gaussianBinomial q n k := by
  simpa [Nat.succ_eq_add_one] using
    RNotesQseries.PartI.Ch03.gaussianBinom_pascal_alt q n k hk

/-- Symmetry of Gaussian binomial coefficients inside their finite range. -/
theorem gaussianBinomial_symm {R : Type*} [CommSemiring R]
    (q : R) (n k : ℕ) (hk : k ≤ n) :
    gaussianBinomial q n k = gaussianBinomial q n (n - k) :=
  RNotesQseries.PartI.Ch03.gaussianBinom_symm q n k hk

/-- The complementary Pascal recurrence, with the power attached to the
unshifted lower index. -/
theorem gaussianBinomial_pascal_left {R : Type*} [CommSemiring R]
    (q : R) (n k : ℕ) :
    gaussianBinomial q (n + 1) (k + 1) =
      gaussianBinomial q n (k + 1) +
        q ^ (n - k) * gaussianBinomial q n k := rfl

/-- Gaussian binomial coefficients vanish when the lower index exceeds the
upper index. -/
theorem gaussianBinomial_eq_zero_of_lt {R : Type*} [CommRing R]
    (q : R) {n k : ℕ} (h : n < k) :
    gaussianBinomial q n k = 0 :=
  RNotesQseries.PartI.Ch03.gaussianBinom_eq_zero_of_lt q h

/-- Product form of a Gaussian binomial coefficient. -/
theorem gaussianBinomial_mul_finiteQPochhammer {R : Type*} [CommRing R]
    (q : R) (n k : ℕ) (hk : k ≤ n) :
    gaussianBinomial q n k * finiteQPochhammer q k *
        finiteQPochhammer q (n - k) =
      finiteQPochhammer q n :=
  RNotesQseries.PartI.Ch03.gaussianBinom_mul_qPochhammer_eq q n k hk

/-- Finite q-binomial expansion of `(z;q)_n`, in ordinary `Finset` form. -/
theorem finiteQPoch_qBinomialExpansion {R : Type*} [CommRing R]
    (q z : R) (n : ℕ) :
    finiteQPoch z q n =
      ∑ k ∈ Finset.range (n + 1),
        gaussianBinomial q n k * q ^ (k * (k - 1) / 2) *
          (-1 : R) ^ k * z ^ k := by
  rw [← RNotesQseries.PartI.Ch03.natSum_eq_sum_range]
  exact RNotesQseries.PartI.Ch03.qBinomialTheorem_chanForm q z n

end RNotes.Upstream


