-- Prove2me | Definitions.hex_02.hex_96.Def_RNotes_PartII_Chapter03_Entry_3_4_2_FiniteWatson
-- name    : RNotes_PartII_Chapter03_Entry_3_4_2_FiniteWatson
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T21:46:50.179033+00:00
-- url     : https://prove2.me/theorems/0296a63d-f57d-5bfa-ac9f-ec47e4350250
-- title:
--   Lost Notebook formalization support module PartII.Chapter03.Entry_3_4_2_FiniteWatson
-- statement:
--   Support module `RNotes.PartII.Chapter03.Entry_3_4_2_FiniteWatson` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 5 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter03.Entry_3_4_2_FiniteWatson of the rnote repository at 10f18208.

import Definitions.hex_2d.hex_70.Def_RNotes_PartII_Chapter03_Entry_3_4_2

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Entry 3.4.2: exact finite Watson specialization

The source applies Bailey's transformation at base `Q=q²`, Bailey parameter
`A=a²q²`, and auxiliary parameters
`(b,c,d,e)=(aq²,aq,-1/τ,-aq)` in the notation of the local finite Watson
theorem.  Andrews--Berndt call these four parameters `(c,d,e,f)`; the change
of letters is the only permutation.

To obtain a bilateral limit, the terminating identity of length `2N` must be
Cauchy-centered.  Thus `A` is replaced by `A*Q⁻²ᴺ`, each auxiliary
parameter by its product with `Q⁻ᴺ`, and the natural index `k` is written
as `N+j`.  This file records only that exact finite coordinate change.  It
does not take `τ → 0`, pass `N → ∞`, or simplify the transformed product.
-/

namespace RNotes.PartII.Chapter03.Entry_3_4_2

open RNotes
open RNotes.Foundation.FiniteWatson

/-! ## Cauchy-centered terms -/

/-- The conventional terminating `4phi3` coefficient after the Entry 3.4.2
parameter specialization and the Cauchy shift `k=N+j`.  The total extension
outside `-N ≤ j ≤ N` is harmless because only the centered finite sums use
this definition. -/
noncomputable def centeredWatsonFourPhiTerm
    (a q τ : ℂ) (N : ℕ) (j : ℤ) : ℂ :=
  let Q := q ^ 2
  let A := a ^ 2 * Q
  watsonStandardFourPhiTerm
    (A * Q⁻¹ ^ (2 * N)) Q
    ((a * Q) * Q⁻¹ ^ N) ((a * q) * Q⁻¹ ^ N)
    ((-1 / τ) * Q⁻¹ ^ N) ((-a * q) * Q⁻¹ ^ N)
    (2 * N) (Int.toNat ((N : ℤ) + j))

/-- The square-root-free terminating `8phi7` coefficient in the same
centered coordinates.  Keeping both sides in the generic Watson notation
makes the finite transformation auditable before any homogeneous endpoint
or source-term normalization is introduced. -/
noncomputable def centeredWatsonEightPhiTerm
    (a q τ : ℂ) (N : ℕ) (j : ℤ) : ℂ :=
  let Q := q ^ 2
  let A := a ^ 2 * Q
  watsonStandardEightPhiTerm
    (A * Q⁻¹ ^ (2 * N)) Q
    ((a * Q) * Q⁻¹ ^ N) ((a * q) * Q⁻¹ ^ N)
    ((-1 / τ) * Q⁻¹ ^ N) ((-a * q) * Q⁻¹ ^ N)
    (2 * N) (Int.toNat ((N : ℤ) + j))

/-! ## Exact reindexing and finite transformation -/

/-- Reindexing the specialized `4phi3` sum by `j=k-N` splits it into its
nonnegative and strict-negative Cauchy blocks.  This is a finite bijection;
no convergence or denominator hypothesis is involved. -/
theorem centeredWatsonFourPhiSum (a q τ : ℂ) (N : ℕ) :
    let Q := q ^ 2
    let A := a ^ 2 * Q
    (∑ k ∈ Finset.range (2 * N + 1),
        watsonStandardFourPhiTerm
          (A * Q⁻¹ ^ (2 * N)) Q
          ((a * Q) * Q⁻¹ ^ N) ((a * q) * Q⁻¹ ^ N)
          ((-1 / τ) * Q⁻¹ ^ N) ((-a * q) * Q⁻¹ ^ N)
          (2 * N) k) =
      (∑ n ∈ Finset.range (N + 1),
        centeredWatsonFourPhiTerm a q τ N (n : ℤ)) +
      ∑ m ∈ Finset.range N,
        centeredWatsonFourPhiTerm a q τ N (Int.negSucc m) := by
  dsimp only
  rw [← centeredRangeSum (centeredWatsonFourPhiTerm a q τ N) N]
  apply Finset.sum_congr rfl
  intro k hk
  unfold centeredWatsonFourPhiTerm
  congr 2
  have hklt : k < 2 * N + 1 := Finset.mem_range.mp hk
  omega

/-- The identical Cauchy reindexing for the specialized `8phi7` side. -/
theorem centeredWatsonEightPhiSum (a q τ : ℂ) (N : ℕ) :
    let Q := q ^ 2
    let A := a ^ 2 * Q
    (∑ k ∈ Finset.range (2 * N + 1),
        watsonStandardEightPhiTerm
          (A * Q⁻¹ ^ (2 * N)) Q
          ((a * Q) * Q⁻¹ ^ N) ((a * q) * Q⁻¹ ^ N)
          ((-1 / τ) * Q⁻¹ ^ N) ((-a * q) * Q⁻¹ ^ N)
          (2 * N) k) =
      (∑ n ∈ Finset.range (N + 1),
        centeredWatsonEightPhiTerm a q τ N (n : ℤ)) +
      ∑ m ∈ Finset.range N,
        centeredWatsonEightPhiTerm a q τ N (Int.negSucc m) := by
  dsimp only
  rw [← centeredRangeSum (centeredWatsonEightPhiTerm a q τ N) N]
  apply Finset.sum_congr rfl
  intro k hk
  unfold centeredWatsonEightPhiTerm
  congr 2
  have hklt : k < 2 * N + 1 := Finset.mem_range.mp hk
  omega

/-- Watson's terminating transformation at the exact Entry 3.4.2
parameters, in centered Cauchy orientation.  Every quotient regularity
condition is supplied by the generic endpoint package; the proof itself is
only specialization followed by the two finite reindexing equalities. -/
theorem finiteWatsonCenteredIdentity (a q τ : ℂ) (N : ℕ)
    (hreg : let Q := q ^ 2
      let A := a ^ 2 * Q
      WatsonFiniteRegular
        (A * Q⁻¹ ^ (2 * N)) Q
        ((a * Q) * Q⁻¹ ^ N) ((a * q) * Q⁻¹ ^ N)
        ((-1 / τ) * Q⁻¹ ^ N) ((-a * q) * Q⁻¹ ^ N) (2 * N)) :
    let Q := q ^ 2
    let A := a ^ 2 * Q
    ((∑ n ∈ Finset.range (N + 1),
        centeredWatsonEightPhiTerm a q τ N (n : ℤ)) +
      ∑ m ∈ Finset.range N,
        centeredWatsonEightPhiTerm a q τ N (Int.negSucc m)) =
      watsonStandardPrefactor
          (A * Q⁻¹ ^ (2 * N)) Q
          ((-1 / τ) * Q⁻¹ ^ N) ((-a * q) * Q⁻¹ ^ N) (2 * N) *
        ((∑ n ∈ Finset.range (N + 1),
          centeredWatsonFourPhiTerm a q τ N (n : ℤ)) +
        ∑ m ∈ Finset.range N,
          centeredWatsonFourPhiTerm a q τ N (Int.negSucc m)) := by
  dsimp only
  rw [← centeredWatsonEightPhiSum a q τ N,
    ← centeredWatsonFourPhiSum a q τ N]
  exact finiteWatsonStandardIdentity_of_regular
    ((a ^ 2 * q ^ 2) * (q ^ 2)⁻¹ ^ (2 * N)) (q ^ 2)
    ((a * (q ^ 2)) * (q ^ 2)⁻¹ ^ N)
    ((a * q) * (q ^ 2)⁻¹ ^ N)
    ((-1 / τ) * (q ^ 2)⁻¹ ^ N)
    ((-a * q) * (q ^ 2)⁻¹ ^ N) (2 * N) hreg

end RNotes.PartII.Chapter03.Entry_3_4_2


