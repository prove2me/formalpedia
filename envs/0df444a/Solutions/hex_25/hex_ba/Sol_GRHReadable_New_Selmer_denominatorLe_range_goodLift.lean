-- Prove2me | solution 1 for GRHReadable.New.Selmer.denominatorLe_range_goodLift
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-12-10T01:19:31.174647+00:00
-- url     : https://prove2.me/submissions/e2d5c7c3-9500-41e1-a210-c20fd7f1a7cf

import Mathlib
import Definitions.hex_b4.hex_4e.Def_GRHReadableT169
import Definitions.hex_a3.hex_96.Def_GRHReadableT182
import Definitions.hex_0c.hex_d1.Def_GRHReadableT185
import Theorems.hex_a9.hex_03.Thm_GRHReadable_New_Selmer_denominatorLe_clearingBound
import Theorems.hex_50.hex_55.Thm_GRHReadable_New_Selmer_range_goodLift_le_span_hasLiftHeckePolynomial

section
-- module Solutions.GRHReadable.New.Congruences.FitTwistsExist
attribute [-instance] _root_.GRHReadable.New.Data.fintypeQuotientNodeLevel _root_.GRHReadable.New.Data.instIsLocalHomQuotientRingOfIntegersEIdealIdealGridModulusTriangleModulusFalseRingHomReduceToTriangle _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Grading.instMulActionProdSubtypeGMemSubgroupRatBesselRatParabolicQuotientMatrix𝔸AddSubgroupRatMatricesNonnegMaps _root_.GRHReadable.New.Rows.instInnerProductSpaceComplexSecondFactorFormValues _root_.GRHReadable.New.Rows.instNormedAddCommGroupSecondFactorFormValues
attribute [-simp] _root_.GRHReadable.New.FrobeniusCycle.one_add_val_sub_one_sub _root_.GRHReadable.New.adicFiltration
namespace GRHReadable.Finset end GRHReadable.Finset
namespace GRHReadable.New end GRHReadable.New
namespace GRHReadable.New.Data end GRHReadable.New.Data
namespace GRHReadable.New.GaloisRep end GRHReadable.New.GaloisRep
namespace GRHReadable.New.Selmer end GRHReadable.New.Selmer
namespace GRHReadable.Polynomial end GRHReadable.Polynomial
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace GRHReadable
open GRHReadable


/-!
# All data have regular families of m-fold twists

This file states the conclusion of the Selmer group argument.

* `New.exists_isRegularFamily`: for all data `D` there is a family of `m`-fold twists, one for each
  prime `ℓ` and isomorphism `ι : ℂ ≃ ℚ̄_ℓ`, that is regular (`New.Data.IsRegularFamily`): for the
  first `m` powers of its members the inverse ratios of `L`-values have height at most `D.x₁`, and
  the logarithms of the denominators of the projections to lifts sum over the primes to at most
  `D.denominatorBudget`.
* `New.Selmer.exists_mFoldTwist_hasDenominatorsLe`: the twist for one prime and one isomorphism.
* `New.Selmer.range_goodLift_le_span_hasLiftHeckePolynomial`: the lifts are spanned by forms that
  lift one of finitely many eigensystems, which do not depend on the twist.

Notions from other files:
* `New.Data.MFoldTwist`: a twist ϑ whose tame part ψ has ψ_wⁿ non-trivial for all places w in its
  set Q and 1 ≤ n ≤ m.
* `New.Data.IsNegligible`: nonnegative reals `e l` with `∑ e l log l ≤ x ^ C` over every finite set
  of primes, where `x = D.x` is the length of the prime sum, the smallest scale of the data.
* `New.Selmer.IsMainSummand`: an `ℓ`-adic Galois representation satisfies the local and global
  conditions `IsMainSummandLike` and, up to a twist and a string of characters, gives the traces of
  the representations attached to the lifts of a Hecke eigensystem, for all twists of a descent
  pair.
* `New.Selmer.DenominatorLe`: an operator `Λ` on a space `Z` of forms, with determinant of norm at
  least `exp (-(dim Z · r · β))` at `ι`, clears the denominators of the orthogonal projection to
  `Z`. Here `r` is the rank of the source of the lift.

## Relation to the literature

For each prime ℓ and each identification of the complex numbers with the algebraic closure of the
ℓ-adic numbers, there is a twist whose first m powers have few congruences. For these twists, the
denominators of projections to theta lifts and the divisibility of ratios of Hecke values sum over
all ℓ to a total that the heights afford. It is known that denominators of projections to lifts give
Selmer classes and that twisting lowers Selmer ranks. Related work: Prasanna, Integrality of a ratio
of Petersson norms, 2006 (after Ribet, 1976; Wiles); Klosin, Congruences among modular forms on
U(2,2) and the Bloch–Kato conjecture, 2009; Mazur–Rubin, Ranks of twists of elliptic curves, 2010.
-/

open _root_.GRHReadable.New _root_.GRHReadable.New.Selmer _root_.Submodule _root_.GRHReadable.New.Data _root_.GRHReadable.New.GaloisRep _root_.GRHReadable.Polynomial _root_.Polynomial _root_.Multiset _root_.GRHReadable.Finset _root_.Finset _root_.Real

/-- **Denominator for the space of lifts.** Let the modulus of the twist `ϑ` be auxiliary and its
ramification at most `twistError ℓ D` (`IsAuxTwist`). Suppose that every Hecke eigensystem `q` of
good forms on `W_m = D.spaceW D.m` has a main summand for the `j`-th descent pair of the trivial
twist `TameChar.one`. That is, there is a Galois representation `R` giving the traces attached to
all twisted lifts of `q` (`IsMainSummand`), and the twist of `R` by `ϑ⁻¹` has a short Selmer group
with divisible coefficients. Let `Z = (D.goodLift ϑ j).range` be the space of lifts for `ϑ` and `j`,
and let `r` be the size of `D.RowIndex`, the rank of `W_m`. Then some operator with determinant of
norm at least `ℓ ^ (-(dim Z · r · clearingBound D ℓ))` clears the denominators of the projection to
`Z` on integral forms orthogonal to the false lifts for the idempotent `D.e₀` of the good forms
(`DenominatorLe`). -/
lemma New.Selmer.denominatorLe_range_goodLift_oai {P : Parameters} {D : Data P} {ℓ : ℕ} [ThePrime ℓ]
    (ι : PadicIso ℓ) {ϑ : D.Twist} (j : D.LiftIndex)
    (h_aux : IsAuxTwist (badPlaces D ℓ) ϑ.Q ϑ.invAvatar (twistError ℓ D))
    (h_summand : ∀ q : FinPlace D.E × ℕ → ℂ,
      D.goodForms (D.spaceW D.m) ⊓ D.eigenPart (D.spaceW D.m) q ≠ ⊥ →
      ∃ R : GalRep ℓ D.E D.RowIndex,
        IsMainSummand (D.descentPair TameChar.one j) (fun (w : FinPlace D.E) (i : ℕ) ↦ q (w, i)) R ∧
        ∃ (γ : AbsGal D) (ζ : intQpBar ℓ),
          HasDivisibleSelmerLengthLe ϑ.invAvatar R ϑ.Q γ ζ (twistError ℓ D)) :
    DenominatorLe ι.ιℓ (D.descentPair ϑ j) D.e₀ (D.goodLift ϑ j).range
      (clearingBound D ℓ * log ℓ) := by
  have h_char : (D.descentPair ϑ j).u1Char = (D.descentPair TameChar.one j).u1Char *
    ϑ.toAutChar := by
    simp [descentPair, liftChar, toAutChar_one_and_toTwist_one_and_Q_one]
  refine denominatorLe_clearingBound ι ϑ h_aux
    ((range_goodLift_le_span_hasLiftHeckePolynomial j ϑ).trans (span_mono ?_))
  rintro y ⟨h_mem, h_labels, q, hq, h_lifts⟩
  obtain ⟨R, hR, h_selmer⟩ := h_summand q hq
  -- `y` is a lift generator, with the system `q` and the main summand `R`
  exact ⟨h_mem, h_labels, _, h_lifts, R, D.descentPair TameChar.one j, hR, h_char, h_selmer⟩
end GRHReadable
end

theorem solution : type_of% @GRHReadable.New.Selmer.denominatorLe_range_goodLift_oai := @GRHReadable.New.Selmer.denominatorLe_range_goodLift_oai
