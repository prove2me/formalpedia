-- Prove2me | solution 1 for GRHReadable.New.Selmer.isNegligible_padicValNat_oddClassBound
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-12-10T01:17:07.143008+00:00
-- url     : https://prove2.me/submissions/8127a67b-e02d-4ce7-a948-283841e86b06

import Mathlib
import Definitions.hex_b4.hex_4e.Def_GRHReadableT169
import Definitions.hex_0c.hex_d1.Def_GRHReadableT185
import Theorems.hex_b8.hex_ed.Thm_GRHReadable_New_Data_log_classNumber_le
import Theorems.hex_a9.hex_6b.Thm_GRHReadable_New_Selmer_oddClassBound_le
import Theorems.hex_86.hex_e5.Thm_GRHReadable_New_Selmer_sum_padicValNat_mul_log_le

section
-- module Solutions.GRHReadable.New.Congruences.FitTwistsExist
attribute [-instance] _root_.GRHReadable.New.Data.fintypeQuotientNodeLevel _root_.GRHReadable.New.Data.instIsLocalHomQuotientRingOfIntegersEIdealIdealGridModulusTriangleModulusFalseRingHomReduceToTriangle _root_.GRHReadable.New.Data.isStd_gridSpace_last _root_.GRHReadable.New.Rows.instInnerProductSpaceComplexSecondFactorFormValues _root_.GRHReadable.New.Rows.instNormedAddCommGroupSecondFactorFormValues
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

/-- **The odd classes are few.** The integer `oddClassBound D` is at most `2 ^ (4 (N + t + 3) ^ 27)`
times the class number of `D.E`, for the cyclotomic conductor `N`. Its `l`-adic valuation bounds the
lengths of the groups of odd classes (`shaOdd`), Galois cohomology classes of `D.E` with
coefficients in Tate twists of `O/l^ν`. These valuations are negligible with the exponent `2000`:
with weights `log l` they sum to at most `D.x ^ 2000` over every finite set of primes. -/
lemma New.Selmer.isNegligible_padicValNat_oddClassBound_oai {P : Parameters} (D : Data P) :
    D.IsNegligible 2000 fun l : ℕ ↦ padicValNat l (oddClassBound D) := by
  refine ⟨fun l ↦ Nat.cast_nonneg _, fun T hT ↦ ?_⟩
  calc ∑ l ∈ T, (padicValNat l (oddClassBound D) : ℝ) * log l
      ≤ log (2 ^ (4 * (D.cyclotomicConductor + D.t + 3) ^ 27) * NumberField.classNumber D.E : ℕ) :=
        sum_padicValNat_mul_log_le T hT (oddClassBound_le D)
    _ = 4 * (D.cyclotomicConductor + D.t + 3) ^ 27 * log 2 + log (NumberField.classNumber D.E) := by
        push_cast
        rw [log_mul (by positivity) (mod_cast NumberField.classNumber_ne_zero D.E), log_pow]
        push_cast
        ring
    _ ≤ 4 * (D.cyclotomicConductor + D.t + 3) ^ 27 * log 2 + D.x ^ 30 := by
      grw [D.log_classNumber_le]
    _ ≤ D.x ^ 2000 := D.le_of_hasLogBound
end GRHReadable
end

theorem solution : type_of% @GRHReadable.New.Selmer.isNegligible_padicValNat_oddClassBound_oai := @GRHReadable.New.Selmer.isNegligible_padicValNat_oddClassBound_oai
