-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.AlgPoly.sum_eval
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T09:43:37.637919+00:00
-- url     : https://prove2.me/submissions/3a49efeb-dafd-4028-a1c5-b1c4f5ef1657

import Mathlib
import Definitions.hex_0e.hex_c1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ArithmeticHilbertSamuelLowerBound
import Definitions.hex_16.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AlgebraicElementHomogRelation

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.AlgPoly
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
namespace GlobalTheory.CompanionTheory.Ar.AlgPoly
theorem _root_.solution (q : Polynomial ℂ) (n : ℕ) (hn : q.natDegree ≤ n) (τ : ℂ) :
    ∑ j ∈ Finset.range (n + 1), q.coeff j * τ ^ j = q.eval τ := by
  exact (Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hn) τ).symm
end GlobalTheory.CompanionTheory.Ar.AlgPoly
