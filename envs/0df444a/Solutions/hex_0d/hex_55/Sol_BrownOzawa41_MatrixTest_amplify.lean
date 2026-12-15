-- Prove2me | solution 1 for BrownOzawa41.MatrixTest.amplify
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:46:36.240201+00:00
-- url     : https://prove2.me/submissions/d3715ffc-fc5d-45a0-bdc6-5413a93011c2

import Mathlib.Algebra.SkewMonoidAlgebra.Basic
import Mathlib.Algebra.SkewMonoidAlgebra.Lift
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.CompletelyPositiveMap
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.CStarAlgebra.PositiveLinearMap
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Lp.lpHolder
import Definitions.hex_44.hex_bc.Def_BrownOzawa_BrownOzawa419

section
noncomputable section
namespace BrownOzawa41.MatrixTest
open scoped CStarAlgebra
open CStarMatrix

variable {A B : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  {n : Type*} [Fintype n] [DecidableEq n]

private lemma factor {x : A} (h : 0 ≤ x) : ∃ y, x = star y * y :=
  CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h

private lemma diag {M : CStarMatrix n n A} (h : 0 ≤ M) (i : n) : 0 ≤ M i i := by
  obtain ⟨Y, rfl⟩ := factor h
  simp only [mul_apply, star_apply]
  exact Finset.sum_nonneg fun _ _ => star_mul_self_nonneg _

private lemma vanish {M : CStarMatrix n n A} (h : 0 ≤ M) (hd : ∀ i, M i i ≤ 0) :
    M = 0 := by
  obtain ⟨Y, rfl⟩ := factor h
  have hy : Y = 0 := by
    ext j i
    have hz := le_antisymm (hd i) (diag h i)
    simp only [mul_apply, star_apply] at hz
    exact (CStarRing.star_mul_self_eq_zero_iff _).mp
      ((Finset.sum_eq_zero_iff_of_nonneg (fun k _ => star_mul_self_nonneg (Y k i))).mp
        hz j (Finset.mem_univ _))
  rw [hy, mul_zero]

private lemma test {X : A} (hx : IsSelfAdjoint X)
    (h : ∀ Y : A, 0 ≤ -(star Y * X * Y) → -(star Y * X * Y) = 0) : 0 ≤ X := by
  let N := X⁻
  have hn : 0 ≤ N := CFC.negPart_nonneg X
  have hs : star N = N := (IsSelfAdjoint.of_nonneg hn).star_eq
  have e : star N * X * N = -(star N * N * N) := by
    calc
      _ = star N * (X⁺ - N) * N := by rw [show X⁺ - N = X from CFC.posPart_sub_negPart X hx]
      _ = _ := by rw [hs, mul_sub, show N * X⁺ = 0 from CFC.negPart_mul_posPart X,
        zero_sub, neg_mul]
  have z : star N * N * N = 0 := by
    simpa only [e, neg_neg] using h N (by rw [e, neg_neg]; exact star_left_conjugate_nonneg hn N)
  have zz : N * N = 0 := by
    apply (CStarRing.star_mul_self_eq_zero_iff _).mp
    rw [star_mul, hs]
    simpa only [hs, mul_assoc, zero_mul] using congrArg (fun t => t * N) z
  exact (CFC.negPart_eq_zero_iff X hx).mp
    ((CStarRing.star_mul_self_eq_zero_iff N).mp (by rwa [hs]))

end BrownOzawa41.MatrixTest
end

noncomputable section
namespace BrownOzawa41.Regular
open scoped Classical InnerProductSpace CStarAlgebra
open SkewMonoidAlgebra ContinuousLinearMap
variable {G A H : Type*} [Group G] [CStarAlgebra A] [MulSemiringAction G A]
  [SMulCommClass G ℂ A] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable [StarAction G A]

variable (ρ : A →⋆ₐ[ℂ] Op H)

end BrownOzawa41.Regular
end

noncomputable section
namespace BrownOzawa41.Regular
open scoped Classical InnerProductSpace CStarAlgebra
open SkewMonoidAlgebra ContinuousLinearMap
variable {G A H : Type*} [Group G] [CStarAlgebra A] [MulSemiringAction G A]
  [SMulCommClass G ℂ A] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [StarAction G A]
variable (ρ : A →⋆ₐ[ℂ] Op H)

end BrownOzawa41.Regular
end

noncomputable section
namespace BrownOzawa41.Regular
open scoped Classical InnerProductSpace CStarAlgebra
open SkewMonoidAlgebra ContinuousLinearMap
variable {G A H : Type*} [Group G] [CStarAlgebra A] [MulSemiringAction G A]
  [SMulCommClass G ℂ A] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [StarAction G A]
variable (ρ : A →⋆ₐ[ℂ] Op H)
variable (hρ : Function.Injective ρ)

end BrownOzawa41.Regular
end

noncomputable section
namespace BrownOzawa41.Regular
open scoped Classical InnerProductSpace CStarAlgebra
open SkewMonoidAlgebra ContinuousLinearMap
variable {G A H : Type*} [Group G] [CStarAlgebra A] [MulSemiringAction G A]
  [SMulCommClass G ℂ A] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [StarAction G A]
variable (ρ : A →⋆ₐ[ℂ] Op H)
variable (hρ : Function.Injective ρ)

variable [PartialOrder A] [StarOrderedRing A]

end BrownOzawa41.Regular
end

noncomputable section
namespace BrownOzawa41.Regular
open scoped Classical InnerProductSpace CStarAlgebra
open SkewMonoidAlgebra ContinuousLinearMap
variable {G A H : Type*} [Group G] [CStarAlgebra A] [MulSemiringAction G A]
  [SMulCommClass G ℂ A] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [StarAction G A]
variable (ρ : A →⋆ₐ[ℂ] Op H)
variable (hρ : Function.Injective ρ)

variable [PartialOrder A] [StarOrderedRing A]

set_option maxHeartbeats 1500000

include hρ

end BrownOzawa41.Regular
end
end

open BrownOzawa41
open scoped CStarAlgebra
open CStarMatrix
variable {A B : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  {n : Type*} [Fintype n] [DecidableEq n]
open BrownOzawa41.MatrixTest
theorem solution (E : B →L[ℂ] A) (ι : A → B) (hs : ∀ a, ι (star a) = star (ι a))
    (he : ∀ b, E (star b) = star (E b)) (hp : ∀ b, 0 ≤ b → 0 ≤ E b)
    (hb : ∀ b a c, E (ι a * b * ι c) = a * E b * c)
    (M : CStarMatrix n n B) (hm : 0 ≤ M) : 0 ≤ M.map E := by
  apply test
  · have eq := (IsSelfAdjoint.of_nonneg hm).star_eq
    change star (M.map E) = M.map E
    ext i j
    rw [star_apply, map_apply, ← he, ← star_apply, eq, map_apply]
  intro Y hy
  apply vanish hy
  intro i
  rw [CStarMatrix.neg_apply, neg_nonpos]
  have hd := hp _ (diag (star_left_conjugate_nonneg hm (Y.map ι)) i)
  simpa only [mul_apply, star_apply, map_apply, Finset.sum_mul, map_sum, ← hs, hb] using hd
