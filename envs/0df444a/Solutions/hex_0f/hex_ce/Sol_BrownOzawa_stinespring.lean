-- Prove2me | solution 1 for BrownOzawa.stinespring
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-14T22:14:17.136478+00:00
-- url     : https://prove2.me/submissions/0526c781-0c71-4dfe-a7f8-08abef8e03ec

import Definitions.hex_4a.hex_cc.Def_BrownOzawa_Stinespring
import Theorems.hex_83.hex_f4.Thm_BrownOzawa_dense_span_rep_V
import Mathlib

/-!
# Stinespring's dilation theorem (Brown–Ozawa, Theorem 1.5.3)

Let `A` be a unital C⋆-algebra, `H` a Hilbert space and `φ : A → 𝔹(H)` a completely positive map.
Then there are a Hilbert space `K`, a unital ⋆-representation `π : A → 𝔹(K)` and a bounded operator
`V : H → K` with `φ a = V† π(a) V` for every `a`. Moreover `‖V‖² = ‖φ 1‖`, and so
`‖φ a‖ ≤ ‖φ 1‖ ‖a‖`.

## Construction

The space `K` is built as in the GNS construction. Start from the free vector space
`PreStinespring φ := (A × H) →₀ ℂ` (in the book: the algebraic tensor product `A ⊙ H`) with the
semi-inner product determined by

  `⟪(a, ξ), (b, η)⟫ = ⟪ξ, φ (a⋆ b) η⟫`.

Complete positivity is exactly what makes this positive semidefinite. Its Hilbert space completion
(`UniformSpace.Completion` identifies null vectors) is `K`. The representation is left
multiplication `π(a) (b, η) = (a b, η)`, and `V ξ = (1, ξ)`.

Using the free vector space rather than `A ⊗ H` means the tensor relations only hold up to null
vectors, so additivity in `a` and `ξ` is proved after passing to the completion.
-/

open scoped ComplexOrder InnerProductSpace CStarAlgebra
open Complex ContinuousLinearMap UniformSpace Completion

noncomputable section

namespace BrownOzawa

universe u v

variable {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ### Complete positivity gives a positive kernel -/



variable (φ : A →CP (H →L[ℂ] H))



/-! ### The pre-Hilbert space -/








namespace PreStinespring





variable {φ}
























end PreStinespring

/-! ### The Hilbert space and the operators -/



namespace PreStinespring

variable {φ}











/-! #### The map `V` -/







/-! #### Left multiplication -/































end PreStinespring

open PreStinespring

end BrownOzawa
end

/-!
# Stinespring's dilation theorem (Brown–Ozawa, Theorem 1.5.3)

Let `A` be a unital C⋆-algebra, `H` a Hilbert space and `φ : A → 𝔹(H)` a completely positive map.
Then there are a Hilbert space `K`, a unital ⋆-representation `π : A → 𝔹(K)` and a bounded operator
`V : H → K` with `φ a = V† π(a) V` for every `a`. Moreover `‖V‖² = ‖φ 1‖`, and so
`‖φ a‖ ≤ ‖φ 1‖ ‖a‖`.

## Construction

The space `K` is built as in the GNS construction. Start from the free vector space
`PreStinespring φ := (A × H) →₀ ℂ` (in the book: the algebraic tensor product `A ⊙ H`) with the
semi-inner product determined by

  `⟪(a, ξ), (b, η)⟫ = ⟪ξ, φ (a⋆ b) η⟫`.

Complete positivity is exactly what makes this positive semidefinite. Its Hilbert space completion
(`UniformSpace.Completion` identifies null vectors) is `K`. The representation is left
multiplication `π(a) (b, η) = (a b, η)`, and `V ξ = (1, ξ)`.

Using the free vector space rather than `A ⊗ H` means the tensor relations only hold up to null
vectors, so additivity in `a` and `ξ` is proved after passing to the completion.
-/

open scoped ComplexOrder InnerProductSpace CStarAlgebra
open Complex ContinuousLinearMap UniformSpace Completion

noncomputable section

section
open BrownOzawa

universe u v

variable {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ### Complete positivity gives a positive kernel -/

variable (φ : A →CP (H →L[ℂ] H))

/-! ### The pre-Hilbert space -/

section
open BrownOzawa.PreStinespring

variable {φ}

end

/-! ### The Hilbert space and the operators -/

section
open BrownOzawa.PreStinespring

variable {φ}

/-! #### The map `V` -/

/-! #### Left multiplication -/

end

open PreStinespring
theorem solution :
    ∃ (K : Type (max u v)) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K)
      (_ : CompleteSpace K) (π : A →⋆ₐ[ℂ] (K →L[ℂ] K)) (V : H →L[ℂ] K),
      (∀ a, φ a = adjoint V ∘L π a ∘L V) ∧ ‖V‖ ^ 2 = ‖φ 1‖ ∧
      Dense (Submodule.span ℂ (Set.range fun p : A × H => π p.1 (V p.2)) : Set K) :=
  ⟨Stinespring φ, inferInstance, inferInstance, inferInstance, stinespringRep φ, stinespringV φ,
    map_eq_adjoint_comp φ, norm_stinespringV_sq φ, dense_span_rep_V φ⟩
