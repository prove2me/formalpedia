-- Prove2me | solution 1 for BrownOzawa.IsNuclearMap.comp_left
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T07:59:34.135723+00:00
-- url     : https://prove2.me/submissions/b007400b-bb8c-4750-a7c6-fba4270b2347

import Definitions.hex_1b.hex_c7.Def_BrownOzawa_Nuclear
import Definitions.hex_e5.hex_c1.Def_BrownOzawa_Choi
import Mathlib

/-!
# Nuclear maps and nuclear C⋆-algebras (Brown–Ozawa, Chapter 2)

A map `θ : A → B` between C⋆-algebras is *nuclear* if it is a point-norm limit of maps that
factor as `ψ ∘ φ` through a matrix algebra, with `φ : A → Mₖ(ℂ)` and `ψ : Mₖ(ℂ) → B` completely
positive contractions. `A` is *nuclear* if `id_A` is nuclear (the completely positive
approximation property). Point-norm convergence of a net is phrased here with finite sets: for
every finite `F ⊆ A` and `ε > 0` there is a factorization with `‖ψ(φ(a)) - θ(a)‖ < ε` on `F`.

* `IsNuclearMap.comp_left`, `IsNuclearMap.comp_right`: composing a nuclear map with a completely
  positive contraction on either side gives a nuclear map;
* `IsNuclearMap.of_approx`: nuclear maps are closed under point-norm limits;
* `isNuclear_matrix`: matrix algebras are nuclear;
* `isNuclear_continuousMap`: `C(X)` is nuclear for every compact Hausdorff space `X`
  (commutative C⋆-algebras are nuclear, Brown–Ozawa Proposition 2.4.2, unital case).

The proof of the last one is the classical one. Given `f₁, …, fₙ ∈ C(X)` and `ε > 0`, cover `X` by
finitely many open sets `Uⱼ ∋ xⱼ` on which every `fᵢ` varies by less than `ε/2` and take a
partition of unity `(ρⱼ)` subordinate to it. Then `φ(f) = diag(f(x₁), …, f(xₖ))` is a
⋆-homomorphism, `ψ(T) = ∑ⱼ Tⱼⱼ ρⱼ` is completely positive because its Choi matrix `diag(ρⱼ)` is
positive, and `ψ(φ(f)) = ∑ⱼ f(xⱼ) ρⱼ` is within `ε/2` of `f`.
-/

open scoped ComplexOrder CStarAlgebra

noncomputable section

namespace BrownOzawa

section

variable {A B C : Type*}
  [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [NonUnitalCStarAlgebra C] [PartialOrder C] [StarOrderedRing C]



@[simp] lemma cpComp_apply (ψ : B →CP C) (φ : A →CP B) (a : A) : cpComp ψ φ a = ψ (φ a) := rfl

end
end BrownOzawa
end

/-!
# Nuclear maps and nuclear C⋆-algebras (Brown–Ozawa, Chapter 2)

A map `θ : A → B` between C⋆-algebras is *nuclear* if it is a point-norm limit of maps that
factor as `ψ ∘ φ` through a matrix algebra, with `φ : A → Mₖ(ℂ)` and `ψ : Mₖ(ℂ) → B` completely
positive contractions. `A` is *nuclear* if `id_A` is nuclear (the completely positive
approximation property). Point-norm convergence of a net is phrased here with finite sets: for
every finite `F ⊆ A` and `ε > 0` there is a factorization with `‖ψ(φ(a)) - θ(a)‖ < ε` on `F`.

* `IsNuclearMap.comp_left`, `IsNuclearMap.comp_right`: composing a nuclear map with a completely
  positive contraction on either side gives a nuclear map;
* `IsNuclearMap.of_approx`: nuclear maps are closed under point-norm limits;
* `isNuclear_matrix`: matrix algebras are nuclear;
* `isNuclear_continuousMap`: `C(X)` is nuclear for every compact Hausdorff space `X`
  (commutative C⋆-algebras are nuclear, Brown–Ozawa Proposition 2.4.2, unital case).

The proof of the last one is the classical one. Given `f₁, …, fₙ ∈ C(X)` and `ε > 0`, cover `X` by
finitely many open sets `Uⱼ ∋ xⱼ` on which every `fᵢ` varies by less than `ε/2` and take a
partition of unity `(ρⱼ)` subordinate to it. Then `φ(f) = diag(f(x₁), …, f(xₖ))` is a
⋆-homomorphism, `ψ(T) = ∑ⱼ Tⱼⱼ ρⱼ` is completely positive because its Choi matrix `diag(ρⱼ)` is
positive, and `ψ(φ(f)) = ∑ⱼ f(xⱼ) ρⱼ` is within `ε/2` of `f`.
-/

open scoped ComplexOrder CStarAlgebra

noncomputable section

section
open BrownOzawa

section

variable {A B C : Type*}
  [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [NonUnitalCStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
theorem solution {θ : A → B} (hθ : IsNuclearMap θ) (γ : B →CP C)
    (hγ : ∀ b, ‖γ b‖ ≤ ‖b‖) : IsNuclearMap (γ ∘ θ) := by
  intro F ε hε
  obtain ⟨k, φ, ψ, hφ, hψ, happ⟩ := hθ F ε hε
  refine ⟨k, φ, cpComp γ ψ, hφ, fun x => (hγ _).trans (hψ x), fun a ha => ?_⟩
  calc ‖cpComp γ ψ (φ a) - (γ ∘ θ) a‖ = ‖γ (ψ (φ a) - θ a)‖ := by simp [cpComp_apply, map_sub]
    _ ≤ ‖ψ (φ a) - θ a‖ := hγ _
    _ < ε := happ a ha
