-- Prove2me | solution 1 for BrownOzawa337.commuting
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:33:44.427903+00:00
-- url     : https://prove2.me/submissions/9cad5c03-af6b-405f-b7d9-120c7d1b029a

import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.Topology.UniformSpace.UniformEmbedding
import Definitions.hex_a9.hex_8f.Def_BrownOzawa_BrownOzawa337
import Theorems.hex_38.hex_af.Thm_BrownOzawa337_universal

universe u

section
noncomputable section
namespace BrownOzawa337
open scoped TensorProduct CStarAlgebra
open Topology

variable {A B D C : Type u} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
  [NonUnitalCStarAlgebra D] [NonUnitalCStarAlgebra C]

variable {j : A ⊗[ℂ] B →⋆ₙₐ[ℂ] D} (h : IsMaxCompletion j)
include h

omit h in
/-- Commuting ranges give a multiplicative, star-preserving tensor map. -/
def productMap (α : A →⋆ₙₐ[ℂ] C) (β : B →⋆ₙₐ[ℂ] C)
    (hc : ∀ a b, Commute (α a) (β b)) : A ⊗[ℂ] B →⋆ₙₐ[ℂ] C :=
  let L : A ⊗[ℂ] B →ₗ[ℂ] C := TensorProduct.lift
    { toFun := fun a => (LinearMap.mul ℂ C (α a)).comp (β : B →ₗ[ℂ] C)
      map_add' := by intros; ext; simp
      map_smul' := by intros; ext; simp }
  have pure (a : A) (b : B) : L (a ⊗ₜ[ℂ] b) = α a * β b := rfl
  { toFun := L
    map_zero' := map_zero L
    map_add' := map_add L
    map_smul' := map_smul L
    map_star' := by
      intro x
      induction x using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [star_add, map_add, hx, hy]
      | tmul a b =>
        rw [TensorProduct.star_tmul, pure, pure, star_mul, ← map_star, ← map_star]
        exact (hc _ _).eq
    map_mul' := by
      intro x y
      induction x using TensorProduct.induction_on with
      | zero => simp
      | add x z hx hz => simp only [add_mul, map_add, hx, hz]
      | tmul a b =>
        induction y using TensorProduct.induction_on with
        | zero => simp
        | add y z hy hz => simp only [mul_add, map_add, hy, hz]
        | tmul c d =>
          rw [Algebra.TensorProduct.tmul_mul_tmul, pure, pure, pure, map_mul, map_mul,
            mul_assoc, ← mul_assoc (α c), (hc c b).eq, mul_assoc, mul_assoc] }

end BrownOzawa337
end

open BrownOzawa337
open scoped TensorProduct CStarAlgebra
open Topology
variable {A B D C : Type u} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
  [NonUnitalCStarAlgebra D] [NonUnitalCStarAlgebra C]
variable {j : A ⊗[ℂ] B →⋆ₙₐ[ℂ] D} (h : IsMaxCompletion j)
include h
theorem solution (α : A →⋆ₙₐ[ℂ] C) (β : B →⋆ₙₐ[ℂ] C)
    (hc : ∀ a b, Commute (α a) (β b)) :
    ∃! ψ : D →⋆ₙₐ[ℂ] C, ∀ a b, ψ (j (a ⊗ₜ[ℂ] b)) = α a * β b := by
  obtain ⟨ψ, he, hu⟩ := universal h (productMap α β hc)
  refine ⟨ψ, fun a b => he _, fun ρ hr => hu ρ ?_⟩
  intro x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => exact hr a b
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]
