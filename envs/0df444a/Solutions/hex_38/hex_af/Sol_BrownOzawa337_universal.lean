-- Prove2me | solution 1 for BrownOzawa337.universal
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:33:12.222152+00:00
-- url     : https://prove2.me/submissions/c73793ec-39d8-4e2f-9e79-15e4a7485276

import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.Topology.UniformSpace.UniformEmbedding
import Definitions.hex_a9.hex_8f.Def_BrownOzawa_BrownOzawa337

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

theorem contractive (π : A ⊗[ℂ] B →⋆ₙₐ[ℂ] C) (x : A ⊗[ℂ] B) :
    ‖π x‖ ≤ ‖j x‖ :=
  (h.norm_lub x).1 ⟨C, inferInstance, π, rfl⟩

/-- Pull back the distance along j to extend π as a continuous function. -/
private theorem extend_fn (π : A ⊗[ℂ] B →⋆ₙₐ[ℂ] C) :
    ∃ f : D → C, Continuous f ∧ ∀ x, f (j x) = π x := by
  let : PseudoMetricSpace (A ⊗[ℂ] B) := PseudoMetricSpace.induced j inferInstance
  have hi : IsUniformInducing j := ⟨rfl⟩
  have hu : UniformContinuous π := by
    apply Metric.uniformContinuous_iff.mpr
    intro ε he
    refine ⟨ε, he, fun x y hxy => ?_⟩
    change dist (j x) (j y) < ε at hxy
    rw [dist_eq_norm, ← map_sub] at hxy ⊢
    exact (contractive h π _).trans_lt hxy
  exact ⟨(hi.isDenseInducing h.dense).extend π,
    (uniformContinuous_uniformly_extend hi h.dense hu).continuous,
    (hi.isDenseInducing h.dense).extend_eq hu.continuous⟩

end BrownOzawa337
end

open BrownOzawa337
open scoped TensorProduct CStarAlgebra
open Topology
variable {A B D C : Type u} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
  [NonUnitalCStarAlgebra D] [NonUnitalCStarAlgebra C]
variable {j : A ⊗[ℂ] B →⋆ₙₐ[ℂ] D} (h : IsMaxCompletion j)
include h
theorem solution (π : A ⊗[ℂ] B →⋆ₙₐ[ℂ] C) :
    ∃! ψ : D →⋆ₙₐ[ℂ] C, ∀ x, ψ (j x) = π x := by
  obtain ⟨f, hf, he⟩ := extend_fn h π
  let ψ : D →⋆ₙₐ[ℂ] C := {
    toFun := f
    map_zero' := by simpa using he 0
    map_add' := h.dense.induction_on₂
      (isClosed_eq (hf.comp (continuous_fst.add continuous_snd))
        ((hf.comp continuous_fst).add (hf.comp continuous_snd)))
      (fun x y => by change f (j x + j y) = f (j x) + f (j y); rw [← map_add, he, he, he, map_add])
    map_mul' := h.dense.induction_on₂
      (isClosed_eq (hf.comp (continuous_fst.mul continuous_snd))
        ((hf.comp continuous_fst).mul (hf.comp continuous_snd)))
      (fun x y => by rw [← map_mul, he, he, he, map_mul])
    map_smul' := fun c a => h.dense.induction_on a
      (isClosed_eq (hf.comp (continuous_const.smul continuous_id)) (continuous_const.smul hf))
      (fun x => by change f (c • j x) = c • f (j x); rw [← map_smul, he, he, map_smul])
    map_star' := fun a => h.dense.induction_on a
      (isClosed_eq (hf.comp continuous_id.star) hf.star)
      (fun x => by rw [← map_star, he, he, map_star]) }
  refine ⟨ψ, he, fun ρ hr => ?_⟩
  exact DFunLike.coe_injective (h.dense.equalizer (map_continuous ρ) (map_continuous ψ)
    (funext fun x => (hr x).trans (he x).symm))
