-- Prove2me | solution 1 for GroundTheory.Automorphic.SchurOrthogonality.exists_apply_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T13:41:18.313183+00:00
-- url     : https://prove2.me/submissions/4ed3c736-6ffd-4a22-9c37-d571aba87257

import Mathlib
import Definitions.hex_f6.hex_23.Def_GroundTheory_AutomorphicForms_SmoothRepContragredient
import Definitions.hex_69.hex_7e.Def_GroundTheory_AutomorphicForms_SmoothRepSchur
import Definitions.hex_35.hex_7c.Def_GroundTheory_AutomorphicForms_HeckeAlgebra
import Definitions.hex_8f.hex_e4.Def_GroundTheory_AutomorphicForms_LocallyProfinite
import Definitions.hex_bc.hex_fb.Def_GroundTheory_AutomorphicForms_SchurOrthogonality
import Theorems.hex_cd.hex_ed.Thm_GroundTheory_Automorphic_HeckeAlgebra_mul_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.SchurOrthogonality
open MeasureTheory Topology Set Function ComplexConjugate
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {Z : Subgroup G} [Z.Normal] [MeasurableSpace (G ⧸ Z)] [BorelSpace (G ⧸ Z)]
  {ν : Measure (G ⧸ Z)}
  {V : Type*} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ G V}
namespace GroundTheory.Automorphic.SchurOrthogonality
theorem _root_.solution [π.IsIrreducible] {v : V} (hv : v ≠ 0) {φ₀ : Module.Dual ℂ V}
    (hφ : φ₀ ≠ 0) : ∃ g, φ₀ (π g v) ≠ 0 := by
  by_contra h
  push Not at h
  let S : Subrepresentation π := ⟨⨅ g, LinearMap.ker (φ₀ ∘ₗ π g), fun h x hx => by
    simp only [Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.coe_comp, comp_apply] at hx ⊢
    intro g
    rw [← Module.End.mul_apply, ← map_mul]
    exact hx _⟩
  have hvS : v ∈ S.toSubmodule := by
    simp only [S, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.coe_comp, comp_apply]
    exact h
  rcases IsSimpleOrder.eq_bot_or_eq_top S with hS | hS
  · apply hv
    rw [hS] at hvS
    exact (Submodule.mem_bot ℂ).1 hvS
  · apply hφ
    ext x
    have hx : x ∈ S.toSubmodule := by rw [hS]; exact Submodule.mem_top
    simp only [S, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.coe_comp, comp_apply] at hx
    simpa using hx 1
end GroundTheory.Automorphic.SchurOrthogonality
