-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.finite_of_exact_noetherian
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:35:09.747474+00:00
-- url     : https://prove2.me/submissions/3c4575fd-5e2e-4285-9e14-3ec5715f7630

import Mathlib
import Definitions.hex_42.hex_28.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_GlobalGen
import Definitions.hex_8d.hex_b6.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_PSpaceFinite
import Definitions.hex_06.hex_c4.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_ModulesAbExact
import Definitions.hex_8c.hex_1a.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_SheafH
import Definitions.hex_ef.hex_8e.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CechNaturality_CechFunctor
import Definitions.hex_9b.hex_13.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_SerrePAux

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits MonoidalCategory
  MvPolynomial
universe w' u
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section
namespace GroundTheory.Arith.SchemeCoh
theorem _root_.solution {R M₁ M₂ M₃ : Type*} [CommRing R] [IsNoetherianRing R]
    [AddCommGroup M₁] [AddCommGroup M₂] [AddCommGroup M₃] [Module R M₁] [Module R M₂] [Module R M₃]
    [Module.Finite R M₁] [Module.Finite R M₃] (f : M₁ →ₗ[R] M₂) (g : M₂ →ₗ[R] M₃)
    (hfg : ∀ y, g y = 0 → ∃ x, f x = y) : Module.Finite R M₂ := by
  have hker : LinearMap.ker g ≤ LinearMap.range f := fun y hy => hfg y hy
  have hN3 : IsNoetherian R M₃ := isNoetherian_of_isNoetherianRing_of_finite R M₃
  have hrg : (LinearMap.range g).FG := IsNoetherian.noetherian _
  have hrf : (LinearMap.range f).FG := by
    rw [LinearMap.range_eq_map]; exact Module.Finite.fg_top.map f
  have hN : IsNoetherian R (LinearMap.range f) := isNoetherian_of_fg_of_noetherian _ hrf
  have hkf : (LinearMap.ker g).FG := by
    have h0 : ((LinearMap.ker g).comap (LinearMap.range f).subtype).FG := IsNoetherian.noetherian _
    have h := h0.map (LinearMap.range f).subtype
    rwa [Submodule.map_comap_eq, Submodule.range_subtype, inf_eq_right.mpr hker] at h
  refine ⟨Submodule.fg_of_fg_map_of_fg_inf_ker g ?_ ?_⟩
  · rw [Submodule.map_top]; exact hrg
  · rw [top_inf_eq]; exact hkf
end GroundTheory.Arith.SchemeCoh
