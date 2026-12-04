-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RgFl.proj_comm_of_star_closed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T18:05:04.437058+00:00
-- url     : https://prove2.me/submissions/3dbec9c8-ce61-475d-aad6-8ee63d557fab

import Mathlib
import Definitions.hex_d3.hex_bd.Def_CompanionTheory_RealGroups_UnitaryAdmissibility_ArchimedeanUnitaryDual_StDefinite
import Definitions.hex_b4.hex_d3.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AdmissibleSmoothVectors_FinOfPI
import Definitions.hex_95.hex_7d.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_StandardPolynomialVanishesOnBicommutant
import Definitions.hex_5c.hex_4e.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_BicommutantRestrictionPrime
import Definitions.hex_68.hex_b7.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_NoOrthogonalIdempotents
import Definitions.hex_6e.hex_11.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_ExistsMinimalOfOrthogonalBound
import Definitions.hex_74.hex_6f.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_SchurOnMinimalSubspace
import Definitions.hex_90.hex_74.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_StarProjectionCommute
import Definitions.hex_ee.hex_aa.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_FactorizationStatement
import Theorems.hex_d4.hex_f0.Thm_CompanionTheory_LimBd_URep_UnitaryRep_IsEquivalent_symm
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CompanionTheory.D.gk.admitted (stdPoly)
open CompanionTheory.Rg.Fl GlobalTheory.AutomorphicL2Unitary
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgFl
namespace GlobalTheory.CompanionTheory.RgFl
theorem _root_.solution {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {N : Set (H →L[ℂ] H)} (hN : ∀ T ∈ N, star T ∈ N) (S : Submodule ℂ H) [S.HasOrthogonalProjection]
    (hS : ∀ T ∈ N, ∀ v ∈ S, T v ∈ S) (T : H →L[ℂ] H) (hT : T ∈ N) :
    T * S.starProjection = S.starProjection * T := by
  ext v
  have hperp : ∀ u, u ∈ Sᗮ → T u ∈ Sᗮ := by
    intro u hu
    rw [Submodule.mem_orthogonal] at hu ⊢
    intro w hw
    have h1 : ⟪w, T u⟫_ℂ = ⟪star T w, u⟫_ℂ := by
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
    rw [h1]
    exact hu _ (hS _ (hN T hT) _ hw)
  show T (S.starProjection v) = S.starProjection (T v)
  symm
  apply Submodule.eq_starProjection_of_mem_orthogonal (hS T hT _ (S.starProjection_apply_mem v))
  rw [← map_sub]
  exact hperp _ (S.sub_starProjection_mem_orthogonal v)
end GlobalTheory.CompanionTheory.RgFl
