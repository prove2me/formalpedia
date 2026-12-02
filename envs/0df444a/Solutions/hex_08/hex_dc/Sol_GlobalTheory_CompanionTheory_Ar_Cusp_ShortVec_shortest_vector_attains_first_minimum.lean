-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.ShortVec.shortest_vector_attains_first_minimum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T18:24:15.228533+00:00
-- url     : https://prove2.me/submissions/ce39909d-b325-42d3-ac67-0fc7a125682e

import Mathlib
import Definitions.hex_ff.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_GroupDict
import Definitions.hex_88.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsSheetCover
import Definitions.hex_98.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_StatementsProved
import Definitions.hex_eb.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_CountingLowerBound_Assembly
import Definitions.hex_7b.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RiemannLatticeEigenProjectionStatement
import Definitions.hex_88.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsotropicEigencomponentConjugateFormStatement
import Definitions.hex_97.hex_06.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FirstMinimumAttainedWithBounds
import Theorems.hex_0c.hex_82.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_ShortVec_exists_shortest
import Theorems.hex_19.hex_d1.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_ShortVec_sqrt_normSq
import Theorems.hex_29.hex_45.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_ShortVec_finite_ball
import Theorems.hex_d3.hex_f0.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_ShortVec_per_injective
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_79.hex_78.Thm_GroundTheory_Automorphic_IsCongr_symm
import Theorems.hex_e4.hex_42.Thm_GroundTheory_Automorphic_SqNorm_symm
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix MeasureTheory Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GroundTheory.Heights₂.Heights.FiniteCovolume
open scoped ENNReal InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.ShortVec
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {g : ℕ} {Λ : Type} [AddCommGroup Λ] [Module (𝓞 E) Λ]
namespace GlobalTheory.CompanionTheory.Ar.Cusp.ShortVec
theorem _root_.solution (R : RiemLat E g Λ) {v₀ : Λ} (hv₀ : v₀ ≠ 0) :
    0 < R.lam1 ∧ ∃ x, x ≠ 0 ∧ ‖per R x‖ = R.lam1 := by
  obtain ⟨x₀, hx₀, hmin⟩ := exists_shortest (per R) hv₀ (finite_ball R)
  have hl : IsLeast {x | ∃ v : Λ, v ≠ 0 ∧ x = Real.sqrt (R.normSq v)} ‖per R x₀‖ := by
    refine ⟨⟨x₀, hx₀, (sqrt_normSq R x₀).symm⟩, ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    rw [sqrt_normSq]
    exact hmin v hv
  have he : R.lam1 = ‖per R x₀‖ := hl.csInf_eq
  rw [he]
  refine ⟨norm_pos_iff.mpr fun h => hx₀ (per_injective R ?_), x₀, hx₀, rfl⟩
  rw [h, map_zero]
end GlobalTheory.CompanionTheory.Ar.Cusp.ShortVec
