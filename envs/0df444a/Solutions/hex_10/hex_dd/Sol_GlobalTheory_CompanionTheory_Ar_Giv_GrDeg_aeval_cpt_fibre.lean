-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Giv.GrDeg.aeval_cpt_fibre
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T10:30:04.616776+00:00
-- url     : https://prove2.me/submissions/7bfba198-ef2c-49ec-8c6a-8d88258bc846

import Mathlib
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_2f.hex_6d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_ExistsUniqueStatement
import Definitions.hex_b2.hex_42.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_GraphIdealFibreChartDegree
import Theorems.hex_2a.hex_26.Thm_GlobalTheory_CompanionTheory_Ar_Giv_GrDeg_aeval_J
import Theorems.hex_08.hex_89.Thm_GlobalTheory_CompanionTheory_Ar_Giv_GrDeg_clear_denoms
import Theorems.hex_19.hex_71.Thm_GlobalTheory_CompanionTheory_Ar_Giv_GrDeg_mem_fibre_iff
import Theorems.hex_7a.hex_7d.Thm_GlobalTheory_CompanionTheory_Ar_Giv_GrDeg_aeval_cpt_J

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv GlobalTheory.CompanionTheory.Ar.Giv.GrDeg
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {K₂ : Type} [Fintype K₂] {ι₂ : K₂ → Type} [∀ k, Fintype (ι₂ k)]
variable {P : Ideal (MRing ι)} {g : (Σ k, ι₂ k) → MRing ι}
namespace GlobalTheory.CompanionTheory.Ar.Giv.GrDeg
theorem _root_.solution (G : GenFibre inlV (graphIdeal P g))
    (hP : imageZ inlV (graphIdeal P g) = P) (T : K₂ → G.Φ)
    (f : MvPolynomial (FV ι ι₂) G.Φ) (hf : f ∈ fibreIdeal (Sum.inl : K → K ⊕ K₂) G) :
    aeval (cpt G T) f = 0 := by
  obtain ⟨d, F, n, e⟩ := clear_denoms G f
  have h1 : aeval G.x' F = 0 := by
    rw [← aeval_J, ← e, map_mul, (mem_fibre_iff G f).1 hf, mul_zero]
  have h2 : F ∈ graphIdeal P g := by
    rw [← G.genericFibre_ker_target, RingHom.mem_ker]
    exact h1
  have h3 : graphMap P g F = 0 := (RingHom.mem_ker).1 h2
  have h4 : aeval (cpt G T) (J G F) = 0 := by
    rw [aeval_cpt_J G hP, h3, map_zero]
  rw [← e, map_mul, aeval_C] at h4
  exact (mul_eq_zero.1 h4).resolve_left n
end GlobalTheory.CompanionTheory.Ar.Giv.GrDeg
