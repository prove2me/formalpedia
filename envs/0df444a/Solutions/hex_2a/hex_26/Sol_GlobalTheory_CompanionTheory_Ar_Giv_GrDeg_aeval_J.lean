-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Giv.GrDeg.aeval_J
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T09:28:46.659843+00:00
-- url     : https://prove2.me/submissions/d355de40-3c30-4f8e-bbc5-485aa20d8cf8

import Mathlib
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_2f.hex_6d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_ExistsUniqueStatement
import Definitions.hex_b2.hex_42.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_GraphIdealFibreChartDegree
import Theorems.hex_02.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_Giv_GrDeg_unfib_fib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CompanionTheory.Ar.Giv.GrDeg.unfib_fib

set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv GlobalTheory.CompanionTheory.Ar.Giv.GrDeg
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {K₂ : Type} [Fintype K₂] {ι₂ : K₂ → Type} [∀ k, Fintype (ι₂ k)]
variable {P : Ideal (MRing ι)} {g : (Σ k, ι₂ k) → MRing ι}
namespace GlobalTheory.CompanionTheory.Ar.Giv.GrDeg
theorem _root_.solution (G : GenFibre inlV (graphIdeal P g)) (F : MRing (Sum.elim ι ι₂)) :
    aeval (xf G) (J G F) = aeval G.x' F := by
  have h : (aeval (xf G) : MvPolynomial (FV ι ι₂) G.Φ →ₐ[G.Φ] G.Φ').toRingHom.comp (J G) =
      (aeval G.x' : MRing (Sum.elim ι ι₂) →ₐ[ℤ] G.Φ').toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro n
      simp
    · rintro ⟨k | k, i⟩
      · have := G.compat ⟨k, i⟩
        simp only [inlV] at this
        simp [J, this]
      · simp [J, xf, fib, fb]
  exact congrArg (fun f => f F) h
end GlobalTheory.CompanionTheory.Ar.Giv.GrDeg
