-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Giv.GrDeg.graph_generic_fibre_ptDeg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:45:14.061867+00:00
-- url     : https://prove2.me/submissions/f597093c-1330-4932-a6da-51ec52684651

import Mathlib
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_2f.hex_6d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_ExistsUniqueStatement
import Definitions.hex_b2.hex_42.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_GraphIdealFibreChartDegree
import Theorems.hex_02.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_Giv_GrDeg_unfib_fib
import Theorems.hex_f3.hex_e2.Thm_GlobalTheory_CompanionTheory_Ar_Giv_GrDeg_chartIdeal_eq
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
theorem _root_.solution :
    ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (K₂ : Type) [Fintype K₂]
      (ι₂ : K₂ → Type) [∀ k, Fintype (ι₂ k)] (P : Ideal (MRing ι)) (g : (Σ k, ι₂ k) → MRing ι),
      P.IsPrime → (∀ k₂, ∃ j, g ⟨k₂, j⟩ ∉ P) → imageZ inlV (graphIdeal P g) = P →
      ∀ (G : GenFibre inlV (graphIdeal P g))
        (i : ∀ k, fibreIdx (Sum.elim ι ι₂) (Sum.inl : K → K ⊕ K₂) k),
        IsChart (fibreIdeal Sum.inl G) i → ptDeg (fibreIdeal Sum.inl G) i = 1 := by
  intro K _ ι _ K₂ _ ι₂ _ P g _ hg hP G i hi
  rw [ptDeg, chartIdeal_eq G hg hP i hi]
  have hs : Function.Surjective (aeval (cpt G fun k => (av G ⟨k, i (fb k)⟩)⁻¹) :
      MvPolynomial (FV ι ι₂) G.Φ →ₐ[G.Φ] G.Φ) := fun a => ⟨C a, by simp⟩
  rw [(Ideal.quotientKerAlgEquivOfSurjective hs).toLinearEquiv.finrank_eq]
  exact Module.finrank_self G.Φ
end GlobalTheory.CompanionTheory.Ar.Giv.GrDeg
