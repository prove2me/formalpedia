-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Giv.i2comp_mem_graphIdeal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T00:16:56.666956+00:00
-- url     : https://prove2.me/submissions/97959324-4fe6-4deb-8f2d-cf47d52c1790

import Mathlib
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_2f.hex_6d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_ExistsUniqueStatement
import Definitions.hex_f3.hex_bf.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_EqSumMultihomogeneousComponents
import Definitions.hex_ce.hex_8f.Def_GroundTheory_HeightsAndTheta_Heights_SemipositiveHeights_FibreDimB
import Definitions.hex_d9.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_GraphIdealArithmeticVarietyImage
import Theorems.hex_86.hex_94.Thm_GlobalTheory_CompanionTheory_Ar_Giv_mem_graphIdeal_iff
import Theorems.hex_45.hex_53.Thm_GlobalTheory_CompanionTheory_Ar_Giv_coeff_graphLift_i2comp
import Theorems.hex_d1.hex_87.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_i2comp_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4 ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {K₂ : Type} [Fintype K₂] {ι₂ : K₂ → Type} [∀ k, Fintype (ι₂ k)]
namespace GlobalTheory.CompanionTheory.Ar.Giv
theorem _root_.solution {P : Ideal (MRing ι)} (hP : IsMultiHomogIdeal P)
    {g : (Σ k, ι₂ k) → MRing ι} {δ : K₂ → K → ℕ} (hg : ∀ q, IsMultiHomog (g q) (δ q.1))
    (c : K ⊕ K₂ → ℕ) {F : MRing (Sum.elim ι ι₂)} (hF : F ∈ graphIdeal P g) :
    i2comp c F ∈ graphIdeal P g := by
  classical
  rw [mem_graphIdeal_iff] at hF ⊢
  intro b
  rw [coeff_graphLift_i2comp hg]
  split_ifs
  · exact i2comp_mem hP _ (hF b)
  · exact zero_mem _
end GlobalTheory.CompanionTheory.Ar.Giv
