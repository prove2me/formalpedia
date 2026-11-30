-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Giv.graphPt_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T12:21:28.716914+00:00
-- url     : https://prove2.me/submissions/997b526a-0ac4-4472-9fbd-fb48ece23783

import Mathlib
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_2f.hex_6d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_ExistsUniqueStatement
import Definitions.hex_f3.hex_bf.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_EqSumMultihomogeneousComponents
import Definitions.hex_ce.hex_8f.Def_GroundTheory_HeightsAndTheta_Heights_SemipositiveHeights_FibreDimB
import Definitions.hex_d9.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_GraphIdealArithmeticVarietyImage
import Theorems.hex_05.hex_f3.Thm_GlobalTheory_CompanionTheory_Ar_Giv_graphPt_closure
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508



set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4 ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {K₂ : Type} [Fintype K₂] {ι₂ : K₂ → Type} [∀ k, Fintype (ι₂ k)]
variable (P : Ideal (MRing ι)) [P.IsPrime] (g : (Σ k, ι₂ k) → MRing ι)
  (L : Type) [Field L] [Algebra (MvPolynomial K₂ (MRing ι ⧸ P)) L]
  [IsFractionRing (MvPolynomial K₂ (MRing ι ⧸ P)) L]
namespace GlobalTheory.CompanionTheory.Ar.Giv
theorem _root_.solution (hne : ∀ k₂, ∃ j, g ⟨k₂, j⟩ ∉ P) (z : L) :
    ∃ f f' : MRing (Sum.elim ι ι₂), z = aeval (graphPt P g L) f / aeval (graphPt P g L) f' := by
  obtain ⟨u, hu, v, hv, rfl⟩ := Subfield.mem_closure_iff.1 (graphPt_closure P g L hne z)
  have hle : Subring.closure (Set.range (graphPt P g L)) ≤
      (aeval (graphPt P g L) : MRing (Sum.elim ι ι₂) →ₐ[ℤ] L).toRingHom.range :=
    Subring.closure_le.2 (by
      rintro _ ⟨p, rfl⟩
      exact ⟨X p, by simp⟩)
  obtain ⟨f, rfl⟩ := hle hu
  obtain ⟨f', rfl⟩ := hle hv
  exact ⟨f, f', rfl⟩
end GlobalTheory.CompanionTheory.Ar.Giv
