-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Giv.graphPt_closure
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T12:06:59.076052+00:00
-- url     : https://prove2.me/submissions/33675936-ba15-4076-83a5-2111315cf916

import Mathlib
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_2f.hex_6d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_ExistsUniqueStatement
import Definitions.hex_f3.hex_bf.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_EqSumMultihomogeneousComponents
import Definitions.hex_ce.hex_8f.Def_GroundTheory_HeightsAndTheta_Heights_SemipositiveHeights_FibreDimB
import Definitions.hex_d9.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_GraphIdealArithmeticVarietyImage
import Theorems.hex_87.hex_60.Thm_GlobalTheory_CompanionTheory_Ar_Giv_graphMap_rename_inlV
import Theorems.hex_a1.hex_e9.Thm_GlobalTheory_CompanionTheory_Ar_Giv_graphMap_X_inr
import Theorems.hex_07.hex_18.Thm_GlobalTheory_CompanionTheory_Ar_Giv_aeval_graphPt
import Theorems.hex_b2.hex_8a.Thm_P2M_GroundTheory_Heights__Heights_ForSecondHalf_FibreDimB_aeval_mem_closure_f2d722505b4a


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
variable (P : Ideal (MRing ι)) [P.IsPrime] (g : (Σ k, ι₂ k) → MRing ι)
  (L : Type) [Field L] [Algebra (MvPolynomial K₂ (MRing ι ⧸ P)) L]
  [IsFractionRing (MvPolynomial K₂ (MRing ι ⧸ P)) L]
namespace GlobalTheory.CompanionTheory.Ar.Giv
theorem _root_.solution (hne : ∀ k₂, ∃ j, g ⟨k₂, j⟩ ∉ P) (z : L) :
    z ∈ Subfield.closure (Set.range (graphPt P g L)) := by
  have hval : ∀ F : MRing (Sum.elim ι ι₂),
      algebraMap (MvPolynomial K₂ (MRing ι ⧸ P)) L (graphMap P g F) ∈
        Subfield.closure (Set.range (graphPt P g L)) := fun F => by
    rw [← aeval_graphPt]
    exact GroundTheory.Heights₂.Heights.ForSecondHalf.FibreDimB.aeval_mem_closure _ F
  have hC : ∀ a : MRing ι ⧸ P, algebraMap (MvPolynomial K₂ (MRing ι ⧸ P)) L (C a) ∈
      Subfield.closure (Set.range (graphPt P g L)) := fun a => by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [← graphMap_rename_inlV P g f]
    exact hval _
  have hT : ∀ k, algebraMap (MvPolynomial K₂ (MRing ι ⧸ P)) L (X k) ∈
      Subfield.closure (Set.range (graphPt P g L)) := fun k => by
    obtain ⟨j, hj⟩ := hne k
    have h0 : algebraMap (MvPolynomial K₂ (MRing ι ⧸ P)) L
        (C (Ideal.Quotient.mk P (g ⟨k, j⟩))) ≠ 0 := by
      rw [Ne, map_eq_zero_iff _ (IsFractionRing.injective (MvPolynomial K₂ (MRing ι ⧸ P)) L),
        map_eq_zero_iff C (C_injective _ _), Ideal.Quotient.eq_zero_iff_mem]
      exact hj
    have e : algebraMap (MvPolynomial K₂ (MRing ι ⧸ P)) L (X k) =
        algebraMap (MvPolynomial K₂ (MRing ι ⧸ P)) L (graphMap P g (X ⟨.inr k, j⟩)) /
          algebraMap (MvPolynomial K₂ (MRing ι ⧸ P)) L (C (Ideal.Quotient.mk P (g ⟨k, j⟩))) := by
      rw [graphMap_X_inr, map_mul, mul_div_cancel_left₀ _ h0]
    rw [e]
    exact div_mem (hval _) (hC _)
  have hB : ∀ b : MvPolynomial K₂ (MRing ι ⧸ P),
      algebraMap (MvPolynomial K₂ (MRing ι ⧸ P)) L b ∈
        Subfield.closure (Set.range (graphPt P g L)) := fun b => by
    induction b using MvPolynomial.induction_on with
    | C a => exact hC a
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p k hp => rw [map_mul]; exact mul_mem hp (hT k)
  obtain ⟨x, y, _, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial K₂ (MRing ι ⧸ P)) z
  exact div_mem (hB x) (hB y)
end GlobalTheory.CompanionTheory.Ar.Giv
