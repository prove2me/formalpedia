-- Prove2me | solution 1 for GlobalTheory.ZH.TorusVal.normIs_psi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T06:54:36.537009+00:00
-- url     : https://prove2.me/submissions/36f58022-0d16-46b2-b86b-1c9d9d4c5389

import Mathlib
import Definitions.hex_16.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_BaseFacts
import Definitions.hex_3c.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsAffineSplitTorusLeft
import Definitions.hex_08.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CompanionTheory
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_2b.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ExistsLevelPoint
import Definitions.hex_ef.hex_78.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExistsRosatiGen
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_5d.hex_4a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ToStkAInjective
import Definitions.hex_45.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ValuationsTorusExtensionPoints
import Theorems.hex_fc.hex_05.Thm_GlobalTheory_ZH_TorusVal_normIs_val
import Theorems.hex_32.hex_b2.Thm_GlobalTheory_ZH_TorusVal_tf_hom
import Theorems.hex_89.hex_95.Thm_GlobalTheory_ZH_TorusVal_top_le_of_j
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ZH Classical
attribute [local instance] SplitExt.free SplitExt.finite MvPolynomial.gradedAlgebra
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.TorusVal
open GlobalTheory.ZH.GeoModel ReciprocityTheory.ChartRestriction.G.DVR
variable {p : ℕ} [Fact p.Prime]
variable {z : Sp (PadicAlgCl p)}
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {S : ThetaSys o Ω}
  {ρ : S.Real} {y₀ : S.R →+* PadicAlgCl p} {u : ρ.UTest p y₀}
namespace GlobalTheory.ZH.TorusVal
theorem _root_.solution (l : u.Lab) {J} (hJ : u.IntGood J) (χ : u.D.toPre.X) :
    NormIs z (val (u.D.toPre.psi χ) (jFK (R := u.V) (PadicAlgCl p)) z J) (Real.exp (-l.q χ)) := by
  let j : PUnit → u.D.toPre.P.L.ι := fun _ => J (gPt p ≫ spMap u.j ≫ (u.D.toPre.c χ).left)
  have h1 : ⊤ ≤ (u.D.toPre.c χ).left ⁻¹ᵁ u.D.toPre.P.L.U (j PUnit.unit) :=
    top_le_of_j _ (hJ (spMap u.j ≫ (u.D.toPre.c χ).left) (by
      rw [Category.assoc, Over.w]; exact Category.comp_id _))
  have h2 : ⊤ ≤ (𝟙 (Sp (FractionRing u.V))) ⁻¹ᵁ LB.wchart u.D.toPre.P.L (fun _ : PUnit => ptK (u.D.toPre.c χ)) j :=
    fun w _ => Set.mem_iInter.2 fun k => by
      rw [QForm.ptK_eq]; exact h1 (x := jK u.V w) trivial
  have e := normIs_val (z := z) (u.D.toPre.psi χ) (jFK (R := u.V) (PadicAlgCl p)) J j (fun _ => by
    refine congrArg J ?_
    rw [← Category.assoc (gPt p), ← tf_hom]
    exact (congrArg _ (QForm.ptK_eq _ χ)).trans (Category.assoc _ _ _).symm) (h2 (x := jFK (R := u.V) (PadicAlgCl p) z) trivial)
  rw [← l.q_eq χ j h1]
  have e2 := GlobalTheory.Points.valR_spMap_comp (algebraMap (FractionRing u.V) (PadicAlgCl p)) (𝟙 (Sp (FractionRing u.V))) _ h2
    ((u.D.toPre.psi χ).s j).val
  rw [Category.comp_id] at e2
  exact (congrArg norm e2) ▸ e
end GlobalTheory.ZH.TorusVal
