-- Prove2me | solution 1 for GlobalTheory.BetaAdd.coord_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T09:40:14.956148+00:00
-- url     : https://prove2.me/submissions/060a0503-5da5-4675-9397-c6aa7a58f174

import Mathlib
import Definitions.hex_47.hex_8b.Def_Formalism_LocalToGlobal_ProjectiveLattices_BetaAtSymm
import Definitions.hex_41.hex_aa.Def_Formalism_LocalToGlobal_ProjectiveLattices_OneLtAbsNormReal
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_ff.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocalC
import Definitions.hex_5d.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ValPsiZero
import Definitions.hex_b4.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_BetaAtAddLeftAndDiagEqTwoOrder
import Theorems.hex_e8.hex_2a.Thm_GlobalTheory_BetaAdd_gm_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.BetaAdd
variable {R : Type} [CommRing R] [IsDomain R]
variable {D : DegPre R} {z : (TK R).left} {J : ((TK R).left ⟶ D.P.A.left) → D.P.L.ι}
  (hI : ∀ x : Spec (CommRingCat.of R) ⟶ D.P.A.left, x ≫ D.P.A.hom = 𝟙 _ → ⊤ ≤ x ⁻¹ᵁ D.P.L.U (J (jK R ≫ x)))
include hI
namespace GlobalTheory.BetaAdd
theorem _root_.solution (hJ : Good D.P.L z J) {χ : D.X} {r : R} (hr : PsiCoord D χ r) :
    ∃ u ∈ intU z, toGen z r = (u * val (D.psi χ) (𝟙 _) z J).val := by
  obtain ⟨j, hj, h, e⟩ := hr
  have hx : D.xK χ = jK R ≫ (D.c χ).left := by simp [ptK]
  have hz : (𝟙 (TK R).left : _ ⟶ _) z ∈ LB.wchart D.P.L (K := PUnit) (fun _ => D.xK χ) j := h trivial
  have hz' := hJ.mem (K := PUnit) (fun _ => D.xK χ) (𝟙 _)
  have tr := gen_trans (D.psi_gen χ) (𝟙 _) z hz hz'
  refine ⟨trF (L := D.P.L) (K := PUnit) (fun _ => D.xK χ) (fun _ => -1) (𝟙 _) z j (fun _ => J (𝟙 _ ≫ D.xK χ)),
    Subgroup.prod_mem _ fun k _ => Subgroup.zpow_mem _ ?_ _, ?_⟩
  · have e1 : 𝟙 _ ≫ D.xK χ = jK R ≫ (D.c χ).left := (Category.id_comp _).trans hx
    have h2 := hI (D.c χ).left (Over.w _)
    rw [e1]
    exact gm_mem z (D.c χ).left (D.P.L.U (j k) ⊓ D.P.L.U (J (jK R ≫ (D.c χ).left))) (fun y hy => ⟨hj hy, h2 hy⟩) _
  · refine Eq.trans ?_ (congrArg Units.val tr)
    refine Eq.trans ?_ ((gs_res (𝟙 _) z h trivial _).trans (gs_unit _ _ _ hz _))
    refine Eq.trans ?_ (congrArg (gs (𝟙 _) z _) e)
    exact (gs_eq (𝟙 (TK R).left) z (jK R ⁻¹ᵁ ⊤) trivial _).symm
end GlobalTheory.BetaAdd
