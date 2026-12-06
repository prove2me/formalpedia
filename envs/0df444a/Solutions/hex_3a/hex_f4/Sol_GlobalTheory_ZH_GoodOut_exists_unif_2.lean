-- Prove2me | solution 2 for GlobalTheory.ZH.GoodOut.exists_unif
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:36:26.458355+00:00
-- url     : https://prove2.me/submissions/96d9889d-7290-471b-ab26-150891d4fda8

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_9c.hex_d5.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_ImmersedBy
import Definitions.hex_1e.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsNormalSchemeSp
import Definitions.hex_de.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsRealDimOneIsFractionRing
import Definitions.hex_12.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPreOfAffine
import Definitions.hex_8c.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ISupNonzeroLocusSecComb
import Definitions.hex_ee.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_EndoLbIsoSymmetryHypothesisExtendNormalModel
import Definitions.hex_cb.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_EqOfValFGeneric
import Definitions.hex_b9.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSecOnPowerOfLocalBases
import Definitions.hex_44.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsProjSpaceMapOfLocalSectionsNoCommonZero
import Definitions.hex_33.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsClosedImmersionProjSpaceOfSections
import Definitions.hex_94.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsImmersionProjSpaceOfLocalLinearChange
import Definitions.hex_a1.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ClosureZmodPowEqTopOfMeetsTorsionCosets
import Definitions.hex_28.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSectionOfBaseProductSection
import Definitions.hex_f0.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsMemNonzeroLocusFibreOfSecBasis
import Definitions.hex_db.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGoodTorsionTranslateOfSection
import Definitions.hex_7e.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsLocalThetaSectionFibreNonzero
import Definitions.hex_b9.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPullbackDegPreStrictLineBundleIso
import Definitions.hex_bc.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsOperators
import Definitions.hex_cf.hex_71.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsUniqueHomExtensionSemiAbelian
import Definitions.hex_16.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_PsiCoordExistsUniqueUpToUnitLocal
import Definitions.hex_19.hex_da.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CubTransfer
import Definitions.hex_07.hex_31.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PolPull
import Definitions.hex_0b.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsIntegrallyClosedOverring
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_2c.hex_2a.Thm_GlobalTheory_GoodReductionUnif_exists_baseChange
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_8d.hex_80.Thm_GlobalTheory_PolBaseChange_lbIso_refl
import Theorems.hex_ba.hex_af.Thm_GlobalTheory_PsiCoordLocal_psiUnitOn_zero
import Theorems.hex_8b.hex_f1.Thm_GlobalTheory_Retract_exists_baseChange
import Theorems.hex_ee.hex_6f.Thm_GlobalTheory_SelfUnif_exists_degData
import Theorems.hex_64.hex_1f.Thm_GlobalTheory_SelfUnif_expBij
import Theorems.hex_a4.hex_09.Thm_GlobalTheory_SqZero_expBij
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_6c.hex_b3.Thm_GlobalTheory_lbIso_refl
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull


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
open GlobalTheory.ZH ReciprocityTheory.ChartRestriction.G.Out Classical
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.GoodOut
open GlobalTheory.Points
namespace GlobalTheory.ZH.GoodOut
theorem _root_.solution (hL : Laws) {Z : Scheme.{0}} (P : PolAV Z) (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R]
    [IsNoetherianRing R] [IsAdicComplete (IsLocalRing.maximalIdeal R) R] (ξ : Sp R ⟶ Z) (U₁ : Set (Sp R))
    [IsCommMonObj ((Over.pullback ξ).obj P.A)] :
    ∃ (D : DegData R (IsLocalRing.maximalIdeal R)) (A : PolAV (Sp (FractionRing R)))
      (U : Unif (IsLocalRing.maximalIdeal R) D A ((Over.pullback ξ).obj P.A)),
      LBIso U.LG.L (P.L.pull (pullback.fst P.A.hom ξ)) ∧ ∀ y, PsiUnitOn D.toPre y U₁ := by
  have key : ∀ P' : PolAV (Sp R), ∃ (D : DegData R (IsLocalRing.maximalIdeal R)) (A : PolAV (Sp (FractionRing R)))
      (U : Unif (IsLocalRing.maximalIdeal R) D A P'.A), LBIso U.LG.L P'.L ∧ ∀ y, PsiUnitOn D.toPre y U₁ := by
    intro P'
    obtain ⟨A, eA, hA, hw⟩ := GoodReductionUnif.exists_baseChange hL.polBaseChange (jK R) P'
    obtain ⟨D, rfl, hX⟩ := SelfUnif.exists_degData hL.cube (IsLocalRing.maximalIdeal R) P'
    refine ⟨D, A, ⟨SelfUnif.selfPre D A eA hA hw, fun k _ => SelfUnif.expBij D A eA hA hw hL.globalFns
      (IsAdicComplete.le_jacobson_bot _) k⟩, lbIso_refl D.toPre.P.isLB, fun y j V hV _ => ?_⟩
    obtain rfl : y = 0 := Subsingleton.elim _ _
    exact PsiCoordLocal.psiUnitOn_zero D.toPre D.tau_bimult j V hV (Set.subset_univ _)
  exact key (StrictPull.polPull P ξ)
end GlobalTheory.ZH.GoodOut
