-- Prove2me | solution 1 for GlobalTheory.Ex.CoordSeries.coef_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T12:55:38.094427+00:00
-- url     : https://prove2.me/submissions/d2711db5-0a02-492a-9d72-b13e02cc5db6

import Mathlib
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_HomExtSt
import Definitions.hex_1f.hex_2e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PullUUnitsCompatGeneric
import Definitions.hex_09.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_SectionArithmetic
import Definitions.hex_63.hex_74.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RelationsAreFunctions
import Definitions.hex_94.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExpansionBijectiveOverFields
import Definitions.hex_9c.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_MulPullOfCubeOfSymm
import Definitions.hex_38.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsThetaPtOverOfSubsingleton
import Definitions.hex_1d.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaPtEqUnitMulTh
import Definitions.hex_8e.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsIntegralDegenerationValues
import Definitions.hex_96.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorusTorsionPointsCorrespondValues
import Definitions.hex_1d.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FamiliesValuesCorrespond
import Definitions.hex_cb.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_DegenerationValuesIntOfAdmissibleBaseStatement
import Definitions.hex_53.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HasSumOfAdicSumUnitBallExtensionStatement
import Definitions.hex_e2.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SummableVtQTStatement
import Definitions.hex_6a.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HasSumGradedOfMulDegreeStatement
import Definitions.hex_d1.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ProductOfSectionsExpandsToConvolution
import Definitions.hex_68.hex_46.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsNsmulAndNeg
import Definitions.hex_8f.hex_81.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformisationTorsionMapsCompatibleInLevelStatement
import Definitions.hex_b9.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExpansionPullbackSectionEndomorphism
import Definitions.hex_36.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UnivIdentity
import Definitions.hex_19.hex_85.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SymmetricLiftOddOrderActsAsExpansionOperator
import Definitions.hex_48.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueThetaConst
import Definitions.hex_b2.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsActValue
import Definitions.hex_76.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorsionCoordinatesEqDegenerationSeries
import Theorems.hex_a4.hex_cc.Thm_P2M_GlobalTheory_Ex_CoordSeries_toStk_sF__7c52b338a571
import Theorems.hex_a6.hex_b3.Thm_GlobalTheory_Ex_CoordSeries_rg_ne
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_2c.hex_75.Thm_GlobalTheory_Ex_FamVal_good
import Theorems.hex_b6.hex_ad.Thm_GlobalTheory_Ex_FamVal_rg_ne
import Theorems.hex_04.hex_ee.Thm_GlobalTheory_Ex_FamVal_toStk_vF
import Theorems.hex_d6.hex_47.Thm_GlobalTheory_Ex_GtValues_good
import Theorems.hex_8f.hex_08.Thm_GlobalTheory_Ex_GtValues_toStk_vF
import Theorems.hex_35.hex_94.Thm_GlobalTheory_IsRatioFamily_gs_eq
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_db.hex_c3.Thm_GlobalTheory_UT_CoefBasic_isCoef_coef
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
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
noncomputable section
open GlobalTheory GlobalTheory.Ex GlobalTheory.Ex.CoordSeries
open ReciprocityTheory.ChartRestriction.G.DVR GlobalTheory.UT GlobalTheory.UT.CoefBasic GlobalTheory.UT.SymFrame GlobalTheory.Ex.GtValues
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {F : Type} [Field F] [Algebra (FractionRing R) F]
  {N : NumD F} (ν : NumOf D F N)
namespace GlobalTheory.Ex.CoordSeries
theorem _root_.solution {k : ℕ} {s : Fam D F k} {f : N.X → N.A → F} (hs : ν.FamV s f) {g : GtPtF D F} {c : N.Gt} (hg : ν.Pt g c)
    {w : Frm D F k g.b} (hw : w.IsGen) (χ : N.X) :
    coef s g w (ν.eX χ) = f χ c.b * c.s χ * vF w (𝟙 (Sp F)) ν.J := by
  let y : Sp F := IsLocalRing.closedPoint F
  have hJ := good ν y
  have a := isCoef_coef g hw (ν.eX χ) s y ν.J hJ
  have e₁ : sval (s.s (ν.eX χ)) (lift (𝟙 (TF (R := R) F)) g.b).left y ν.J = toStk y (f χ c.b * ν.rg ^ k) := by
    rw [hs χ c.b, hg.1]
    exact (toStk_sF' _ _ hJ).symm
  have e₂ : (val (g.s (ν.eX χ)) (𝟙 _) y ν.J).val = toStk y (c.s χ) := by
    rw [hg.2 χ]
    exact (toStk_vF _ _ hJ).symm
  have e : toStk y (coef s g w (ν.eX χ)) * toStk y ν.rg ^ k =
      toStk y (f χ c.b * ν.rg ^ k) * toStk y (c.s χ) * toStk y (vF w (𝟙 (Sp F)) ν.J) :=
    (congrArg₂ (fun a b => a * b ^ k) (gs_eq (𝟙 (Sp F)) y ⊤ trivial _).symm (toStk_vF _ _ hJ)).trans (a.trans
      (congrArg₂ (· * ·) (congrArg₂ (· * ·) e₁ e₂) (toStk_vF _ _ hJ).symm))
  rw [← map_pow, ← map_mul, ← map_mul, ← map_mul] at e
  refine mul_right_cancel₀ (pow_ne_zero k (rg_ne ν)) (((toStk y).injective e).trans ?_)
  ring
end GlobalTheory.Ex.CoordSeries
