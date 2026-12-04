-- Prove2me | solution 1 for GlobalTheory.Ex.CoordSeries.txFrame_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T23:02:28.25854+00:00
-- url     : https://prove2.me/submissions/5f3be9a6-7320-4951-bf06-2bbbcecd2c7d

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
import Theorems.hex_50.hex_ff.Thm_GlobalTheory_Ex_CoordSeries_kap_eq
import Theorems.hex_58.hex_5f.Thm_GlobalTheory_Ex_CoordSeries_nu_eq
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_2c.hex_75.Thm_GlobalTheory_Ex_FamVal_good
import Theorems.hex_04.hex_ee.Thm_GlobalTheory_Ex_FamVal_toStk_vF
import Theorems.hex_9d.hex_fc.Thm_GlobalTheory_Ex_GtValues_eq_vF_iff
import Theorems.hex_d6.hex_47.Thm_GlobalTheory_Ex_GtValues_good
import Theorems.hex_9a.hex_02.Thm_GlobalTheory_Ex_GtValues_pt_iff
import Theorems.hex_d7.hex_8d.Thm_GlobalTheory_Ex_GtValues_toStkU_bijective
import Theorems.hex_8f.hex_08.Thm_GlobalTheory_Ex_GtValues_toStk_vF
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_59.hex_18.Thm_GlobalTheory_UT_PhiOrder_exists_kap
import Theorems.hex_d6.hex_8f.Thm_GlobalTheory_UT_SymFrame_exists_kap
import Theorems.hex_82.hex_30.Thm_GlobalTheory_UT_SymFrame_exists_nu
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
theorem _root_.solution [IsNoetherianRing R] (hL : Laws) {k : ℕ} (hk : Odd k) {p : QkPt D F k} {q : N.QT k} (hq : ν.QPt p q)
    {w : Frm D F k p.g.b} (hw : TXFrame k p w) : (N.wQ q : F) = vF w (𝟙 (Sp F)) ν.J := by
  let y : Sp F := IsLocalRing.closedPoint F
  have hJ := good ν y
  obtain ⟨u, hu⟩ := exists_nu (D := D) hL.mulPull k
  obtain ⟨κ, hκ⟩ := exists_kap (D := D) hL.mulPull k
  obtain ⟨b₁, b₂⟩ := (pt_iff ν y _ _).1 hq.2
  obtain ⟨v, hv⟩ := (toStkU_bijective y).2 (val w (𝟙 (Sp F)) y ν.J)
  have e₁ : val u p.g.b.left y ν.J = _ := b₁ ▸ nu_eq ν hL.globalFns hu y q.1.2.b
  have e₂ : val κ p.g.b.left y ν.J = _ := b₁ ▸ kap_eq ν hL.globalFns hκ y q.1.2.b
  have e₃ : val (p.g.s p.y) (𝟙 _) y ν.J = toStkU y (q.1.2.s q.1.1.toAdd) := hq.1 ▸ (b₂ _).symm
  have e₄ : toStkU y (N.ψ q.1.1.toAdd) = @id ((TF (R := R) F).left.presheaf.stalk y)ˣ
      (val (D.psi p.y) (jFK (R := R) F) y ν.J) * rigV D (TF (R := R) F).hom y ν.J :=
    Units.ext ((congrArg (toStk y) (ν.ψ_eq _)).trans ((map_mul _ _ _).trans
      (congrArg₂ (· * ·) (hq.1 ▸ toStk_vF (D.psi (ν.eX q.1.1.toAdd)) (jFK (R := R) F) hJ) (toStk_vF _ _ hJ))))
  have a₁ : v ^ 2 = q.1.2.s q.1.1.toAdd * (cubN N.θ k 1 q.1.2.b q.1.2.b / dbl N.θ N.σ q.1.2.b ^ k) :=
    (toStkU_bijective y).1 (((map_pow _ _ _).trans (congrArg (· ^ 2) hv)).trans ((hw.2.1 u hu y ν.J hJ).trans
      ((congrArg₂ (· * ·) e₃ e₁).trans (map_mul _ _ _).symm)))
  have a₂ : v ^ k * (mulq N.θ N.σ k q.1.2.b)⁻¹ = N.ψ q.1.1.toAdd :=
    (toStkU_bijective y).1 (((map_mul _ _ _).trans (congrArg₂ (· * ·) ((map_pow _ _ _).trans (congrArg (· ^ k) hv))
      e₂.symm)).trans ((hw.2.2 κ hκ y ν.J hJ).trans e₄.symm))
  refine (eq_vF_iff _ _ hJ _).2 (Eq.trans (congrArg _ ?_) hv)
  obtain ⟨l, rfl⟩ := hk
  rw [NumD.wQ, NumB.wS, ← a₂, mul_div_assoc (q.1.2.s _), ← a₁, Nat.add_sub_cancel, Nat.mul_div_cancel_left l two_pos,
    inv_mul_cancel_right, ← pow_mul, pow_succ, mul_div_cancel_left]
end GlobalTheory.Ex.CoordSeries
