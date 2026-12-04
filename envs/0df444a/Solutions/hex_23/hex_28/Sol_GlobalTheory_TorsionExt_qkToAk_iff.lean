-- Prove2me | solution 1 for GlobalTheory.TorsionExt.qkToAk_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T22:45:07.554646+00:00
-- url     : https://prove2.me/submissions/5d7a1b36-21e5-4f48-acca-bfb36af26636

import Mathlib
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_3d.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidSt
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_e7.hex_30.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ThetaVV
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_ff.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocalC
import Definitions.hex_9c.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_TXFrame
import Definitions.hex_94.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExpansionBijectiveOverFields
import Definitions.hex_40.hex_55.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TorsionEqOneOfTranslationKeepsRatios
import Definitions.hex_af.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsCommVOfLe
import Definitions.hex_75.hex_be.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsGenOfSection
import Definitions.hex_a7.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsPhiRelSmul
import Definitions.hex_73.hex_54.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_PowEqOneOfPush
import Definitions.hex_18.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsThetaActs
import Definitions.hex_b9.hex_51.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_PtEqOfProportional
import Definitions.hex_8a.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_QkToAkUInvariantUnderFieldEmbedding
import Theorems.hex_66.hex_4d.Thm_GlobalTheory_TorsionExt_exists_act_smul
import Theorems.hex_1a.hex_96.Thm_GlobalTheory_ProdTorsion_exists_phiRel_smul
import Theorems.hex_1b.hex_71.Thm_GlobalTheory_ThetaBaseChange_actVal_of_isActOf
import Theorems.hex_2e.hex_cc.Thm_GlobalTheory_ThetaScalar_ActVal_isActOf
import Theorems.hex_ef.hex_21.Thm_GlobalTheory_TorsionImage_exists_smul_of_phiVal
import Theorems.hex_2e.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_DVR_phiRel_iff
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
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT
noncomputable section
open GlobalTheory GlobalTheory.TorsionExt
open GlobalTheory.FieldBaseChange GlobalTheory.ThetaScalar
variable {R : Type} [CommRing R] [IsDomain R]
variable {A : PolAV (Spec (CommRingCat.of (FractionRing R)))} {F : Type} [Field F] [Algebra (FractionRing R) F] {k : ℕ}
namespace GlobalTheory.TorsionExt
theorem _root_.solution (hG : GlobalFnsSt) {D : DegPre R} {p : QkPt D F k}
    {E : LB.Sec (LPow A.A A.L (k : ℤ) (TFK (R := R) F)) → Fam D F k → Prop} (e : AbSec A F k ≃ₗ[F] Fam D F k)
    (he : ∀ t s, E t s ↔ e t = s) {θ : ThetaGrp A.A A.L (k : ℤ) (TFK (R := R) F)}
    {Θ : AbSec A F k →ₗ[F] AbSec A F k} (hΘ : ∀ t, ActVal θ t (Θ t)) {w : Frm D F k p.g.b} (hw : w.IsGen)
    {Φ : Fam D F k →ₗ[F] Fam D F k} (hΦ : ∀ s, PhiVal p w s.s (Φ s).s) (hx : θ.pt ^ k = 1) :
    QkToAk D F A k E p θ.pt ↔
      ∃ c : F, c ≠ 0 ∧ ∀ s, (e.toLinearMap ∘ₗ Θ ∘ₗ e.symm.toLinearMap) s = c • Φ s := by
  constructor
  · rintro ⟨-, H⟩
    obtain ⟨w₁, hw₁, H⟩ := H θ rfl
    obtain ⟨c, hc, hcs⟩ := TorsionImage.exists_smul_of_phiVal p w w₁ hw hw₁
    exact ⟨c, hc, fun s => hcs s _ _ (hΦ s) ((phiRel_iff hG p w₁ hw₁ _ _).1
      (H (e.symm s) (Θ (e.symm s)) s _ ((he _ _).2 (e.apply_symm_apply s)) ((he _ _).2 rfl)
        ((hΘ _).isActOf A.isLB)))⟩
  · rintro ⟨c, hc, H⟩
    refine ⟨hx, fun θ' hθ' => ?_⟩
    obtain ⟨a, ha, has⟩ := exists_act_smul hG θ θ' hθ'
    obtain ⟨w', hw', h⟩ := ProdTorsion.exists_phiRel_smul hG p w hw (a * c) (mul_ne_zero ha hc)
    refine ⟨w', hw', fun t t' s s' h₁ h₂ h₃ => ?_⟩
    obtain rfl := (he _ _).1 h₁
    obtain rfl := (he _ _).1 h₂
    obtain rfl := has t _ t' (hΘ t) (ThetaBaseChange.actVal_of_isActOf h₃)
    have e₁ : e (Θ t) = c • Φ (e t) := (congrArg (fun v => e (Θ v)) (e.symm_apply_apply t)).symm.trans (H (e t))
    have e₂ : e (a • Θ t) = (a * c) • Φ (e t) := by rw [map_smul, e₁, smul_smul]
    rw [e₂]
    exact h _ _ ((phiRel_iff hG p w hw _ _).2 (hΦ _))
end GlobalTheory.TorsionExt
