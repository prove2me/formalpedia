-- Prove2me | solution 1 for GlobalTheory.WeilDown.exists_theta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T13:26:22.004544+00:00
-- url     : https://prove2.me/submissions/e0ec6862-a993-4f01-8d1a-456f13e98dad

import Mathlib
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_99.hex_e4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocal
import Definitions.hex_b4.hex_32.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueWeilIs
import Definitions.hex_08.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsGenMovePow
import Definitions.hex_af.hex_70.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LineBundleIsoLinCombSymmBiadditiveSubstitution
import Definitions.hex_d7.hex_18.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_WeilPairingDiagonalBundleOfEighthPowerForm
import Theorems.hex_1d.hex_82.Thm_GlobalTheory_WeilDown_qp
import Theorems.hex_06.hex_05.Thm_GlobalTheory_WeilDown_cls_theta
import Theorems.hex_10.hex_c1.Thm_GlobalTheory_WeilDown_q_zpow
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_7e.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_linComb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
open GlobalTheory GlobalTheory.WeilDown
open GlobalTheory.CechPic
variable {S : Scheme.{0}} {A : Over S} {T T' : Over S}
variable [GrpObj A]
variable [IsCommMonObj A]
namespace GlobalTheory.WeilDown
theorem _root_.solution {π : Pic (A ⊗ A).left} {D : LB A.left} (hD : D.IsLB) (cD : cls D hD = q π (𝟙 A) (𝟙 A))
    (ql : ∀ a a' b : T ⊗ A ⟶ A, q π (a * a') b = q π a b + q π a' b) (qs : ∀ a b : T ⊗ A ⟶ A, q π a b = q π b a)
    (k : ℕ) (x : T ⟶ A) (hx : x ^ k = 1) (h0 : q π x x = 0) : ∃ θ : Out.ThetaGrp A D k T, θ.pt = x := by
  have hz : cls (Out.thetaLB A D k x) (LB.isLB_linComb hD _ _) = 0 := by
    have e₁ : q π (fst T A ≫ x) (fst T A ≫ x) = 0 := by
      rw [← qp, h0, map_zero]
    have e₂ : (k : ℤ) • q π (fst T A ≫ x) (snd T A) = 0 := by
      rw [← q_zpow ql, zpow_natCast, ← MonObj.comp_pow, hx, MonObj.comp_one, ← zpow_zero 1, q_zpow ql, zero_smul]
    refine (cls_theta hD _ _ _).trans ?_
    rw [cD, qp, qp, Category.comp_id, Category.comp_id, ql, qs (fst _ _ ≫ _), qs (snd _ _) (_ * _),
      ql, ql, e₁, qs (snd _ _) (fst _ _ ≫ _)]
    simp only [smul_add, neg_smul, e₂, smul_zero]
    abel
  obtain ⟨t, ht⟩ := (cls_eq_zero_iff _).1 hz
  exact ⟨⟨x, t, ht⟩, rfl⟩
end GlobalTheory.WeilDown
