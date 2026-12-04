-- Prove2me | solution 1 for GlobalTheory.SelfUnif.famFE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T22:35:06.285905+00:00
-- url     : https://prove2.me/submissions/836b879c-eb59-409f-ba7b-becfce1d4603

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_e6.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RosVal
import Definitions.hex_c3.hex_d5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CocycleIdentityIso
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_ff.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocalC
import Definitions.hex_2c.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_VRatioGt
import Definitions.hex_60.hex_17.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SecEqZeroAndHomEqOfThickenings
import Definitions.hex_6f.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsSplitTorusPointsMulEquiv
import Definitions.hex_5f.hex_65.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsDenomOfIsAffineOpen
import Definitions.hex_20.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SecScalOfPointwise
import Definitions.hex_b2.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsGeneratorOfBasis
import Definitions.hex_85.hex_db.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CompatAlongOfSquare
import Definitions.hex_fe.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_PulledComparisonEven
import Definitions.hex_eb.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TripleProductPointCompProjection
import Definitions.hex_42.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SelfTorusExtensionCoordValuesEqOne
import Theorems.hex_1a.hex_bf.Thm_GlobalTheory_SelfUnif_val_tau
import Theorems.hex_65.hex_35.Thm_P2M_GlobalTheory_SelfUnif_prod_fam__d00fe7a0a364
import Theorems.hex_50.hex_dd.Thm_P2M_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gen_unique__84c95b4ccdb0
import Theorems.hex_86.hex_b2.Thm_ReciprocityTheory_ChartRestriction_G_DVR_TWM_val_powGen
import Theorems.hex_29.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_surj_appTop
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_ce.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_secRel_iff
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.SelfUnif
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} (D : DegData R I) [Subsingleton D.toPre.X]
variable (F : Type) [Field F] [Algebra (FractionRing R) F]
namespace GlobalTheory.SelfUnif
theorem _root_.solution (hG : GlobalFnsSt) (k : ℕ)
    (s : ∀ α : D.toPre.X, LB.Sec (LB.LinComb D.toPre.P.L (DegPre.famφ D.toPre F α) (DegPre.famε k))) :
    DegPre.FamFE D.toPre F k s := by
  intro mu α u hu hc
  obtain rfl : mu = 0 := Subsingleton.elim _ _
  obtain rfl : α = 0 := Subsingleton.elim _ _
  have ht : (DegPre.trF D.toPre F 0).left = 𝟙 _ := by
    have h3 : padd D.toPre.P.A (DegPre.prB D.toPre F) 1 = DegPre.prB D.toPre F := _root_.mul_one _
    rw [DegPre.trF, c_one, h3, lift_fst_snd]; rfl
  refine (secRel_iff D.toPre.P.isLB _ _ _ _ _ _ _ _ _ _).2 fun y J hJ => ?_
  have hv : val u (𝟙 _) y J = 1 := by
    refine (gen_unique' D.toPre.P.isLB (fun U _ h => ?_) (fst (TF (R := R) F) D.toPre.P.A).left
      (DegPre.zF D.toPre F).left (by rw [← Over.comp_left, DegPre.zF, lift_fst]; rfl) (DVR.surj_appTop D.toPre F hG) hu
      (oneGen_isGen _) (fun z N hN => ?_) _ _ y J hJ).trans (val_one _)
    · refine (Fintype.prod_empty _).trans (Eq.symm ((Fintype.prod_sum_type _).trans ?_))
      simp only [DegPre.deltaφ, DegPre.deltaε, Sum.elim_inl, Sum.elim_inr, ht, Category.id_comp, zpow_neg,
        Finset.prod_inv_distrib, prod_famφ, mul_inv_cancel]
    · have e := (val_pull hN _ _ _).symm.trans ((val_corr hN hc (𝟙 _)).trans (val_pull hN _ _ _))
      obtain ⟨a, b⟩ := val_tau D (𝟙 (TF (R := R) F).left ≫ jFK (R := R) F) z hN
      rw [Category.id_comp, val_mul hN, val_mul hN, DVR.TWM.val_powGen, DVR.TWM.val_powGen, a, _root_.mul_one,
        ← mul_pow, b, one_pow] at e
      exact e.trans (val_one _).symm
  have v : ∀ a : D.toPre.X, sval (s a) (𝟙 _) y J = sval (s 0) (𝟙 _) y J := fun a => by rw [Subsingleton.elim a 0]
  rw [hv, ht, Category.id_comp, v, Units.val_one, _root_.mul_one]
end GlobalTheory.SelfUnif
