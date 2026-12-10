-- Prove2me | solution 1 for GlobalTheory.GenericFibreFactorial.isRegularRing_localization_of_comap_eq_bot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-10T06:08:33.993223+00:00
-- url     : https://prove2.me/submissions/dfcade42-81ec-41a1-bdcd-c191f4387d88

import Mathlib
import Definitions.hex_88.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SameIdIff
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_8e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_EqOfAgreeOnTorsion
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Definitions.hex_32.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsHasProjectiveDimensionLEOfResidueField
import Definitions.hex_aa.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsPrincipalMapAwayOfHasProjectiveDimensionLE
import Definitions.hex_9e.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_UniqueFactorizationMonoidOfIsRegularRingOfIsLoca
import Definitions.hex_c0.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsRegularRingOfSmooth
import Definitions.hex_13.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsRegularRingOfIsDiscreteValuationRing
import Definitions.hex_42.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRegularRingLocalizationOfComapEqBot
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_d7.hex_42.Thm_GlobalTheory_AddLaw_Represents_equiv
import Theorems.hex_f0.hex_89.Thm_GlobalTheory_AddLaw_Represents_ne_zero
import Theorems.hex_34.hex_af.Thm_GlobalTheory_AddLaw_Represents_of_equiv
import Theorems.hex_06.hex_be.Thm_GlobalTheory_ArcConst_AlgZ_map
import Theorems.hex_f1.hex_00.Thm_GlobalTheory_ArcPts_GenPts_LevelPt_ne_zero
import Theorems.hex_21.hex_df.Thm_GlobalTheory_ArcTransport_IsTransport_equiv
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_1f.hex_30.Thm_GlobalTheory_ChowHt_IsChowFormCycle_ne_zero
import Theorems.hex_c3.hex_5d.Thm_GlobalTheory_DiffVanish_comap
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_f2.hex_99.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ne_zero
import Theorems.hex_9f.hex_1d.Thm_GlobalTheory_ExtendRig_isRegularRing_of_isLocalization
import Theorems.hex_17.hex_3f.Thm_GlobalTheory_FamFree_IsSecBasis_ne_zero
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_6e.hex_97.Thm_GlobalTheory_GenericFreeness_HasBasisAway_comap
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_4a.hex_e9.Thm_GlobalTheory_MatchRigid_IsTransport_equiv
import Theorems.hex_cb.hex_59.Thm_GlobalTheory_MulSplit_IsG_equiv
import Theorems.hex_b3.hex_04.Thm_GlobalTheory_RegularFactorial_isRegularRing_of_isLocalization
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_25.hex_ee.Thm_GlobalTheory_TauTwist_QkRel_equiv
import Theorems.hex_61.hex_61.Thm_GlobalTheory_ThetaFn_HasAnConst_ne_zero
import Theorems.hex_2a.hex_07.Thm_GlobalTheory_TorsorUnit_IsTorsorOn_of_equiv
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_30.hex_a8.Thm_GlobalTheory_isRegularRing_of_smooth
import Theorems.hex_41.hex_a4.Thm_ReciprocityTheory_CA_DepthGE_of_ringEquiv
import Theorems.hex_2c.hex_d9.Thm_ReciprocityTheory_CA_IsCM_of_ringEquiv
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_78.hex_7f.Thm_ReciprocityTheory_PGsh_Up_U3_IsTeich_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.AbDual GlobalTheory.EndOnTorsion
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.GenericFibreFactorial
namespace GlobalTheory.GenericFibreFactorial
theorem _root_.solution (R A : Type) [CommRing R] [IsDomain R]
    [CommRing A] [Algebra R A] [Algebra.Smooth R A] (p : Ideal A) [p.IsPrime]
    (hp : p.comap (algebraMap R A) = ⊥) : IsRegularRing (Localization.AtPrime p) := by
  let K := FractionRing R
  let M := Algebra.algebraMapSubmonoid A (nonZeroDivisors R)
  let B := Localization M
  letI : Algebra K B := localizationAlgebra (nonZeroDivisors R) A
  haveI : IsScalarTower R K B := inferInstance
  haveI h1 : Algebra.IsPushout R A K B :=
    Algebra.isPushout_of_isLocalization (nonZeroDivisors R) K A B
  haveI : Algebra.IsPushout R K A B := h1.symm
  haveI : Algebra.Smooth K B := Algebra.Smooth.of_equiv (Algebra.IsPushout.equiv (R := R) (S := K) (R' := A) (S' := B))
  haveI : IsRegularRing B := GlobalTheory.isRegularRing_of_smooth K B
  have disj : Disjoint (M : Set A) (p : Set A) := by
    rw [Set.disjoint_left]
    rintro _ ⟨r, hr, rfl⟩ hrp
    have : r ∈ p.comap (algebraMap R A) := hrp
    rw [hp, Ideal.mem_bot] at this
    exact nonZeroDivisors.ne_zero hr this
  let q := p.map (algebraMap A B)
  haveI : q.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint M B p inferInstance disj
  haveI : IsLocalization.AtPrime (Localization.AtPrime q) p := by
    convert IsLocalization.isLocalization_isLocalization_atPrime_isLocalization M
      (Localization.AtPrime q) q
    exact (IsLocalization.under_map_of_isPrime_disjoint M B inferInstance disj).symm
  haveI : IsRegularRing (Localization.AtPrime q) :=
    GlobalTheory.ExtendRig.isRegularRing_of_isLocalization q.primeCompl _
  exact IsRegularRing.of_ringEquiv (IsLocalization.algEquiv p.primeCompl
    (Localization.AtPrime q) (Localization.AtPrime p)).toRingEquiv
end GlobalTheory.GenericFibreFactorial
