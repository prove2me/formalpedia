-- Prove2me | solution 1 for GlobalTheory.HeightCounting.Blocks.conjAd_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T09:12:38.919136+00:00
-- url     : https://prove2.me/submissions/25bdee42-55dd-4393-b482-116778eea2d0

import Mathlib
import Definitions.hex_c2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CGTrue
import Definitions.hex_a3.hex_4c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsSpanFormsNeBot_6dc011777b75f87a
import Definitions.hex_16.hex_68.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__GaloisRepOfPolarizedCuspidal_01f9d9e3e6759a94
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_78.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FillPreservesIdempotent
import Definitions.hex_6e.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeilDeligneParamMonodromyEqZeroIff
import Definitions.hex_ee.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPadicAlgClRingEquivComplexCompEqOfCountabl
import Definitions.hex_e7.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsNormalisedThetaSub
import Definitions.hex_aa.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasSatakeGLOfIsSatVecGL
import Definitions.hex_c2.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSubquotSmIndCongr
import Definitions.hex_ef.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckeActsByScalarCommutative
import Definitions.hex_39.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPolarizedTwistAbsPow
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_bc.hex_a9.Thm_GlobalTheory_AdeleCharTwist_denseRange_fin
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_82.hex_a9.Thm_GlobalTheory_AdelicUnitaryTop_t2Space_finiteAdeleRing_of_numberField
import Theorems.hex_67.hex_d6.Thm_GlobalTheory_AdelicUnitaryTop_t2Space_infiniteAdeleRing_of_numberField_field
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_1d.hex_15.Thm_GlobalTheory_UnitaryBC_conjAd_algebraMap
import Theorems.hex_e4.hex_45.Thm_GlobalTheory_UnitaryHeckeBaseChange_adeleConj_algebraMap
import Theorems.hex_c3.hex_3f.Thm_P2M_GlobalTheory_IdemSupport_Comparison__conj_4f83c64c4ad3
import Theorems.hex_18.hex_76.Thm_P2M_GlobalTheory_UnitaryHeckeBaseChange_Comparison__conj_19ccfbdd0c08


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HeightCounting GlobalTheory.HeightCounting.Blocks
open NumberField IsDedekindDomain Polynomial Filter
open GlobalTheory.CuspRep GlobalTheory.GalOfCusp GlobalTheory.ThetaPull GlobalTheory.UnitaryBC Formalism.L2.Host Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR
open GlobalTheory.IndefiniteRowSideFullHecke.UnitaryHeckeCharacterIdele (ideleMap continuous_ideleMap ideleMap_principalIdele continuous_adeleMap)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a : ℕ}
namespace GlobalTheory.HeightCounting.Blocks
theorem _root_.solution (x : Ad E) :
    conjAd E x = GlobalTheory.UnitaryHeckeBaseChange.adeleConj (maximalRealSubfield E) E x := by
  haveI := GlobalTheory.AdelicUnitaryTop.t2Space_infiniteAdeleRing_of_numberField_field E
  haveI := GlobalTheory.AdelicUnitaryTop.t2Space_finiteAdeleRing_of_numberField E
  have key : ∀ k : E, conjAd E (algebraMap E _ k) =
      GlobalTheory.UnitaryHeckeBaseChange.adeleConj (maximalRealSubfield E) E (algebraMap E _ k) := fun k => by
    rw [conjAd_algebraMap, GlobalTheory.UnitaryHeckeBaseChange.adeleConj_algebraMap]
    rfl
  have c1 := continuous_conjAd (E := E)
  have c2 : Continuous (GlobalTheory.UnitaryHeckeBaseChange.adeleConj (maximalRealSubfield E) E) :=
    @continuous_adeleMap E E _ _ _ _ (GlobalTheory.IndefiniteRowSideFullHecke.UnitaryHeckeCharacterIdele.conj (maximalRealSubfield E) E).toRingEquiv.toRingHom.toAlgebra
  have i1 : ∀ (y : InfiniteAdeleRing E) (z : FiniteAdeleRing (𝓞 E) E), (conjAd E (y, z)).1 = (conjAd E (y, 0)).1 :=
    fun _ _ => rfl
  have i2 : ∀ (y : InfiniteAdeleRing E) (z : FiniteAdeleRing (𝓞 E) E),
      (GlobalTheory.UnitaryHeckeBaseChange.adeleConj (maximalRealSubfield E) E (y, z)).1 =
        (GlobalTheory.UnitaryHeckeBaseChange.adeleConj (maximalRealSubfield E) E (y, 0)).1 := fun _ _ => rfl
  have f1 : ∀ (y : InfiniteAdeleRing E) (z : FiniteAdeleRing (𝓞 E) E), (conjAd E (y, z)).2 = (conjAd E (0, z)).2 :=
    fun _ _ => rfl
  have f2 : ∀ (y : InfiniteAdeleRing E) (z : FiniteAdeleRing (𝓞 E) E),
      (GlobalTheory.UnitaryHeckeBaseChange.adeleConj (maximalRealSubfield E) E (y, z)).2 =
        (GlobalTheory.UnitaryHeckeBaseChange.adeleConj (maximalRealSubfield E) E (0, z)).2 := fun _ _ => rfl
  refine Prod.ext ?_ ?_
  · refine (i1 x.1 x.2).trans ((congrFun ((InfiniteAdeleRing.denseRange_algebraMap E).equalizer
      (continuous_fst.comp (c1.comp (Continuous.prodMk_left (0 : FiniteAdeleRing (𝓞 E) E))))
      (continuous_fst.comp (c2.comp (Continuous.prodMk_left (0 : FiniteAdeleRing (𝓞 E) E))))
      (funext fun k => ?_)) x.1).trans (i2 x.1 x.2).symm)
    have := congrArg Prod.fst (key k)
    exact (i1 _ _).symm.trans (this.trans (i2 _ _))
  · refine (f1 x.1 x.2).trans ((congrFun ((GlobalTheory.AdeleCharTwist.denseRange_fin (F := E)).equalizer
      (continuous_snd.comp (c1.comp (Continuous.prodMk_right (0 : InfiniteAdeleRing E))))
      (continuous_snd.comp (c2.comp (Continuous.prodMk_right (0 : InfiniteAdeleRing E))))
      (funext fun k => ?_)) x.2).trans (f2 x.1 x.2).symm)
    have := congrArg Prod.snd (key k)
    exact (f1 _ _).symm.trans (this.trans (f2 _ _))
end GlobalTheory.HeightCounting.Blocks
