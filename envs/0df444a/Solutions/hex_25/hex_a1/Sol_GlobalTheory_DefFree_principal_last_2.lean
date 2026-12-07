-- Prove2me | solution 2 for GlobalTheory.DefFree.principal_last
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:48:41.871745+00:00
-- url     : https://prove2.me/submissions/fbd894b9-b407-4ddf-ad37-0a401c375efe

import Mathlib
import Definitions.hex_99.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FactTypePrime
import Definitions.hex_be.hex_18.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryGroupAdelicClassesViaFiniteAdelicPartStatement
import Definitions.hex_25.hex_76.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RealPointActsLinearlyOnMultiplicityValuesPosDefStatement
import Definitions.hex_8f.hex_72.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsCoefficientSpaceDualDiscreteSeriesModelPosStatement
import Definitions.hex_78.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsMultiplicityMapPrescribedValueDefiniteStatement
import Definitions.hex_3b.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FinrankEqCardMulAndTraceEqZeroOfFreeValuesStatement
import Definitions.hex_3e.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EqOneOfFiniteOrderUnipotentReductionLargePrimeStatement
import Definitions.hex_1d.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsOfFinOrderOfConjMemSelfDualLatticeStabilizerStatement
import Definitions.hex_a0.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsDefiniteSelfDualOfBaseFramePosDefStatement
import Definitions.hex_39.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FreeMonoidAlgebraOfCharacterVanishesOffOneStatement
import Definitions.hex_15.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CardMulFinrankSubgroupEigenspaceOfTraceVanishesStatement
import Definitions.hex_db.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsGenericSeriesSquarefreeLabelsStatement
import Definitions.hex_64.hex_70.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GoodProjectorCoeffEqProdAtTwoTypePrimesStatement
import Definitions.hex_1b.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LevelsReadOnProductPrimeFieldGLStatement
import Definitions.hex_91.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RangeLevelIdempotentProductAndCentralProductStatement
import Definitions.hex_6a.hex_86.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TypePrimeLargeAndOneModSixteenQDStatement
import Definitions.hex_43.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RowsOfLevelOnObjects
import Definitions.hex_76.hex_49.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UpperLeftBlockEqSubmatrixOfRankEq
import Definitions.hex_c7.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GoodTupleProjectorIsProjCentral
import Definitions.hex_bc.hex_ee.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_GreenSeriesSt
import Definitions.hex_28.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FamPSizesRecord
import Definitions.hex_9d.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteSmoothIrreducible
import Definitions.hex_da.hex_d8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__GreenCuspidalIff_7e75138a724f7143
import Definitions.hex_ff.hex_51.Def_Formalism_LocalToGlobal_Divisibility_DefGroupLemmas
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_ea.hex_2a.Def_Development_AutomorphicArithmetic_ExponentialBounds_BadShareWin
import Definitions.hex_7c.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsNilpotentSubOneOfFullBlockUnipotent
import Theorems.hex_ad.hex_47.Thm_GlobalTheory_DefFree_principal_count
import Theorems.hex_d0.hex_4e.Thm_GlobalTheory_DefFree_posDef_last
import Theorems.hex_d7.hex_45.Thm_GlobalTheory_DefFree_allPlus_last
import Theorems.hex_26.hex_3f.Thm_GlobalTheory_DefFree_unimod_last
import Theorems.hex_56.hex_e4.Thm_GlobalTheory_DefFree_levFn_eq_one_chainMember_flags_trivial
import Theorems.hex_59.hex_3e.Thm_GlobalTheory_DefFree_fixed_last
import Theorems.hex_ee.hex_9c.Thm_GlobalTheory_DefFree_gam_last
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_38.hex_0c.Thm_Formalism_HC_Der_cm
import Theorems.hex_9b.hex_c8.Thm_Formalism_L2_Col_CoefPk_finrank_pos
import Theorems.hex_5d.hex_49.Thm_Formalism_L2_DIV_class_set_finite
import Theorems.hex_f9.hex_6c.Thm_Formalism_L2_NT_IsTeich_injective
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_c5.hex_1a.Thm_GlobalTheory_DefFree_coe_finU
import Theorems.hex_d2.hex_ca.Thm_GlobalTheory_DefLift_AllPlus_finite_smooth_irreducible
import Theorems.hex_27.hex_1a.Thm_GlobalTheory_DefLift_AllPlus_gram
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_6b.hex_aa.Thm_GlobalTheory_GeoActRoad_levelLiftsExist_gridVertexSpaces
import Theorems.hex_10.hex_27.Thm_GlobalTheory_IsSaturatedSubmodule_inf
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_0a.hex_02.Thm_GlobalTheory_SepPoints_MeetsFibres_inf
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Cx Formalism.IndefR.Links
open Formalism.IndefR.Datum (InfFam)
open GlobalTheory.DefLift GlobalTheory.IndefiniteRowSideFullHecke.DegreeClassification Polynomial
open scoped TensorProduct
open GlobalTheory GlobalTheory.DefFree
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {R : RealDat D A Ks} {F : Face D A}
namespace GlobalTheory.DefFree
theorem _root_.solution (h : HidaSetting R F) (hbig : ∀ k, Module.finrank ℚ D.host.E * D.R.r + 1 < D.host.g k) {i : Fin D.R.m}
    (hi : (i : ℕ) + 1 = D.R.m) : PrincipalCount R i ∧ Module.finrank ℂ (R.HW i (sg0 D A)).H = dK R i ∧
      ∀ g : G, g ≠ 1 → UnipAt R (R.eG g) → LinearMap.trace ℂ _ (R.gW i (sg0 D A) g) = 0 := by
  have hM := allPlus_last h hi
  haveI hfin : Finite (Cls R i) := class_set_finite _ _ D.sp.cm ℂ _ _ _ _ _ (unimod_last h hi).1 (unimod_last h hi).2
  haveI : Finite (Cl D.sp.cm (Wc D i).gram (lev D.sp.cm (Wc D i).gram (R.βW i) (flag1L (R.datWp i R.triv)))) := hfin
  haveI hne : Nonempty (Cls R i) := ⟨clsOf R i 1⟩
  obtain ⟨h1, h2, h3⟩ := principal_count (θ := R.θ) (R.MW i (sg0 D A)) (β := R.βW i) (L := R.datWp i R.triv) h.models.inf
    (D.sp.W_sig _) (fun τ => Or.inl (posDef_last hi τ)) hM (fun x => (levFn_eq_one_chainMember_flags_trivial i x).1) (gam_last h hbig hi)
  have hfd := fun τ => (GlobalTheory.DefLift.AllPlus.finite_smooth_irreducible D _ _ _ hM τ).1
  have hρ : 1 ≤ dimRho R i := by
    refine Finset.prod_pos (f := fun ρ => Module.finrank ℂ ((R.MW i (sg0 D A)).H ρ)) fun τ _ => ?_
    haveI := hfd τ
    haveI := ((R.MW i (sg0 D A)).ds τ).2.1
    exact Module.finrank_pos
  have hK : dK R i = Nat.card (Cls R i) * dimRho R i := h2
  obtain ⟨e1, e2, -⟩ := h.models.HW i (sg0 D A)
  refine ⟨⟨hfin, hne, gam_last h hbig hi, hfd, hρ, h1, hK, ?_⟩, ?_, fun g hg hn => ?_⟩
  · rw [hK]; exact Nat.mul_pos Nat.card_pos hρ
  · rw [dK, ← e2, LinearMap.finrank_range_of_inj e1]
  · have hl := GlobalTheory.GeoActRoad.levelLiftsExist_gridVertexSpaces h.lev i (R.eG g)
    refine h3 _ _ e1 e2 _ hl.choose (fun x v y => ?_) fun y e => hg ?_
    · rw [h.models.gW]
      show actG0 _ _ _ _ _ y = _
      unfold actG0
      rw [dif_pos hl, levChi, (levFn_eq_one_chainMember_flags_trivial i _).2, Units.val_one, inv_one, one_mul]
    · have hk := hl.choose_spec
      have := fixed_last h hbig hi (finU _ y) (finU _ hl.choose) hk.2.1 (by rw [coe_finU, hk.2.2]; exact hn)
        (by rw [← map_mul]; exact e)
      rw [coe_finU, hk.2.2] at this
      exact R.eG.injective (this.trans (map_one _).symm)
end GlobalTheory.DefFree
