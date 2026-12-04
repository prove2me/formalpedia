-- Prove2me | solution 1 for GlobalTheory.Pst.SumParam.wdAt_sumRep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T09:56:34.748212+00:00
-- url     : https://prove2.me/submissions/f3aac8a7-2409-4f3b-88fd-c4f35fca9581

import Mathlib
import Definitions.hex_30.hex_10.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaMod
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_e0.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalFilDR
import Definitions.hex_20.hex_21.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CharpolyWeilDelignePotSemistableEnlargeCoefficie
import Definitions.hex_d0.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsPotentiallySemistableCoefficientFieldEnlarge
import Definitions.hex_16.hex_53.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PotSemistableParameterBlockSumEqDirectSumStatement
import Definitions.hex_39.hex_26.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeilDeligneParamAboveLDirectSumPotSemistable
import Theorems.hex_5f.hex_01.Thm_GlobalTheory_Pst_SumParam_mapRep_comp
import Theorems.hex_51.hex_b9.Thm_GlobalTheory_Pst_SumParam_mapRep_sumRep
import Theorems.hex_bc.hex_43.Thm_GlobalTheory_Pst_SumParam_wdPst_enlarge
import Theorems.hex_a4.hex_f8.Thm_GlobalTheory_Pst_SumParam_wdPst_sumRep
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_c3.hex_70.Thm_Formalism_HC_HostRaw_ActsAs_unique
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_27.hex_07.Thm_Formalism_IndefR_NX_IsThOf_unique
import Theorems.hex_81.hex_cb.Thm_Formalism_L2_Host_ActsAs_unique
import Theorems.hex_c8.hex_64.Thm_Formalism_L2_NC_HC_At_unique
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_77.hex_b2.Thm_GlobalTheory_CMVal_ExpAt_unique
import Theorems.hex_c8.hex_b5.Thm_GlobalTheory_CMVal_IsHeckeL_unique
import Theorems.hex_bf.hex_2a.Thm_GlobalTheory_CMVal_IsLatSum_unique
import Theorems.hex_f3.hex_1c.Thm_GlobalTheory_CMVal_IsToricSum_unique
import Theorems.hex_2b.hex_e4.Thm_GlobalTheory_CuspRep_CG_HasSat_unique
import Theorems.hex_42.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_unique
import Theorems.hex_b9.hex_18.Thm_GlobalTheory_HeckeGal_IsLAdicOf_unique
import Theorems.hex_4f.hex_41.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FactorSeriesSupport_IsPowLabel_unique
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_a3.hex_2c.Thm_GlobalTheory_LFun_HasSatGL_unique
import Theorems.hex_f6.hex_57.Thm_GlobalTheory_LFun_IsCont_unique
import Theorems.hex_25.hex_08.Thm_GlobalTheory_LFun_IsSatVecGL_unique
import Theorems.hex_a1.hex_9e.Thm_GlobalTheory_LGrp_HasGJValue_unique
import Theorems.hex_d3.hex_30.Thm_GlobalTheory_LGrp_HasGJ_unique
import Theorems.hex_52.hex_17.Thm_GlobalTheory_LocGL_IsCosocle_unique
import Theorems.hex_1d.hex_75.Thm_GlobalTheory_LocGL_IsLSeg_unique
import Theorems.hex_0c.hex_4f.Thm_GlobalTheory_LocGL_IsSocle_unique
import Theorems.hex_ac.hex_e8.Thm_GlobalTheory_LocGL_IsZSeg_unique
import Theorems.hex_5d.hex_03.Thm_GlobalTheory_LocLanglands_HasExponent_unique
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_2d.hex_f1.Thm_GlobalTheory_MemLoc_CrisUnique_unique
import Theorems.hex_60.hex_19.Thm_GlobalTheory_PstExt_isPst_enlarge
import Theorems.hex_3e.hex_4a.Thm_GlobalTheory_Pst_IsInduced_unique
import Theorems.hex_54.hex_7e.Thm_GlobalTheory_Pst_IsModel_unique
import Theorems.hex_cd.hex_55.Thm_GlobalTheory_Pst_SumOneField_wdPst_sumRep
import Theorems.hex_9f.hex_c3.Thm_GlobalTheory_Pst_wdAt_of_isPstAt
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_4e.hex_57.Thm_GlobalTheory_WeilM_IsTilde_unique


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT NumberField IsDedekindDomain Polynomial GlobalTheory.HeightCounting GlobalTheory.RowTie GlobalTheory.SplitRead GlobalTheory.NPin
open Formalism.BasicNotions.Loc
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.Pst GlobalTheory.Pst.SumParam
open GlobalTheory.Pst GlobalTheory.WeilDeligne Module
namespace GlobalTheory.Pst.SumParam
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P), Nonempty (LocTied l P AI) → ∀ (ι : Om l ≃+* ℂ) (E Ω : Type) [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] (A : ValuationSubring Ω) (w : HeightOneSpectrum (𝓞 E)) (O : Type) [CommRing O] [Algebra ℤ_[l] O] [TopologicalSpace O] (Bw : LocBridge l E Ω (Dec (F := E) A) O) (h : IsPlaceOver A w) (hj : GlobalTheory.Pst.Induces Bw) (a b : ℕ) (r : ↥(Dec (F := E) A) →* GL (Fin a) (Om l)) (r' : ↥(Dec (F := E) A) →* GL (Fin b) (Om l)), GlobalTheory.Pst.IsPstAt P Bw r → GlobalTheory.Pst.IsPstAt P Bw r' → GlobalTheory.Pst.IsPstAt P Bw (Formalism.MainNotions.SumRepresentations.At.sumRep r r') → GlobalTheory.Pst.wdAt P ι Bw h hj (Formalism.MainNotions.SumRepresentations.At.sumRep r r') = (GlobalTheory.Pst.wdAt P ι Bw h hj r).lpSum (GlobalTheory.Pst.wdAt P ι Bw h hj r') := by
  intro l _ P AI _ ι E Ω _ _ _ _ _ A w O _ _ _ Bw h hj a b r r' hr hr' hs
  obtain ⟨L₁, r₁, hm₁, hp₁, e₁⟩ := wdAt_of_isPstAt ι Bw h hj hr
  obtain ⟨L₂, r₂, hm₂, hp₂, e₂⟩ := wdAt_of_isPstAt ι Bw h hj hr'
  obtain ⟨L₃, r₃, hm₃, hp₃, e₃⟩ := wdAt_of_isPstAt ι Bw h hj hs
  haveI := L₁.2; haveI := L₂.2; haveI := L₃.2
  let L : FinExt l := ⟨L₁.1 ⊔ L₂.1 ⊔ L₃.1, inferInstance⟩
  have h₁ : L₁.1 ≤ L.1 := le_sup_left.trans le_sup_left
  have h₂ : L₂.1 ≤ L.1 := le_sup_right.trans le_sup_left
  have h₃ : L₃.1 ≤ L.1 := le_sup_right
  have hc : ∀ {K : FinExt l} (hK : K.1 ≤ L.1),
      (algebraMap ↥L.1 (Om l)).comp (IntermediateField.inclusion hK).toRingHom = algebraMap ↥K.1 (Om l) :=
    fun _ => RingHom.ext fun _ => rfl
  have key : mapRep (IntermediateField.inclusion h₃).toRingHom r₃ =
      Formalism.MainNotions.SumRepresentations.At.sumRep (mapRep (IntermediateField.inclusion h₁).toRingHom r₁)
        (mapRep (IntermediateField.inclusion h₂).toRingHom r₂) := by
    refine IsModel.unique Bw (r := Formalism.MainNotions.SumRepresentations.At.sumRep r r') (LL' := L)
      ⟨hm₃.1.trans h₃, by rw [mapRep_comp, hc, hm₃.2]⟩ ⟨hm₁.1.trans h₁, ?_⟩
    rw [mapRep_sumRep, mapRep_comp, mapRep_comp, hc, hc, hm₁.2, hm₂.2]
  have q₁ := GlobalTheory.PstExt.isPst_enlarge P Bw h₁ r₁ hp₁
  have q₂ := GlobalTheory.PstExt.isPst_enlarge P Bw h₂ r₂ hp₂
  have q₃ := GlobalTheory.PstExt.isPst_enlarge P Bw h₃ r₃ hp₃
  rw [e₁, e₂, e₃, ← wdPst_enlarge P ι Bw h hj h₁ r₁ hp₁ q₁, ← wdPst_enlarge P ι Bw h hj h₂ r₂ hp₂ q₂,
    ← wdPst_enlarge P ι Bw h hj h₃ r₃ hp₃ q₃]
  rw [key] at q₃ ⊢
  exact wdPst_sumRep P ι Bw h hj _ _ q₁ q₂ q₃
end GlobalTheory.Pst.SumParam
