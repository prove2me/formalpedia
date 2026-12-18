-- Prove2me | solution 1 for GlobalTheory.ThK.LemF.evZeroInfLaw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-18T03:23:35.667626+00:00
-- url     : https://prove2.me/submissions/0828a837-4004-4414-a0c6-edf0d836a753

import Mathlib
import Definitions.hex_7d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocPart
import Definitions.hex_1a.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneSecondVariableStatement
import Definitions.hex_91.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFinPartNeZero
import Definitions.hex_42.hex_68.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CompactUnitaryPreservesPolynomialFock
import Definitions.hex_32.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvalZeroInfiniteLawOfHyp
import Theorems.hex_21.hex_0b.Thm_GlobalTheory_ThK_LemF_pure_smul_inf
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good
import Theorems.hex_54.hex_a6.Thm_Formalism_L2_GlobalTheoryTheory_HLatOps_Iso_good
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_f5.hex_63.Thm_GlobalTheory_AbLaw_FromCube_weil
import Theorems.hex_3a.hex_47.Thm_GlobalTheory_AdelicHaarPure_finPart
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_1e.hex_60.Thm_GlobalTheory_BigNZ_Fam_std
import Theorems.hex_72.hex_cf.Thm_GlobalTheory_ConeMeasV_pure_mem_schA
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_4b.hex_2a.Thm_GlobalTheory_EvZeroInf_eq_of_pure_eq
import Theorems.hex_ef.hex_d6.Thm_GlobalTheory_EvZeroInf_finPart_add
import Theorems.hex_4d.hex_97.Thm_GlobalTheory_FinFibre_mul_mem
import Theorems.hex_86.hex_84.Thm_GlobalTheory_FockCompactW_exists_op_of_UAt
import Theorems.hex_51.hex_17.Thm_GlobalTheory_FunObj_SquareTriple_of_forall
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_8b.hex_04.Thm_GlobalTheory_Mem_PosDirichlet_congr
import Theorems.hex_e2.hex_f1.Thm_GlobalTheory_OddRank_vac
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_61.hex_a1.Thm_GlobalTheory_RealWeil_Sm_good
import Theorems.hex_a2.hex_e9.Thm_GlobalTheory_StdFrames_LeAt_congr
import Theorems.hex_f3.hex_f2.Thm_GlobalTheory_T_adapted_plane_second_variable
import Theorems.hex_73.hex_b7.Thm_GlobalTheory_TensUniq_pure_mem_schA
import Theorems.hex_d2.hex_ba.Thm_GlobalTheory_ThK_acts_locOpInf
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_97.hex_99.Thm_GlobalTheory_WeylFourier_pure_mem_schA
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.EvZeroInf
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.LemF
namespace GlobalTheory.ThK.LemF
theorem _root_.solution : GlobalTheory.FunPr.Hypotheses₂ → EvZeroInfLaw := by
  intro hP F E _ _ _ _ _ σ B n d X W M χX χW om r s r' s' hPair d₁ W₁ H' i₀ i₁ M₁ om₁ r₁ s₁ hAd hPair₁ e hev ei ev hloc
    g hg t h₁ m hL hm hh₁ u hu huI f
  have hM := hPair.good
  have hM₁ := hPair₁.good
  have hSB : ∀ v, M.vac v ∈ SB _ := fun v => (hM.vac v).1
  have hSB₁ : ∀ v, M₁.vac v ∈ SB _ := fun v => (hM₁.vac v).1
  have hpure : ∀ f, pure f M.vac ∈ schA F _ := fun f => GlobalTheory.TensUniq.pure_mem_schA f _ hSB hM.std
  have hpure₁ : ∀ f, pure f M₁.vac ∈ schA F _ := fun f => GlobalTheory.TensUniq.pure_mem_schA f _ hSB₁ hM₁.std
  have hrest : ∀ f : SInf F (Fin n × Fin d), Rest (evI F) (⇑f) (finPart M.vac) :=
    fun f => ⟨fun x z hz => finPart_add _ x z hz, hpure f⟩
  have hrest₁ : ∀ f : SInf F (Fin n × Fin d₁), Rest (evI F) (⇑f) (finPart M₁.vac) :=
    fun f => ⟨fun x z hz => finPart_add _ x z hz, hpure₁ f⟩
  have he : ∀ f, e (pure f M.vac) = pure (ei f) M₁.vac := by
    intro f
    rw [hloc.2.2 f M.vac hSB (Filter.Eventually.of_forall fun _ => rfl)]
    congr 1
    funext v
    exact (hloc.2.1 v).1
  have hcancel : ∀ g g' : SInf F (Fin n × Fin d₁), pure g M₁.vac = pure g' M₁.vac → g = g' :=
    eq_of_pure_eq _ (fun v => (hM₁.vac v).2.1) hM₁.std
  have hx2 : u * m ∈ UAt σ W (evI F) := (UAtSub σ W (evI F)).mul_mem huI hm
  obtain ⟨T, hT⟩ := GlobalTheory.FockCompactW.exists_op_of_UAt hPair.base.std hPair.weil (g, u * m) hg hx2
  obtain ⟨T₁, hT₁⟩ := GlobalTheory.FockCompactW.exists_op_of_UAt hPair₁.base.std hPair₁.weil (g, h₁) hg hh₁
  have hA : om (g, u * m) (pure f M.vac) = pure (locOpInf (om (g, u * m)) f) M.vac :=
    acts_locOpInf ⟨T f, hT f⟩ _ (hrest f)
  have hA₁ : om₁ (g, h₁) (pure (ei f) M₁.vac) = pure (locOpInf (om₁ (g, h₁)) (ei f)) M₁.vac :=
    acts_locOpInf ⟨T₁ (ei f), hT₁ (ei f)⟩ _ (hrest₁ (ei f))
  have hK := GlobalTheory.T.adapted_plane_second_variable hP F E σ B n d X W M χX χW om r s r' s' hPair d₁ W₁ H' i₀ i₁ M₁ om₁ r₁ s₁ hAd hPair₁ e hev
    g t h₁ m hL u hu (pure f M.vac) (hpure f)
  apply hcancel
  rw [pure_smul_inf, ← he, ← hA, hK, he, hA₁]
  rfl
end GlobalTheory.ThK.LemF
