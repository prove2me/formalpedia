-- Prove2me | solution 1 for GlobalTheory.ExpTie.lIncl_of_models
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-19T07:16:10.150422+00:00
-- url     : https://prove2.me/submissions/a7f1710a-f342-4c42-8025-1124a7a68508

import Mathlib
import Definitions.hex_36.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SumExpSt
import Definitions.hex_41.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExpoFrobIndep
import Definitions.hex_11.hex_cf.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_CorollaryOfParamsSevenLinkageAlt
import Definitions.hex_42.hex_86.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_WeightBounds
import Definitions.hex_7c.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimePowerLatticeInclusionOfLocalModels
import Theorems.hex_a4.hex_52.Thm_Formalism_CohomologicalDescent_Down7_inclusion_w_seven_real_holds
import Theorems.hex_2f.hex_bb.Thm_Formalism_CohomologicalDescent_Down_hL
import Theorems.hex_f1.hex_ab.Thm_Formalism_CohomologicalDescent_ShortWeightBounds_inclusion_w_seven_real_holds
import Theorems.hex_b9.hex_82.Thm_Formalism_CohomologicalDescent_ShortWeightBounds_weight_inputs_of_linkage_holds
import Theorems.hex_4b.hex_ab.Thm_Formalism_CohomologicalDescent_Top_inclusion_w_seven_real_holds
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_fa.hex_47.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hX
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_09.hex_08.Thm_GlobalTheory_expo_frob_indep


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Pj GlobalTheory.BigTop GlobalTheory.BigOn GlobalTheory.ExpTie Formalism.CohomologicalDescent.LogSmallConstantBounds Formalism.CohomologicalDescent.ShortWeightBounds
open GlobalTheory GlobalTheory.ExpTie
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.ExpTie
theorem _root_.solution : ∀ (K : Type) [Field K] [NumberField K] [StarRing K] (G : Type) [Group G] [Fintype G] (Pl0 : Type) (B : BlockDat K G Pl0) (ℓ : Lvl K G) (Z : Submodule K B.S.Forms) (w : HeightOneSpectrum (𝓞 K)) (ι : Type) [Fintype ι] [DecidableEq ι] (P : Par) (W : Wts ι), NumOk P W → (Formalism.EigenvalueLevelCeiling.plc w).Prime → W.WRange P (Formalism.EigenvalueLevelCeiling.plc w) → ∀ (fr : ℕ → ι → ι) (cj : ℕ → ι → Bool) (I : Type) (X : I → HidaSetting ι P.Nr W.lam), Covers B ℓ Z w X → (∀ i, ¬ IsUnit ((Formalism.EigenvalueLevelCeiling.plc w : ℕ) : (X i).O) ∧ WInputsLink P (reFr W fr cj) (X i) (Formalism.EigenvalueLevelCeiling.plc w)) → LIncl B ℓ Z w (W.coarseWeightBound P (Formalism.EigenvalueLevelCeiling.plc w)) := by
  intro K _ _ _ G _ _ Pl0 B ℓ Z w ι _ _ P W hN hl hR fr cj I X hC hX
  obtain ⟨hH, hL, hW, -⟩ := hN
  obtain ⟨hW', hJ⟩ := GlobalTheory.expo_frob_indep P hH hL ι W hW fr cj
  have hEq := hJ _ hl hR
  apply hC
  intro i
  obtain ⟨hu, hLk⟩ := hX i
  have hWI := Formalism.CohomologicalDescent.ShortWeightBounds.weight_inputs_of_linkage_holds P hH hL ι (reFr W fr cj) hW' _ (X i) hl hR.1 hLk
  have h := (Formalism.CohomologicalDescent.Top.inclusion_w_seven_real_holds P hH hL ι (reFr W fr cj) hW' _ (X i) hl hu hR.1 hWI).1
  unfold reFr at h
  rw [hEq] at h
  exact h
end GlobalTheory.ExpTie
