-- Prove2me | solution 1 for Formalism.L2.SG.Pf.BunEx.Unip.F1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T15:59:55.327727+00:00
-- url     : https://prove2.me/submissions/4fdfaab6-f2fb-4df7-a365-42be7344c2cd

import Mathlib
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_17.hex_c8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_RightRegularIsometricMultiplicative
import Definitions.hex_aa.hex_c6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_RrdStronglyMeasurable
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
import Definitions.hex_2b.hex_f7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_ProjRows
import Definitions.hex_29.hex_ab.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicUnimodularity_ConstructionA
import Definitions.hex_a2.hex_57.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicUnimodularity_ConstructionB
import Definitions.hex_e1.hex_d8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicUnimodularity_ConstructionD
import Definitions.hex_82.hex_99.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_AdIndexEq
import Definitions.hex_1c.hex_46.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeLitG
import Definitions.hex_45.hex_c4.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_UnitaryPointsRankZeroSubsingleton
import Definitions.hex_67.hex_1d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_SettingBlocks
import Definitions.hex_b7.hex_dd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_WuDecayPf
import Definitions.hex_e7.hex_cd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LevelSubgroupCharacterUnitary
import Definitions.hex_1d.hex_9b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_BunExists
import Theorems.hex_d4.hex_77.Thm_Formalism_L2_SG_Pf_BunEx_Unip_smul_span
import Theorems.hex_9d.hex_19.Thm_Formalism_L2_SG_Pf_BunEx_Unip_Zv
import Theorems.hex_1e.hex_9e.Thm_Formalism_L2_SG_Pf_BunEx_Unip_sumSpan
import Theorems.hex_58.hex_5b.Thm_Formalism_L2_SG_Pf_BunEx_Unip_Zleft
import Theorems.hex_a8.hex_df.Thm_Formalism_L2_SG_Pf_BunEx_Unip_exp
import Theorems.hex_1b.hex_4f.Thm_Formalism_L2_SG_Pf_BunEx_Unip_adj
import Theorems.hex_70.hex_74.Thm_Formalism_L2_SG_Pf_BunEx_Unip_mem_Mo_of
import Theorems.hex_ff.hex_98.Thm_Formalism_L2_SG_Pf_BunEx_Unip_span_Mo
import Theorems.hex_5b.hex_d2.Thm_Formalism_L2_SG_Pf_unitaryCongruence_K_sub_mv
import Theorems.hex_b5.hex_c5.Thm_Formalism_L2_SG_Pf_unitaryCongruence_cong_inv
import Theorems.hex_38.hex_7d.Thm_Formalism_L2_SG_Pf_unitaryCongruence_hA_int
import Theorems.hex_5d.hex_19.Thm_Formalism_L2_SG_Pf_unitaryCongruence_mL_Mo
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.Pf.unitaryCongruence Matrix
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.BunEx
open Formalism.L2.SG.Pf.BunEx.Unip
variable {I : AutInst} {g : ℕ} {r k : ℕ} {e0 f0 : Fin r → VA I} {z0 : VA I} {bw bwd : Fin k → VA I}
  {ew : I.E ⊗[I.F] Af I.F}
namespace Formalism.L2.SG.Pf.BunEx.Unip
theorem _root_.solution (h : FH I g e0 f0 z0 bw bwd ew) {x : I.Gf} (hx : x ∈ I.Kset) (hcx : K2cong I g e0 z0 bw x) (b : Fin r) :
    (I.fmat x - 1) *ᵥ f0 b ∈
      Mo I g (Set.range e0 ∪ {z0} ∪ Set.range bw ∪ Set.range bwd ∪ f0 '' {c | b < c}) := by
  have hm := h.mem
  have hcx' := cong_inv I g e0 z0 bw hx hcx
  have hw : (I.fmat x - 1) *ᵥ f0 b ∈ I.Lf := K_sub_mv I hx (hm.1 b).2
  refine mem_Mo_of (exp h _ hw) ?_
  set w := (I.fmat x - 1) *ᵥ f0 b with hwdef
  unfold Rc
  refine add_mem (add_mem (sub_mem (add_mem ?_ ?_) ?_) ?_) ?_
  · exact span_Mo (sumSpan I _ _ _ (fun a _ => hA_int I (hm.1 a).2 hw)
      (fun a _ => Or.inl (Or.inl (Or.inl (Or.inl ⟨a, rfl⟩)))))
  · refine Submodule.sum_mem _ fun a _ => ?_
    by_cases hba : b < a
    · exact span_Mo (smul_span I (hA_int I (hm.1 a).1 hw) (Or.inr ⟨a, hba, rfl⟩))
    · refine mL_Mo I (Zv I g ?_ (hm.1 a).2)
      rw [hwdef, adj]
      refine Zleft I g (hm.1 b).2 ?_ (hcx'.1 a)
      rintro _ ⟨c, hc, rfl⟩
      have hc' : c.1 < a.1 := hc
      have hcb : c ≠ b := fun e => hba (by rw [← e]; exact hc')
      have := (h.gram c b).2.2
      rwa [if_neg hcb, sub_zero] at this
  · exact span_Mo (smul_span I (hA_int I hm.2.1 hw) (Or.inl (Or.inl (Or.inl (Or.inr rfl)))))
  · exact span_Mo (sumSpan I _ _ _ (fun i _ => hA_int I (hm.2.2 i).2 hw)
      (fun i _ => Or.inl (Or.inl (Or.inr ⟨i, rfl⟩))))
  · exact span_Mo (sumSpan I _ _ _ (fun i _ => hA_int I (hm.2.2 i).1 hw)
      (fun i _ => Or.inl (Or.inr ⟨i, rfl⟩)))
end Formalism.L2.SG.Pf.BunEx.Unip
