-- Prove2me | solution 2 for GlobalTheory.BCT.CtLevel.ctMu_hecke
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:13:31.196485+00:00
-- url     : https://prove2.me/submissions/5386ffc6-2735-45bb-841e-5bdade80076a

import Mathlib
import Definitions.hex_83.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DgMatOne
import Definitions.hex_1c.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOpenConjStableSubgroupOfSplitLevelStatement
import Definitions.hex_f2.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLevelBlockLevelsSplitPlaceStatement
import Definitions.hex_06.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockLevelsEqIntegralGLOfUnramifiedStatement
import Definitions.hex_f7.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockUpperTimesUnipotentMulBlockDiagonalStatement
import Definitions.hex_21.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarIntegralNormalizedIntegralMatricesTwoSidedMuStatement
import Definitions.hex_5f.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsHalfBlockDetIntegralGLInvariantStatement
import Definitions.hex_5c.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasCompactSupportTwistedConstantTermSplitPlaceStatement
import Definitions.hex_a5.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedConstantTermSplitPlaceRegularStatement
import Definitions.hex_83.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemULOfSplit
import Theorems.hex_cd.hex_26.Thm_GlobalTheory_BCT_CtLevel_ctMu_inv
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_f0.hex_7e.Thm_GlobalTheory_T_blockLevels_eq_integralGL_of_unramified
import Theorems.hex_87.hex_8a.Thm_GlobalTheory_T_exists_open_conjStable_subgroup_of_splitLevel
import Theorems.hex_05.hex_e8.Thm_GlobalTheory_T_hasCompactSupport_twistedConstantTermSplitPlace
import Theorems.hex_2e.hex_eb.Thm_GlobalTheory_T_isLevel_blockLevels_splitPlace
import Theorems.hex_8b.hex_8a.Thm_GlobalTheory_T_twistedConstantTermSplitPlace_regular


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT GlobalTheory.BCT.CtLevel
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.BCT GlobalTheory.BCT.CtLevel
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace GlobalTheory.BCT.CtLevel
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E], Unr E → ∀ (n a : ℕ) (ha : a ≤ n) (w : Pl E), IsSplitAt w → ∀ (μ : (w.adicCompletion E)ˣ →* ℂˣ), IsOpen {x | μ x = 1} → ∀ K' : Subgroup (UL n w), IsLevel (MonoidHom.id _) (KL n w) K' → ∃ (K₁ : Subgroup (GLw a w)) (K₂ : Subgroup (GLw (n - a) w)), IsLevel (thL a w) (GlobalTheory.LFun.KGL w a) K₁ ∧ IsLevel (thL (n - a) w) (GlobalTheory.LFun.KGL w (n - a)) K₂ ∧ ((K' = KL n w ∧ ∀ u ∈ (GlobalTheory.LFun.KGL w 1), μ (GeneralLinearGroup.det u) = 1) → K₁ = GlobalTheory.LFun.KGL w a ∧ K₂ = GlobalTheory.LFun.KGL w (n - a)) ∧ ∀ f, IsHecke K' f → IsHecke (K₁.prod K₂) (ctMu (Nat.add_sub_cancel' ha) w μ f) ∧ ((∀ y, f y ≠ 0 → y.1.val.charpoly.Separable) → RegAt2 a (n - a) w (ctMu (Nat.add_sub_cancel' ha) w μ f)) := by
  intro E _ _ _ _ n a ha w hw μ hμ K' hK'
  obtain ⟨N, hNo, hNK, hNn, hNf⟩ := GlobalTheory.T.exists_open_conjStable_subgroup_of_splitLevel E n w K' hw hK'
  have hlev := GlobalTheory.T.isLevel_blockLevels_splitPlace E a (n - a) n (Nat.add_sub_cancel' ha) w N μ hw hNo hμ
  refine ⟨lev₁ (Nat.add_sub_cancel' ha) w N μ, lev₂ (Nat.add_sub_cancel' ha) w N μ, hlev.1, hlev.2, ?_,
    fun f hf => ⟨⟨GlobalTheory.T.hasCompactSupport_twistedConstantTermSplitPlace E a (n - a) n _ w μ f hw hf.1, fun k hk m =>
      ctMu_inv _ w hw N K' μ f hf hNK hNn k hk m⟩, GlobalTheory.T.twistedConstantTermSplitPlace_regular E a (n - a) n _ w μ f hw⟩⟩
  rintro ⟨hK'e, hμ1⟩
  rw [hNf hK'e]
  exact GlobalTheory.T.blockLevels_eq_integralGL_of_unramified E a (n - a) n _ w μ hμ1
end GlobalTheory.BCT.CtLevel
