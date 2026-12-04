-- Prove2me | solution 1 for GlobalTheory.CharSplit.exists_zpow_mul_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T18:32:21.974023+00:00
-- url     : https://prove2.me/submissions/7f43a45e-b0c6-4cf4-ae1f-e7e0f4356f79

import Mathlib
import Definitions.hex_76.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScaledBoxRadiiAtEntry
import Definitions.hex_51.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NontrivialCharacterUniformizerOrUnit
import Theorems.hex_6e.hex_a5.Thm_GlobalTheory_CharSplit_valuation_eq_zpow_unif
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_32.hex_b3.Thm_GlobalTheory_FinWeil_IsHeis_ne_zero
import Theorems.hex_b9.hex_f6.Thm_GlobalTheory_LFun_Converges_ne_zero
import Theorems.hex_92.hex_4d.Thm_GlobalTheory_LFun_IsParamVec_ne_zero
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.LFun.val_mul



set_option autoImplicit false
open ValuativeRel Matrix GlobalTheory.SplitFlip GlobalTheory.FullRankCoinv GlobalTheory.RankCoinv GlobalTheory.NormalCore
open GlobalTheory GlobalTheory.CharSplit
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.CharSplit
theorem _root_.solution {ϖ : kˣ} (hϖ : IsUnif ϖ) (x : kˣ) :
    ∃ (m : ℤ) (u : kˣ), valuation k (u : k) = 1 ∧ x = ϖ ^ m * u := by
  obtain ⟨e, he⟩ := valuation_eq_zpow_unif hϖ x
  refine ⟨e, ϖ ^ (-e) * x, ?_, by group⟩
  have h0 : valuation k (ϖ : k) ^ e ≠ 0 := zpow_ne_zero _ ((Valuation.ne_zero_iff _).2 ϖ.ne_zero)
  rw [Units.val_mul, Units.val_zpow_eq_zpow_val, map_mul, map_zpow₀, he, _root_.zpow_neg]
  exact inv_mul_cancel₀ h0
end GlobalTheory.CharSplit
