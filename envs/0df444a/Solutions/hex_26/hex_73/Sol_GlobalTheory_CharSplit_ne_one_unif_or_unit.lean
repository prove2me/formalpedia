-- Prove2me | solution 1 for GlobalTheory.CharSplit.ne_one_unif_or_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T20:19:34.140988+00:00
-- url     : https://prove2.me/submissions/8068be76-84cc-4312-bb05-961b537f0e01

import Mathlib
import Definitions.hex_76.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScaledBoxRadiiAtEntry
import Definitions.hex_51.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NontrivialCharacterUniformizerOrUnit
import Theorems.hex_2e.hex_fd.Thm_GlobalTheory_CharSplit_exists_zpow_mul_unit
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix GlobalTheory.SplitFlip GlobalTheory.FullRankCoinv GlobalTheory.RankCoinv GlobalTheory.NormalCore
open GlobalTheory GlobalTheory.CharSplit
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.CharSplit
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] (ν : kˣ →* ℂˣ) (ϖ : kˣ), IsUnif ϖ → ν ≠ 1 →
    ν ϖ ≠ 1 ∨ ∃ u : kˣ, valuation k (u : k) = 1 ∧ ν u ≠ 1 := by
  intro k _ _ _ _ ν ϖ hϖ hν
  by_contra h
  push_neg at h
  obtain ⟨h1, h2⟩ := h
  apply hν
  ext1 x
  obtain ⟨m, u, hu, rfl⟩ := exists_zpow_mul_unit hϖ x
  rw [map_mul, map_zpow, h1, h2 u hu, _root_.one_zpow, one_mul, MonoidHom.one_apply]
end GlobalTheory.CharSplit
