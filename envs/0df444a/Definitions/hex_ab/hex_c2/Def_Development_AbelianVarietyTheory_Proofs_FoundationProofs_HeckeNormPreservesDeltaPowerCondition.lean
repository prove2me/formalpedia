-- Prove2me | Definitions.hex_ab.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeNormPreservesDeltaPowerCondition
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeNormPreservesDeltaPowerCondition
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T11:38:50.811879+00:00
-- url     : https://prove2.me/theorems/abc2e842-de57-40b6-9949-d1833266b584
-- title:
--   Hecke Norm Preserves Delta Power Condition
-- statement:
--   Definitions and structural lemmas for Hecke Norm Preserves Delta Power Condition, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeckeNormPreservesDeltaPowerCondition.lean

import Mathlib
import Definitions.hex_6c.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsRootOfIsAlgClosed
import Definitions.hex_ea.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EeProd
import Definitions.hex_c0.hex_df.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeNormGamma1PrimePowInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.KZ GlobalTheory.CyclotomicQExpansion GlobalTheory.Glue
open scoped MatrixGroups
namespace GlobalTheory.NormDelta
def conjM (γ : SL(2, ℤ)) (l : ℕ) (j k B : ℤ) (hB : (l : ℤ) * B = γ 0 1 + j * γ 1 1 - k * (γ 0 0 + j * γ 1 0)) : SL(2, ℤ) :=
  ⟨!![γ 0 0 + j * γ 1 0, B; l * γ 1 0, γ 1 1 - k * γ 1 0], by
    have hd := γ.2
    rw [Matrix.det_fin_two] at hd
    rw [Matrix.det_fin_two_of]
    change γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 at hd
    linear_combination hd - γ 1 0 * hB⟩
end GlobalTheory.NormDelta


