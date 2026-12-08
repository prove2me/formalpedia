-- Prove2me | Definitions.hex_36.hex_74.Def_EffectiveFaltingsCosets_ExplicitWith
-- name    : EffectiveFaltingsCosets_ExplicitWith
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T12:02:50.937934+00:00
-- url     : https://prove2.me/theorems/36748b8e-3a49-56af-968e-dfc8e210b044
-- title:
--   Explicit effective bound
-- statement:
--   A Prop on a function $V$: all iterates of the jump are computable and bounded by Ackermann values, addition laws exist, and off-cosets statements hold with iterates of $V$.
-- source:
--   alpo.ge/statements_only, EffectiveFaltingsCosets.lean:412

import Mathlib
import Definitions.hex_81.hex_a8.Def_Common_Arithmetic_VojtaInequality_EffectiveForm_jump
import Definitions.hex_a0.hex_06.Def_EffectiveFaltingsCosets_AbelianSetting_AdditionLawsExist
import Definitions.hex_4b.hex_08.Def_EffectiveFaltingsCosets_AbelianSetting_OffCosetsWith
import Definitions.hex_6c.hex_ad.Def_EffectiveFaltingsCosets_Corollaries_LogCotangent_CosetListWith
import Definitions.hex_b1.hex_8a.Def_EffectiveFaltingsCosets_Corollaries_LogCotangent_CosetsUniform

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace EffectiveFaltingsCosets

def ExplicitWith (V : ℕ → ℕ) : Prop :=
  (∀ j : ℕ, Computable (Common.Arithmetic.VojtaInequality.EffectiveForm.jump^[j] V)) ∧
  (∀ j b : ℕ, Common.Arithmetic.VojtaInequality.EffectiveForm.jump^[j] V b ≤ ack (12 + j) (b + 5)) ∧
  AbelianSetting.AdditionLawsExist ∧
  (AbelianSetting.OffCosetsWith (Common.Arithmetic.VojtaInequality.EffectiveForm.jump^[5] V) fun g d => Common.Arithmetic.VojtaInequality.EffectiveForm.jump^[5] V (g + d)) ∧
  (Corollaries.LogCotangent.CosetsUniform (Common.Arithmetic.VojtaInequality.EffectiveForm.jump^[4] V) fun g d => Common.Arithmetic.VojtaInequality.EffectiveForm.jump^[4] V (g + d)) ∧
  Corollaries.LogCotangent.CosetListWith (Common.Arithmetic.VojtaInequality.EffectiveForm.jump^[6] V) fun g d => Common.Arithmetic.VojtaInequality.EffectiveForm.jump^[6] V (g + d)


