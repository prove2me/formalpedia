-- Prove2me | Definitions.hex_47.hex_56.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JacquetWordMultiplicityAdditiveJordanHolder
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_JacquetWordMultiplicityAdditiveJordanHolder
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T05:44:13.431612+00:00
-- url     : https://prove2.me/theorems/4756a169-1160-59f2-93a4-cbc636ff2e3a
-- title:
--   Jacquet Word Multiplicity Additive Jordan Holder
-- statement:
--   Definitions and structural lemmas for Jacquet Word Multiplicity Additive Jordan Holder, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/JacquetWordMultiplicityAdditiveJordanHolder.lean

import Mathlib
import Definitions.hex_e8.hex_39.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InstAddCommGroupTwo
import Definitions.hex_cd.hex_df.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JacquetModuleMapInjectiveOfInjectiveStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.SmGL.Exponents GlobalTheory.JHMult ValuativeRel
namespace GlobalTheory.SmGL.Exponents.Additive
section General
variable {F G V W : Type} [Field F] [Group G] [AddCommGroup V] [Module F V]
  [AddCommGroup W] [Module F W]
end General
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {n : ℕ} {V W U : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup U] [Module ℂ U]
end GlobalTheory.SmGL.Exponents.Additive


