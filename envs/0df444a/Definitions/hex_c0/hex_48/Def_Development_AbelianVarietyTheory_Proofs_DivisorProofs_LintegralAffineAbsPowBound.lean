-- Prove2me | Definitions.hex_c0.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralAffineAbsPowBound
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralAffineAbsPowBound
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T11:08:16.743795+00:00
-- url     : https://prove2.me/theorems/c048b995-308b-506c-802f-0e8ae0e14d51
-- title:
--   Lintegral Affine Abs Pow Bound
-- statement:
--   Definitions and structural lemmas for Lintegral Affine Abs Pow Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LintegralAffineAbsPowBound.lean

import Mathlib
import Definitions.hex_ce.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndicatorIntMMemSB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.SplitWeil GlobalTheory.SplitFlip GlobalTheory.KSplit Classical
open scoped ENNReal
namespace GlobalTheory.KSplit
section OneVar
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
end OneVar
end GlobalTheory.KSplit


