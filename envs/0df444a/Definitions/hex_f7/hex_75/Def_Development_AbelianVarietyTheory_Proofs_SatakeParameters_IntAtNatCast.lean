-- Prove2me | Definitions.hex_f7.hex_75.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntAtNatCast
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntAtNatCast
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T10:03:54.395898+00:00
-- url     : https://prove2.me/theorems/f775e744-101a-57a7-93c4-1b997b31ce31
-- title:
--   Int At Nat Cast
-- statement:
--   Definitions and structural lemmas for Int At Nat Cast, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IntAtNatCast.lean

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.Col Formalism.HermitianLatticesTheory Formalism.BasicNotions Formalism.L2.DIV
namespace GlobalTheory.GO.ChRoot
section Loc
variable {E : Type} [Field E] [NumberField E] {P : HeightOneSpectrum (𝓞 E)}
variable [StarRing E]
end Loc
end GlobalTheory.GO.ChRoot


