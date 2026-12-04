-- Prove2me | Definitions.hex_74.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StarDetMulDetMem
-- name    : Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StarDetMulDetMem
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T10:55:44.749395+00:00
-- url     : https://prove2.me/theorems/74bd7a52-9e89-595f-9ba5-f07335548038
-- title:
--   Star Det Mul Det Mem
-- statement:
--   Definitions and structural lemmas for Star Det Mul Det Mem, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/StarDetMulDetMem.lean

import Mathlib
import Definitions.hex_06.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MaxVSpanSingleton
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.MainNotions GlobalTheory.CharVal GlobalTheory.IndefiniteRowSideFullHecke.CharacterValuation
open Matrix
noncomputable section
namespace GlobalTheory.DetSelfDual
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
end GlobalTheory.DetSelfDual


