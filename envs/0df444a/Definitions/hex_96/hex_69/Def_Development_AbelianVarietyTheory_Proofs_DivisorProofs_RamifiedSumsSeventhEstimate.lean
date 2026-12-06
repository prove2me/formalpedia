-- Prove2me | Definitions.hex_96.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RamifiedSumsSeventhEstimate
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_RamifiedSumsSeventhEstimate
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-05T21:13:28.199201+00:00
-- url     : https://prove2.me/theorems/96698495-7075-5726-8d2d-57e1ea8c0f4d
-- title:
--   Ramified Sums Seventh Estimate
-- statement:
--   Definitions and structural lemmas for Ramified Sums Seventh Estimate, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RamifiedSumsSeventhEstimate.lean

import Mathlib
import Definitions.hex_b7.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TwistedPlaceChoiceLiesOverPair
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain Formalism.L2.Indef Formalism.L2.Indef.Tree GlobalTheory.BigTop GlobalTheory.BigTop.Fun
noncomputable section
namespace GlobalTheory.BigTop.Fun.RamSum
section Norms
variable {F : Type} [Field F] [NumberField F]
end Norms
end GlobalTheory.BigTop.Fun.RamSum
namespace GlobalTheory.BigTop.Fun
open RamSum
end GlobalTheory.BigTop.Fun


