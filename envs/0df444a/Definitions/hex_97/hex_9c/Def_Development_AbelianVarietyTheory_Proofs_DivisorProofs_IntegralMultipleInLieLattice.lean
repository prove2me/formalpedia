-- Prove2me | Definitions.hex_97.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralMultipleInLieLattice
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralMultipleInLieLattice
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T09:36:39.946455+00:00
-- url     : https://prove2.me/theorems/979c9e40-91a4-41ca-8762-62545c41536b
-- title:
--   Integral Multiple In Lie Lattice
-- statement:
--   Definitions and structural lemmas for Integral Multiple In Lie Lattice, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralMultipleInLieLattice.lean

import Mathlib
import Definitions.hex_3a.hex_bb.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EmbGLMemRealSU_dd53fabb718cd1c0
import Definitions.hex_b0.hex_49.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_Signature
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.SUVol ReciprocityTheory.ChartRestriction.G.FD
namespace GlobalTheory.DenClear
variable {E : Type} [Field E] [NumberField E]
variable [IsCMField E]
end GlobalTheory.DenClear


