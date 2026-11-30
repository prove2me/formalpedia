-- Prove2me | Definitions.hex_21.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmHermitianTraceFormIntegral
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmHermitianTraceFormIntegral
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T01:26:47.128999+00:00
-- url     : https://prove2.me/theorems/213abbe5-80db-5115-b7af-5a83c3f22384
-- title:
--   Cm Hermitian Trace Form Integral
-- statement:
--   Definitions and structural lemmas for Cm Hermitian Trace Form Integral, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CmHermitianTraceFormIntegral.lean

import Mathlib
import Definitions.hex_85.hex_1a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsHolFormConst_58064b724eb41eb4
import Definitions.hex_c0.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_PolarisationModuleIndex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CMVal GlobalTheory.RealMult
namespace GlobalTheory.PolGen
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
end GlobalTheory.PolGen


