-- Prove2me | Definitions.hex_b0.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUniformiserAtIffAdicCompletionIsUnifAt
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUniformiserAtIffAdicCompletionIsUnifAt
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T13:11:42.937055+00:00
-- url     : https://prove2.me/theorems/b00e646d-533d-578f-8fe9-6b9162f4af92
-- title:
--   Is Uniformiser At Iff Adic Completion Is Unif At
-- statement:
--   Definitions and structural lemmas for Is Uniformiser At Iff Adic Completion Is Unif At, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsUniformiserAtIffAdicCompletionIsUnifAt.lean

import Definitions.hex_6f.hex_69.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsTransport
import Definitions.hex_5d.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsEqOfNatCastMulMem_7c3df9e4aa44986b
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.LatVal Neutral.B1
open scoped nonZeroDivisors
noncomputable section
namespace GlobalTheory.UnifVal
variable {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))
end GlobalTheory.UnifVal


