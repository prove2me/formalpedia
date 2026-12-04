-- Prove2me | Definitions.hex_fb.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableCpowDiscr
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableCpowDiscr
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T09:31:00.372286+00:00
-- url     : https://prove2.me/theorems/fb4650b5-dcd9-512c-b574-b83b6b5bb9c6
-- title:
--   Differentiable Cpow Discr
-- statement:
--   Definitions and structural lemmas for Differentiable Cpow Discr, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DifferentiableCpowDiscr.lean

import Mathlib
import Definitions.hex_d0.hex_25.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EventuallyEqOfIsPreconnected
import Definitions.hex_c1.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RamificationIdxEqOneOfIsSquare
import Definitions.hex_d6.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckeRatioPosOfPublished
import Definitions.hex_a8.hex_26.Def_GroundTheory_GlobalFields_TateThesis_DedekindContinuation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.LFun GlobalTheory.HeckeOne Filter Topology
open Formalism.L2.Host (aboveF)
open Formalism.MainNotions.SchurIrreducible (IsSplit IsUnram)
open GroundTheory.Global Complex
namespace GlobalTheory.EtaEven
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
end GlobalTheory.EtaEven
end


