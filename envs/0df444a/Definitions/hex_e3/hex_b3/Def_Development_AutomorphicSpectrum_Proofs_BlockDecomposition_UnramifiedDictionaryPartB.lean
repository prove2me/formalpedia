-- Prove2me | Definitions.hex_e3.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedDictionaryPartB
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedDictionaryPartB
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T11:07:14.018881+00:00
-- url     : https://prove2.me/theorems/e3b3dda4-3274-41b9-b497-d3b54d492675
-- title:
--   Unramified Dictionary Part B
-- statement:
--   Definitions and structural lemmas for Unramified Dictionary Part B, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnramifiedDictionaryPartB.lean

import Mathlib
import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_41.hex_30.Def_GroundTheory_LocalFields_Integers
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel PositivityTheory.Rg.Tf.Loc
namespace GlobalTheory.CompanionTheory.Unram
section Local
variable (E : Type) [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
end Local
section Ext
variable (k E : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra k E] [ValuativeExtension k E] [FiniteDimensional k E]
variable {k E}
end Ext
end GlobalTheory.CompanionTheory.Unram


