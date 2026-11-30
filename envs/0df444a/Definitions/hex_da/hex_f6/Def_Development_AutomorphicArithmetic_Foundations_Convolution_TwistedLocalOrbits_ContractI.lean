-- Prove2me | Definitions.hex_da.hex_f6.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_ContractI
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_ContractI
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T15:30:38.389933+00:00
-- url     : https://prove2.me/theorems/daf69f59-b8fb-4b8f-a49b-6f39eb526b29
-- title:
--   Contract I
-- statement:
--   Definitions and structural lemmas for Contract I, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/TwistedLocalOrbits/ContractI.lean

import Definitions.hex_96.hex_d4.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_HoweSpace
import Definitions.hex_a0.hex_c8.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_ContractRow
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel Matrix GlobalTheory.IndefiniteRowSideFullHecke.IwahoriDoubleCosets UpperTheory.ConvolutionTheory.Loc
section
variable {E : Type} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E] {n : ℕ}
end


