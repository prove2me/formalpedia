-- Prove2me | Definitions.hex_76.hex_9b.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_ElemMatch
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_ElemMatch
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T16:13:06.335128+00:00
-- url     : https://prove2.me/theorems/769b5988-c716-5a20-afe2-ab19dcfeab6d
-- title:
--   Elem Match
-- statement:
--   Definitions and structural lemmas for Elem Match, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/TwistedLocalOrbits/ElemMatch.lean

import Definitions.hex_28.hex_ba.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_Match
import Definitions.hex_d9.hex_80.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_Bridge
import Definitions.hex_71.hex_1b.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_ConjDesc
import Definitions.hex_f0.hex_b0.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_NormInj
import Definitions.hex_01.hex_e1.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_SgIterateEqSelf
import Definitions.hex_da.hex_f6.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_ContractI
import Definitions.hex_63.hex_8d.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_StrictNormal
import Definitions.hex_9a.hex_1a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_UnitNorm
import Definitions.hex_1d.hex_21.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IwahoriProjSurjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.IndefiniteRowSideFullHecke.IwahoriDoubleCosets PositivityTheory.Rg.Tf.Loc UpperTheory.ConvolutionTheory.Loc
section One
open GlobalTheory.SmGL hiding iwahori
variable {E : Type} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E] {n : ℕ}
end One
section Two
open GlobalTheory.SmGL hiding iwahori
variable {k E : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra k E] [ValuativeExtension k E] {n : ℕ}
end Two


