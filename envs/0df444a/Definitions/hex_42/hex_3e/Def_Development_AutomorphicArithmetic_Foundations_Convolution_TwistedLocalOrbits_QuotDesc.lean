-- Prove2me | Definitions.hex_42.hex_3e.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_QuotDesc
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_QuotDesc
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T15:31:31.459131+00:00
-- url     : https://prove2.me/theorems/423ef11b-be53-5a1a-81d2-d09b6be158db
-- title:
--   Quot Desc
-- statement:
--   Definitions and structural lemmas for Quot Desc, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/TwistedLocalOrbits/QuotDesc.lean

import Definitions.hex_28.hex_ba.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_Match
import Definitions.hex_8b.hex_30.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsBruhatFunctionOfClosedEmbedding
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.IndefiniteRowSideFullHecke.IwahoriDoubleCosets PositivityTheory.Rg.Tf.Loc UpperTheory.ConvolutionTheory.Loc
open scoped ENNReal NNReal Pointwise
namespace UpperTheory.ConvolutionTheory.Loc
section Meas
variable {G T : Type} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
  [Group T] [MeasurableSpace T] [MeasurableInv T] {i : T →* G}
  {μG : Measure G} [μG.IsMulLeftInvariant] [SFinite μG] {μT : Measure T} [SFinite μT] [μT.IsInvInvariant]
variable {H : Type} [Group H] [MeasurableSpace H] [MeasurableMul₂ H] [MeasurableInv H] {μH : Measure H} [μH.IsMulLeftInvariant] [SFinite μH]
end Meas
end UpperTheory.ConvolutionTheory.Loc


