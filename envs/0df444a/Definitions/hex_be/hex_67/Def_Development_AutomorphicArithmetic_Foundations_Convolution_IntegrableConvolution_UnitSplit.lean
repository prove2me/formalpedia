-- Prove2me | Definitions.hex_be.hex_67.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_UnitSplit
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_UnitSplit
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-19T01:01:00.210803+00:00
-- url     : https://prove2.me/theorems/be671ed0-d889-54d3-b13c-5302f2500854
-- title:
--   Unit Split
-- statement:
--   Definitions and structural lemmas for Unit Split, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/IntegrableConvolution/UnitSplit.lean

import Mathlib
import Definitions.hex_33.hex_5f.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_ThickFrames
import Definitions.hex_4a.hex_21.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_MatchProd
import Definitions.hex_22.hex_97.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_SplitLoc
import Definitions.hex_f0.hex_89.Def_GroundTheory_GlobalFields_KummerTheory_Splitting
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField IsDedekindDomain
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.AutomorphicForm GroundTheory.Global GroundTheory.Global.SemiLocal
open PositivityTheory.Rg.Tf.Geo
namespace UpperTheory.ConvolutionTheory.L1
section Group
variable {G : Type} [Group G] [MeasurableSpace G]
end Group
end UpperTheory.ConvolutionTheory.L1


