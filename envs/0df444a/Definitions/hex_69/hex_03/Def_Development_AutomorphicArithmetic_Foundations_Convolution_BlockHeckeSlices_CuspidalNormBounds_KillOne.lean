-- Prove2me | Definitions.hex_69.hex_03.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_CuspidalNormBounds_KillOne
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_CuspidalNormBounds_KillOne
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-19T03:05:32.943431+00:00
-- url     : https://prove2.me/theorems/690387e7-0332-5d5b-b00d-530e0818fcbc
-- title:
--   Kill One
-- statement:
--   Definitions and structural lemmas for Kill One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/BlockHeckeSlices/CuspidalNormBounds/KillOne.lean

import Definitions.hex_a7.hex_2a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_SliceShift
import Definitions.hex_62.hex_e5.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_CommuteCenterRtInfGL
import Definitions.hex_e0.hex_0b.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_CuspidalNormBounds_AbsKill
import Definitions.hex_d2.hex_82.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PolynomialCoefficientBounds_ExistsFinMap
import Definitions.hex_1c.hex_7c.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CoeffProdOneAdd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
noncomputable section
namespace UpperTheory.ConvolutionTheory.BW
open GlobalTheory.CuspRep PositivityTheory.Rg.Fx UpperTheory.V.Cm
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {S : Set (Pl E)} {n : ℕ}
end UpperTheory.ConvolutionTheory.BW


