-- Prove2me | Definitions.hex_95.hex_e3.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TraceSplitting_PickInf
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_TraceSplitting_PickInf
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-19T02:33:22.317765+00:00
-- url     : https://prove2.me/theorems/95e36faf-45d2-5c4f-aaac-9eae2f1ffd5a
-- title:
--   Pick Inf
-- statement:
--   Definitions and structural lemmas for Pick Inf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/TraceSplitting/PickInf.lean

import Mathlib
import Definitions.hex_57.hex_83.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TraceSplitting_SplitStable
import Definitions.hex_d2.hex_25.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_TensSmooth
import Definitions.hex_b5.hex_1b.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_InfSplit
import Definitions.hex_ab.hex_50.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_ArchBasic
import Definitions.hex_c6.hex_ec.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_BumpEx
import Definitions.hex_54.hex_3b.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_ArchSlotEx
import Definitions.hex_08.hex_87.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_IntPow
import Definitions.hex_68.hex_68.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_AmpSlot
import Definitions.hex_29.hex_2c.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_PairPosition
import Theorems.hex_5e.hex_6f.Thm_Formalism_FourierDecayAlt_P_LEx1_L1
import Theorems.hex_ff.hex_81.Thm_Formalism_FourierDecayAlt_P_LEx2_L1
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField IsDedekindDomain Filter
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.CuspidalSpectrum GroundTheory.Global GroundTheory.Global.SemiLocal
open PositivityTheory.Rg.Tf.Core PositivityTheory.Rg.Tf.Geo UpperTheory.ConvolutionTheory.C UpperTheory.ConvolutionTheory.L1
open scoped ComplexConjugate


