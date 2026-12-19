-- Prove2me | Definitions.hex_cb.hex_fc.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TraceSplitting_FdFixed
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_TraceSplitting_FdFixed
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-19T03:04:47.899869+00:00
-- url     : https://prove2.me/theorems/cbfc44c9-582f-554f-9d23-af76b2f4c647
-- title:
--   Fd Fixed
-- statement:
--   Definitions and structural lemmas for Fd Fixed, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/TraceSplitting/FdFixed.lean

import Mathlib
import Definitions.hex_94.hex_c6.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TraceSplitting_NormCharSplit
import Definitions.hex_fb.hex_96.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_TwistY
import Definitions.hex_74.hex_7a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_EigBasic
import Definitions.hex_b7.hex_92.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_ExistsPowerSums
import Definitions.hex_65.hex_b3.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_HasFinTraceSmul
import Definitions.hex_6a.hex_da.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TraceSplitting_UnitTrace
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
open MeasureTheory NumberField IsDedekindDomain Filter
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.CuspidalSpectrum GroundTheory.Global GroundTheory.Global.SemiLocal
open PositivityTheory.Rg.Tf.Core PositivityTheory.Rg.Tf.Geo UpperTheory.ConvolutionTheory.C UpperTheory.ConvolutionTheory.L1 Formalism.BasicNotions GlobalTheory.PRep GlobalTheory.CuspRep GlobalTheory.SmGL GlobalTheory.IndefiniteRowSideFullHecke.IwahoriDoubleCosets
open scoped Classical


