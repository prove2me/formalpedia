-- Prove2me | Definitions.hex_eb.hex_27.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_CapHCMem
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_CapHCMem
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-19T01:55:56.813388+00:00
-- url     : https://prove2.me/theorems/eb27dad7-4ee2-5a0e-8113-fc0fb6b2e3a2
-- title:
--   Cap HCMem
-- statement:
--   Definitions and structural lemmas for Cap HCMem, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/CentreSplitting/CapHCMem.lean

import Definitions.hex_03.hex_77.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_DefsObj
import Definitions.hex_5d.hex_cf.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_HarishChandraProjQuantumDetEqProd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.CuspidalSpectrum
open GlobalTheory.CuspRep (CuspSub GA Af Ad finGL locGL)
open UpperTheory.ConvolutionTheory.C UpperTheory.ConvolutionTheory.Dp UpperTheory.V


