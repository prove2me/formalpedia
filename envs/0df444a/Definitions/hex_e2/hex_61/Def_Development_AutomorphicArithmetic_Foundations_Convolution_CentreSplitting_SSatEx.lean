-- Prove2me | Definitions.hex_e2.hex_61.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_SSatEx
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_SSatEx
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-19T02:20:51.452477+00:00
-- url     : https://prove2.me/theorems/e261a453-5ff5-50b2-bdc0-d7c2db98f8dc
-- title:
--   SSat Ex
-- statement:
--   Definitions and structural lemmas for SSat Ex, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/CentreSplitting/SSatEx.lean

import Definitions.hex_78.hex_04.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_ExCusp
import Definitions.hex_7f.hex_7d.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_LocEmb
import Definitions.hex_ad.hex_97.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_FixedDense
import Definitions.hex_0a.hex_3d.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_SatIff
import Definitions.hex_16.hex_87.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_TsphVec
import Definitions.hex_1f.hex_95.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_RhoLoc
import Definitions.hex_fa.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalSatakeAlmostAll
import Definitions.hex_aa.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasSatakeGLOfIsSatVecGL
import Definitions.hex_0d.hex_5b.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_SatakeEigenvalues
import Definitions.hex_03.hex_77.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_DefsObj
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


