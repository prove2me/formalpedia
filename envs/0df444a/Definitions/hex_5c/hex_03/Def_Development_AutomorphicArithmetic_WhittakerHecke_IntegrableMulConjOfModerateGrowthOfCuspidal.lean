-- Prove2me | Definitions.hex_5c.hex_03.Def_Development_AutomorphicArithmetic_WhittakerHecke_IntegrableMulConjOfModerateGrowthOfCuspidal
-- name    : Development_AutomorphicArithmetic_WhittakerHecke_IntegrableMulConjOfModerateGrowthOfCuspidal
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-19T00:58:24.594106+00:00
-- url     : https://prove2.me/theorems/5c035760-8f08-542f-a20e-9f8eb5252884
-- title:
--   Integrable Mul Conj Of Moderate Growth Of Cuspidal
-- statement:
--   Definitions and structural lemmas for Integrable Mul Conj Of Moderate Growth Of Cuspidal, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/IntegrableMulConjOfModerateGrowthOfCuspidal.lean

import Definitions.hex_9d.hex_b7.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_CapRDefs
import Definitions.hex_2b.hex_98.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_ContinuousLev
import Definitions.hex_2f.hex_fd.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_CuspidalNormBounds_UmgOps
import Definitions.hex_e1.hex_fd.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_CuspidalNormBounds_RapidDecay
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField GlobalTheory.CuspRep GlobalTheory.CompanionTheory.CTFin
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace UpperTheory.ConvolutionTheory.BW


