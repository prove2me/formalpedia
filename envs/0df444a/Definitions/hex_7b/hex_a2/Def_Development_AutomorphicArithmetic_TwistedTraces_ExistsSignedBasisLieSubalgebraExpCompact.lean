-- Prove2me | Definitions.hex_7b.hex_a2.Def_Development_AutomorphicArithmetic_TwistedTraces_ExistsSignedBasisLieSubalgebraExpCompact
-- name    : Development_AutomorphicArithmetic_TwistedTraces_ExistsSignedBasisLieSubalgebraExpCompact
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-19T00:43:36.997612+00:00
-- url     : https://prove2.me/theorems/7ba2afc8-7068-534f-ba15-a8c86e575a5d
-- title:
--   Exists Signed Basis Lie Subalgebra Exp Compact
-- statement:
--   Definitions and structural lemmas for Exists Signed Basis Lie Subalgebra Exp Compact, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/TwistedTraces/ExistsSignedBasisLieSubalgebraExpCompact.lean

import Definitions.hex_0f.hex_c5.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_CuspidalMultiplicityOneTotallyComplex
import Definitions.hex_ea.hex_4a.Def_Development_AutomorphicArithmetic_TwistedTraces_ExistsSignedOrthonormalBasisOfIsCompl
import Definitions.hex_e1.hex_3b.Def_Development_AutomorphicArithmetic_TwistedTraces_TrFormDefiniteOnArchSkewArchHerm
import Definitions.hex_97.hex_96.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStableCartan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.CuspidalSpectrum UpperTheory.ConvolutionTheory.C Polynomial Topology
attribute [local instance 100] LieRing.ofAssociativeRing


