-- Prove2me | Definitions.hex_26.hex_1d.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_GaussianProducts_CharZero
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_GaussianProducts_CharZero
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-19T00:45:46.324926+00:00
-- url     : https://prove2.me/theorems/261d0a69-938b-5507-8c84-8f14845517d9
-- title:
--   Char Zero
-- statement:
--   Definitions and structural lemmas for Char Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/RealGroupAnalysis/GaussianProducts/CharZero.lean

import Definitions.hex_57.hex_3b.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_GaussianProducts_ExistsRowSec
import Definitions.hex_49.hex_70.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_RealDiff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual GlobalTheory.CuspRep GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.Published GroundTheory.Global GroundTheory.Automorphic.GJMatrix
open UpperTheory.ConvolutionTheory.R2 UpperTheory.ConvolutionTheory.R2.G
open scoped Classical ENNReal nonZeroDivisors


