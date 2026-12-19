-- Prove2me | Definitions.hex_55.hex_2c.Def_Development_AutomorphicArithmetic_TwistedTraces_FiniteDimensionalEigenspaceInfFixedCompactOpen
-- name    : Development_AutomorphicArithmetic_TwistedTraces_FiniteDimensionalEigenspaceInfFixedCompactOpen
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-19T02:09:24.802479+00:00
-- url     : https://prove2.me/theorems/552cc55a-bce2-50e6-b194-231462e30313
-- title:
--   Finite Dimensional Eigenspace Inf Fixed Compact Open
-- statement:
--   Definitions and structural lemmas for Finite Dimensional Eigenspace Inf Fixed Compact Open, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/TwistedTraces/FiniteDimensionalEigenspaceInfFixedCompactOpen.lean

import Definitions.hex_e6.hex_ec.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_OfinProd
import Definitions.hex_69.hex_43.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_EigAdm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain Filter GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.CuspidalSpectrum GlobalTheory.IndefiniteRowSideFullHecke.IwahoriDoubleCosets GlobalTheory.PRep Formalism.BasicNotions GlobalTheory.CuspRep GlobalTheory.SmGL PositivityTheory.Rg.Tf.Core PositivityTheory.Rg.Tf.Geo UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.GM UpperTheory.ConvolutionTheory.C
open scoped Classical


