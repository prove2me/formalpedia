-- Prove2me | Definitions.hex_1a.hex_97.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaCIntNeg
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaCIntNeg
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T18:42:23.591153+00:00
-- url     : https://prove2.me/theorems/1a97b203-7bc6-5829-81b4-5467fa9fc076
-- title:
--   Theta CInt Neg
-- statement:
--   Definitions and structural lemmas for Theta CInt Neg, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ThetaCIntNeg.lean

import Mathlib
import Definitions.hex_c1.hex_da.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_EisensteinSeriesG2_HeisenbergTheta_HeisenbergThetaConstant_ThetaC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix MeasureTheory Filter Topology
open scoped NumberField.AdeleRing
open PositivityTheory.He2M1 GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.GJMatrix IdeleGroup PositivityTheory.RgEis
namespace GlobalTheory.CompanionTheory.AdelicThetaSeries
end GlobalTheory.CompanionTheory.AdelicThetaSeries


