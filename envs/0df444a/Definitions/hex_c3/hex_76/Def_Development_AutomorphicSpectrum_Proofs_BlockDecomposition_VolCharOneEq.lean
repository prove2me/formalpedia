-- Prove2me | Definitions.hex_c3.hex_76.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_VolCharOneEq
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_VolCharOneEq
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T18:50:13.783149+00:00
-- url     : https://prove2.me/theorems/c376eb6b-b48e-5ae0-84fd-d797c7edf16e
-- title:
--   Vol Char One Eq
-- statement:
--   Definitions and structural lemmas for Vol Char One Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/VolCharOneEq.lean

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
namespace GlobalTheory.CompanionTheory.EpsteinVol
end GlobalTheory.CompanionTheory.EpsteinVol


