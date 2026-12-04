-- Prove2me | Definitions.hex_5a.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaSubValueZeroRapidDecayStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaSubValueZeroRapidDecayStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T21:54:03.464051+00:00
-- url     : https://prove2.me/theorems/5afe166a-1c8d-5b7c-bf9d-da5ab1a79a09
-- title:
--   Theta Sub Value Zero Rapid Decay Statement
-- statement:
--   Definitions and structural lemmas for Theta Sub Value Zero Rapid Decay Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ThetaSubValueZeroRapidDecayStatement.lean

import Mathlib
import Definitions.hex_d0.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaSubValueZeroRapidDecay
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


