-- Prove2me | Definitions.hex_b7.hex_13.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwasawaParabolicUnitary
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwasawaParabolicUnitary
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T13:21:02.436624+00:00
-- url     : https://prove2.me/theorems/b713f9f8-3314-5be2-8e03-c48b04915dcf
-- title:
--   Iwasawa Parabolic Unitary
-- statement:
--   Definitions and structural lemmas for Iwasawa Parabolic Unitary, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IwasawaParabolicUnitary.lean

import Mathlib
import Definitions.hex_12.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrderedCechToCatCochainsOneApplyValueAtSubset
import Definitions.hex_52.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwasawaUnitaryUpperTriangular
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset MeasureTheory
open scoped ContDiff ComplexConjugate InnerProductSpace
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
open PositivityTheory.RgTw (Mat)
open GlobalTheory.CompanionTheory.GLK (e1 e2 f1)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace GlobalTheory.CompanionTheory.ModelS
end GlobalTheory.CompanionTheory.ModelS


