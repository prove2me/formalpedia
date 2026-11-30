-- Prove2me | Definitions.hex_c4.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StabilizerHermitianLatticeOfDeepStarCongruenceStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_StabilizerHermitianLatticeOfDeepStarCongruenceStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T13:21:01.901062+00:00
-- url     : https://prove2.me/theorems/c4296c5c-f62b-5cf8-938d-a94318563c03
-- title:
--   Stabilizer Hermitian Lattice Of Deep Star Congruence Statement
-- statement:
--   Definitions and structural lemmas for Stabilizer Hermitian Lattice Of Deep Star Congruence Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/StabilizerHermitianLatticeOfDeepStarCongruenceStatement.lean

import Mathlib
import Definitions.hex_67.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StabilizerHermitianLatticeOfDeepStarCongruence
import Mathlib
import Definitions.hex_cf.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FlagPairDefinitePartLattice
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt
open scoped Pointwise ENNReal Classical


