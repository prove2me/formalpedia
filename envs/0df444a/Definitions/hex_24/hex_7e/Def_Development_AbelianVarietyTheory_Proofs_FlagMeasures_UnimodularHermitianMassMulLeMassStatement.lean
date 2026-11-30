-- Prove2me | Definitions.hex_24.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnimodularHermitianMassMulLeMassStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnimodularHermitianMassMulLeMassStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T15:02:23.643662+00:00
-- url     : https://prove2.me/theorems/247e21c6-64c9-5e6d-85f1-a7b941f8c4e2
-- title:
--   Unimodular Hermitian Mass Mul Le Mass Statement
-- statement:
--   Definitions and structural lemmas for Unimodular Hermitian Mass Mul Le Mass Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UnimodularHermitianMassMulLeMassStatement.lean

import Mathlib
import Definitions.hex_34.hex_28.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnimodularHermitianMassMulLeMass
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


