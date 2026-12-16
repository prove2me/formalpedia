-- Prove2me | Definitions.hex_3b.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemSpanOfChernClassesOfRootsEqZeroStatement
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemSpanOfChernClassesOfRootsEqZeroStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T22:26:34.901836+00:00
-- url     : https://prove2.me/theorems/3b256464-f1cb-5ef0-b14a-3dbf8d01ea7d
-- title:
--   Mem Span Of Chern Classes Of Roots Eq Zero Statement
-- statement:
--   Definitions and structural lemmas for Mem Span Of Chern Classes Of Roots Eq Zero Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemSpanOfChernClassesOfRootsEqZeroStatement.lean

import Mathlib
import Definitions.hex_87.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemSpanOfChernClassesOfRootsEqZero
import Mathlib
import Definitions.hex_e7.hex_19.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RootToFlag
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.GoodMetric GlobalTheory.LieBase GlobalTheory.GrassTop
open Classical


