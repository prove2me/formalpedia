-- Prove2me | Definitions.hex_a1.hex_45.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RealisationMemStandardMiddleSpaceStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_RealisationMemStandardMiddleSpaceStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T12:25:28.796051+00:00
-- url     : https://prove2.me/theorems/a14589cb-4456-5aa8-b4cb-a3a5e9684c58
-- title:
--   Realisation Mem Standard Middle Space Statement
-- statement:
--   Definitions and structural lemmas for Realisation Mem Standard Middle Space Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RealisationMemStandardMiddleSpaceStatement.lean

import Mathlib
import Definitions.hex_60.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RealisationMemStandardMiddleSpace
import Mathlib
import Definitions.hex_07.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AtPBijective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp GlobalTheory.DegVol
open scoped Pointwise ENNReal Classical
open GlobalTheory.DegVol.RefCov


