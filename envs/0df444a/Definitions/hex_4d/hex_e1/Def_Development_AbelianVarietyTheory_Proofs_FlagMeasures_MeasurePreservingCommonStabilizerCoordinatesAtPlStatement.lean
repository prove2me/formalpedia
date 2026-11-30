-- Prove2me | Definitions.hex_4d.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurePreservingCommonStabilizerCoordinatesAtPlStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurePreservingCommonStabilizerCoordinatesAtPlStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T11:15:39.970057+00:00
-- url     : https://prove2.me/theorems/4de1c4f1-fa18-5fcc-a895-a7cd2c824c9b
-- title:
--   Measure Preserving Common Stabilizer Coordinates At Pl Statement
-- statement:
--   Definitions and structural lemmas for Measure Preserving Common Stabilizer Coordinates At Pl Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MeasurePreservingCommonStabilizerCoordinatesAtPlStatement.lean

import Mathlib
import Definitions.hex_ba.hex_98.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurePreservingCommonStabilizerCoordinatesAtPl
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


