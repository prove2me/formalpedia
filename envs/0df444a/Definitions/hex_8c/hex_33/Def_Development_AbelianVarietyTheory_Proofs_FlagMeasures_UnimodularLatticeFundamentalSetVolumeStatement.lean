-- Prove2me | Definitions.hex_8c.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnimodularLatticeFundamentalSetVolumeStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnimodularLatticeFundamentalSetVolumeStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T12:16:21.239617+00:00
-- url     : https://prove2.me/theorems/8c33996e-bcd5-5275-a90b-7da7a4ce86ac
-- title:
--   Unimodular Lattice Fundamental Set Volume Statement
-- statement:
--   Definitions and structural lemmas for Unimodular Lattice Fundamental Set Volume Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UnimodularLatticeFundamentalSetVolumeStatement.lean

import Mathlib
import Definitions.hex_2e.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnimodularLatticeFundamentalSetVolume
import Mathlib
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_ef.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsNormalFormStabilizerMeasure
import Definitions.hex_d9.hex_95.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsFundOne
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


