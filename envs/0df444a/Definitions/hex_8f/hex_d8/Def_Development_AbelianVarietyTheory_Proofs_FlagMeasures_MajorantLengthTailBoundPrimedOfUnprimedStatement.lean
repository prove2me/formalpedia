-- Prove2me | Definitions.hex_8f.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MajorantLengthTailBoundPrimedOfUnprimedStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_MajorantLengthTailBoundPrimedOfUnprimedStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T15:05:06.316526+00:00
-- url     : https://prove2.me/theorems/8fd81830-43c6-5074-8bdb-615472f5ce54
-- title:
--   Majorant Length Tail Bound Primed Of Unprimed Statement
-- statement:
--   Definitions and structural lemmas for Majorant Length Tail Bound Primed Of Unprimed Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MajorantLengthTailBoundPrimedOfUnprimedStatement.lean

import Mathlib
import Definitions.hex_51.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MajorantLengthTailBoundPrimedOfUnprimed
import Definitions.hex_c2.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OnePlaceKF
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_83.hex_ba.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LeadMinorK
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_97.hex_af.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_DegVand
import Definitions.hex_ef.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsNormalFormStabilizerMeasure
import Definitions.hex_31.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MomAllP
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport GlobalTheory.CellAmp GlobalTheory.Amp GlobalTheory.TypeAsm Formalism.BasicNotions Formalism.MainNotions.S Formalism.QuantumDeterminants Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal


