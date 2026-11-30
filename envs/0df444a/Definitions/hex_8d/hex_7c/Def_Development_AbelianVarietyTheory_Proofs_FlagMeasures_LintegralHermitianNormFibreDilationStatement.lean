-- Prove2me | Definitions.hex_8d.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LintegralHermitianNormFibreDilationStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_LintegralHermitianNormFibreDilationStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T12:36:27.880046+00:00
-- url     : https://prove2.me/theorems/8d7c156c-010c-5b29-b0ca-49d47cfbc91a
-- title:
--   Lintegral Hermitian Norm Fibre Dilation Statement
-- statement:
--   Definitions and structural lemmas for Lintegral Hermitian Norm Fibre Dilation Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LintegralHermitianNormFibreDilationStatement.lean

import Mathlib
import Definitions.hex_97.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LintegralHermitianNormFibreDilation
import Mathlib
import Definitions.hex_a1.hex_b1.Def_Formalism_LocalRingCardinality_DataCD
import Definitions.hex_82.hex_b3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GenusMassVolumes
import Definitions.hex_59.hex_9e.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_PerpendicularEmbedding
import Definitions.hex_29.hex_33.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ContinuousMatrixEntryAbsSum
import Definitions.hex_6d.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CdScaleIsTrueScale
import Definitions.hex_26.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GaugeUnfold
import Definitions.hex_b9.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ContinuousGaussSp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.PerpendicularEmbedding GlobalTheory.CompactDualQuot GlobalTheory.GaugeQuot GlobalTheory.Mem.Vol.Scale
open scoped ENNReal NNReal


