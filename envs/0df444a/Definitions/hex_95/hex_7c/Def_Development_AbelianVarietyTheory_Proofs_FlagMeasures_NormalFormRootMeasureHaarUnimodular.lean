-- Prove2me | Definitions.hex_95.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormalFormRootMeasureHaarUnimodular
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormalFormRootMeasureHaarUnimodular
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T13:51:55.33708+00:00
-- url     : https://prove2.me/theorems/957cdfe6-94ee-5b00-96a8-b433b52ea49d
-- title:
--   Normal Form Root Measure Haar Unimodular
-- statement:
--   Definitions and structural lemmas for Normal Form Root Measure Haar Unimodular, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/NormalFormRootMeasureHaarUnimodular.lean

import Mathlib
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_46.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsFolnerUWset
import Definitions.hex_d4.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StabilizerMeasureNormalisationSymm
import Definitions.hex_6f.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CommonStabilizerNormalFormBlockUnitriangularStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp GlobalTheory.Amp.StabMeas
open scoped InnerProductSpace ENNReal
namespace GlobalTheory.Amp.RootMeas
end GlobalTheory.Amp.RootMeas


