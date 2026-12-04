-- Prove2me | Definitions.hex_a6.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DatumDegreeEqMulFormalDegreeGap
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_DatumDegreeEqMulFormalDegreeGap
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T23:35:47.431412+00:00
-- url     : https://prove2.me/theorems/a62b78e2-c951-519c-8ef7-748a219e18d2
-- title:
--   Datum Degree Eq Mul Formal Degree Gap
-- statement:
--   Definitions and structural lemmas for Datum Degree Eq Mul Formal Degree Gap, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/DatumDegreeEqMulFormalDegreeGap.lean

import Mathlib
import Definitions.hex_84.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_UniqGapOfUniq
import Definitions.hex_c2.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OnePlaceKF
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_83.hex_ba.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LeadMinorK
import Definitions.hex_97.hex_af.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_DegVand
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_0c.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HaarEqSmul
import Definitions.hex_2a.hex_98.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FormalDegreeProportional
import Definitions.hex_64.hex_e1.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ModularCharacterEqOneOnExpHermitian
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport GlobalTheory.CellAmp GlobalTheory.Amp Formalism.BasicNotions Formalism.MainNotions.S Formalism.QuantumDeterminants Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
noncomputable section
namespace GlobalTheory.GapDegreeTie
open Formalism.FourierDecayAlt.P.HaarUniquenessConjugation
end GlobalTheory.GapDegreeTie
end


