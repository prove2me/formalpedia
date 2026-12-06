-- Prove2me | Definitions.hex_34.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfSchroedingerTranslatesThetaSumZero
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfSchroedingerTranslatesThetaSumZero
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-05T21:22:26.419287+00:00
-- url     : https://prove2.me/theorems/34b2f76a-ac47-5a6f-906f-2f93f4edc2f3
-- title:
--   Eq Zero Of Schroedinger Translates Theta Sum Zero
-- statement:
--   Definitions and structural lemmas for Eq Zero Of Schroedinger Translates Theta Sum Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqZeroOfSchroedingerTranslatesThetaSumZero.lean

import Mathlib
import Definitions.hex_5d.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ActFromBlocks
import Definitions.hex_d3.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzDeterminedBySchrodingerThetaValues
import Definitions.hex_e6.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsStdCharNegOneOfStandardTraceAdelicAddChar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix GlobalTheory.VacAny
open NumberField IsDedekindDomain MeasureTheory Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RatWeilOp
noncomputable section
open scoped Classical
namespace GlobalTheory.ThetaInj
end GlobalTheory.ThetaInj


