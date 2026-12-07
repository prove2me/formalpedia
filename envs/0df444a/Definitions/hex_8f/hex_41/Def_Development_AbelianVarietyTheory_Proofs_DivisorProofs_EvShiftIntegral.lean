-- Prove2me | Definitions.hex_8f.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvShiftIntegral
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvShiftIntegral
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T18:31:32.281673+00:00
-- url     : https://prove2.me/theorems/8f410a76-6355-56df-91ae-72aa49e7e5b9
-- title:
--   Ev Shift Integral
-- statement:
--   Definitions and structural lemmas for Ev Shift Integral, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EvShiftIntegral.lean

import Mathlib
import Definitions.hex_ff.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeIntZero
import Definitions.hex_be.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarOIsAddHaar
import Definitions.hex_c6.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodModelEigenContinuous
import Definitions.hex_43.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAdelicCharacterNontrivialAtPlaces
import Definitions.hex_83.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawTypeBTripleHypothesisFormStatement
import Definitions.hex_c3.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawTypeBTripleSecondFormStatement
import Definitions.hex_ca.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawTypeBTripleThirdFormStatement
import Definitions.hex_4a.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawTypeBTripleFourthFormStatement
import Definitions.hex_06.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawTypeBTripleFifthFormStatement
import Definitions.hex_78.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvertibleTranslateSchwartzFunctionalStatement
import Definitions.hex_cb.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrdQ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ConeSoB GlobalTheory.StdPairLoc
open scoped Matrix GlobalTheory.VacAny
attribute [local instance] GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.measFv GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.borelFv
noncomputable section
namespace GlobalTheory.ConeSoB
end GlobalTheory.ConeSoB
end


