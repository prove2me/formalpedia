-- Prove2me | Definitions.hex_f1.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LeadingMinorsGramNumberLeMajorantLengths
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_LeadingMinorsGramNumberLeMajorantLengths
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T23:18:16.927464+00:00
-- url     : https://prove2.me/theorems/f1523888-aca8-53db-85af-6065e2fe0e2d
-- title:
--   Leading Minors Gram Number Le Majorant Lengths
-- statement:
--   Definitions and structural lemmas for Leading Minors Gram Number Le Majorant Lengths, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LeadingMinorsGramNumberLeMajorantLengths.lean

import Mathlib
import Definitions.hex_ef.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsNormalFormStabilizerMeasure
import Definitions.hex_d5.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormDetInnerLeOfDetEqOne
import Definitions.hex_bf.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GramSchmidtLengths
import Definitions.hex_2e.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MajorantFlagLengthsInvarianceTorusPositivity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
namespace GlobalTheory.Amp.MinorBound
open GlobalTheory.PlueckerBound GlobalTheory.Amp.GramFlag
end GlobalTheory.Amp.MinorBound


