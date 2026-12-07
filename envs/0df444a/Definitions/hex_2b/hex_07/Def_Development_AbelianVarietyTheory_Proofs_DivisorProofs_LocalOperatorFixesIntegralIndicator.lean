-- Prove2me | Definitions.hex_2b.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalOperatorFixesIntegralIndicator
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalOperatorFixesIntegralIndicator
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-07T21:52:58.482456+00:00
-- url     : https://prove2.me/theorems/2b07f944-cae7-5c08-a420-1a02bfc01c73
-- title:
--   Local Operator Fixes Integral Indicator
-- statement:
--   Definitions and structural lemmas for Local Operator Fixes Integral Indicator, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalOperatorFixesIntegralIndicator.lean

import Mathlib
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_75.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardCharacterAlmostUnramified
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
noncomputable section
namespace GlobalTheory.VacFix
open scoped GlobalTheory.VacAny
variable {F : Type} [Field F] [NumberField F]
end GlobalTheory.VacFix


