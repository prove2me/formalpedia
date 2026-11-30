-- Prove2me | Definitions.hex_5e.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisOApplyZero
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisOApplyZero
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T16:23:00.308061+00:00
-- url     : https://prove2.me/theorems/5e05bf32-69ad-5b68-9cd3-4eea68bf35bc
-- title:
--   Heis OApply Zero
-- statement:
--   Definitions and structural lemmas for Heis OApply Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeisOApplyZero.lean

import Mathlib
import Definitions.hex_4b.hex_07.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnitaryOnTheta
import Definitions.hex_77.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InfPartOneSubEInfSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum GlobalTheory.WeilParts MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.WeilRat
end GlobalTheory.WeilRat


