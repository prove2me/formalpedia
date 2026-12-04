-- Prove2me | Definitions.hex_14.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FrameSignSimple
-- name    : Development_AbelianVarietyTheory_Definitions_Divisors_FrameSignSimple
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T06:50:07.304483+00:00
-- url     : https://prove2.me/theorems/146aadf4-98bd-57db-8a59-1192ddba4447
-- title:
--   Frame Sign Simple
-- statement:
--   Definitions and structural lemmas for Frame Sign Simple, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/FrameSignSimple.lean

import Mathlib
import Definitions.hex_5f.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_InvVolConjLevelOne
import Definitions.hex_c9.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueIsFunForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix
open scoped TensorProduct nonZeroDivisors
namespace GlobalTheory.FunObj.SumModel
open GlobalTheory.ChiGrid Formalism.L2.Host Formalism.L2.DIV
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts}
end GlobalTheory.FunObj.SumModel
end


