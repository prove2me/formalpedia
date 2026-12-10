-- Prove2me | Definitions.hex_c5.hex_9d.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_AndLeft
-- name    : Development_AbelianVarietyTheory_Definitions_GlobalTwisting_AndLeft
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-10T09:54:39.027627+00:00
-- url     : https://prove2.me/theorems/c59d2110-9dda-586a-acca-3d4b95f5a5a0
-- title:
--   And Left
-- statement:
--   Definitions and structural lemmas for And Left, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/AndLeft.lean

import Mathlib
import Definitions.hex_a1.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TiedColumnData
import Definitions.hex_3a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LowerTieTwAt
import Definitions.hex_aa.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ValidForConstructedPointClassesEventuallyWorking
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.Fc.Cv
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Host GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl NumberField
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {B : Base} {f : Fr B.toPre} {T : TwDat B}
structure ColView (w : ColW B f T) (Z : w.Lt) (tw : TwForms (w.D Z)) (nch : NChoice (w.D Z)) : Prop where
  jets : ColIn.JetsIn w.I
  rowInt : GlobalTheory.PerQ.RowInt w.I w.l Z
  tw_eq : tw = w.tw Z
  tup : ∃ tp : TupTied (w.D Z) (TC.cf w.I w.l Z) nch, tp.xi = w.I.xi
def HasCols : V4.Slot := positionOf fun _ _ _ _ w Z c => ColView w Z c.O.tw c.O.nch
def OverCols (Q : V4.Slot) : Prop := ∀ K X f T c, Q K X f T c → HasCols K X f T c
example : OverCols HasCols := fun _ _ _ _ _ t => t
end GlobalTheory.Fc.Cv
end


