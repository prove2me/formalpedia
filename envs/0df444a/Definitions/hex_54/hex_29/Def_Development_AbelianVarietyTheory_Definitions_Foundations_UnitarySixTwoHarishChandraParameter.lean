-- Prove2me | Definitions.hex_54.hex_29.Def_Development_AbelianVarietyTheory_Definitions_Foundations_UnitarySixTwoHarishChandraParameter
-- name    : Development_AbelianVarietyTheory_Definitions_Foundations_UnitarySixTwoHarishChandraParameter
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T07:53:52.104699+00:00
-- url     : https://prove2.me/theorems/54293ae2-21d3-417f-a03e-d8a7f0c5167b
-- title:
--   Unitary Six Two Harish Chandra Parameter
-- statement:
--   Definitions and structural lemmas for Unitary Six Two Harish Chandra Parameter, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/UnitarySixTwoHarishChandraParameter.lean

import Mathlib
import Definitions.hex_66.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_Foundations_StrictInterlaceIffDescEnum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Finset
namespace GlobalTheory.SignedHC.Model
def grid4 : GridData where
  k := 4
  m := 4
  t := 3
  s := 3
  ga := 9
  v := fun i => if i = 2 then 7 else if i = 3 then 3 else 4 - i
  b := fun l => 6 * l - 5
  e := fun j => 6 * j - 2
  cen := fun i => 56 - 9 * i
  two_le_k := by norm_num
  v_anti := by intro i j _ _ _; split_ifs <;> omega
  b_mono := by intro i j _ _ _; omega
end GlobalTheory.SignedHC.Model


