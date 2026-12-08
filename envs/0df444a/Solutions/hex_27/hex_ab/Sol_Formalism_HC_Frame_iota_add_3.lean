-- Prove2me | solution 3 for Formalism.HC.Frame.iota_add
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:57:50.851518+00:00
-- url     : https://prove2.me/submissions/b00920d4-a885-469f-8508-26ba9f163560

import Mathlib
import Definitions.hex_7d.hex_df.Def_Formalism_FrobeniusOrbits_Statement
import Definitions.hex_b6.hex_d7.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_ZsmulGeneratorEqZeroOfProjection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.HC
open Formalism.FrobeniusOrbits
open Formalism.HC.Frame
variable (φ : Frame)
theorem solution (s t : φ.A) : φ.iota (s + t) = φ.iota s * φ.iota t := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold iota; first | rfl | ring | abel | norm_num | simp_all | grind)
