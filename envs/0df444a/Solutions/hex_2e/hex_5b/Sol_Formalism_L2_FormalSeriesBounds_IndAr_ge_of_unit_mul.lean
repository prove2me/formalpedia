-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.IndAr.ge_of_unit_mul
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-02T03:05:34.32582+00:00
-- url     : https://prove2.me/submissions/702ad61f-996f-4aaa-92d1-f380c08e19b2

import Definitions.hex_12.hex_cb.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePIndAr
import Definitions.hex_99.hex_5b.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePPTAvg
import Mathlib.Tactic
set_option maxHeartbeats 1000000

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds
open Formalism.L2.FormalSeriesBounds.IndAr
variable {C : Type} [Field C] {V : VF C}
theorem _root_.solution {δ : ℝ} {u y : C} (hu : V.v u = 0) (h : V.Ge δ (u * y)) : V.Ge δ y  := by
  unfold Formalism.L2.FormalSeriesBounds.VF.Ge at h ⊢
  rw [AddValuation.map_mul, hu, zero_add] at h
  exact h

