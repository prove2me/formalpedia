-- Prove2me | solution 2 for GlobalTheory.K5.Basic.gms_self
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T08:56:43.815986+00:00
-- url     : https://prove2.me/submissions/d2d68168-4131-44b8-ac71-bed300750afc

import Mathlib
import Definitions.hex_6a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotCoboundaryConstantOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.K5 GlobalTheory.K5.Basic
open Polynomial
variable {p : ℕ} [hp : Fact p.Prime] {Ω : Type*} [Field Ω] [Algebra (O0 p) Ω]
theorem solution (T : Tower p Ω) (n : ℕ) : Gms T n n = Gn T n := by 
  first | rfl | exact bot_le | exact le_top | exact le_rfl | (ext; simp) | simp | ring | omega
