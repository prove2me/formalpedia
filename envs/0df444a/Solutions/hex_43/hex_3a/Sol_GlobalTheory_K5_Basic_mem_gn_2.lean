-- Prove2me | solution 2 for GlobalTheory.K5.Basic.mem_gn
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:04:28.86762+00:00
-- url     : https://prove2.me/submissions/ccb371bd-74ab-4229-b750-9b41e05eeb10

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
theorem solution (T : Tower p Ω) (n : ℕ) (g : Gal p Ω) :
    g ∈ Gn T n ↔ g (T.ζ n) = T.ζ n ∧ g (T.qq n) = T.qq n := by 
  exact Iff.rfl
