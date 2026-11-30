-- Prove2me | Definitions.hex_26.hex_e0.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_KftwoHostA
-- name    : Development_WeilBound_CoreStatements_HodgeTatePoints_KftwoHostA
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T08:58:45.705864+00:00
-- url     : https://prove2.me/theorems/26e01a2d-7182-486e-b457-67691967c8f2
-- title:
--   Kftwo Host A
-- statement:
--   Definitions and structural lemmas for Kftwo Host A, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/KftwoHostA.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
namespace PositivityTheory.HtPt.Kftwo
structure Biq (F : Type) [Field F] [CharZero F] (m : ℕ) where

  w : F

  i : F
  w_sq : w * w = w - m
  i_sq : i * i = -1
  span : ∀ x : F, ∃ a b c e : ℚ, x = a + b * w + c * i + e * (w * i)
  indep : ∀ a b c e : ℚ, (a : F) + b * w + c * i + e * (w * i) = 0 → a = 0 ∧ b = 0 ∧ c = 0 ∧ e = 0

  σ : F →+* F

  τ : F →+* F
  σw : σ w = w
  σi : σ i = -i
  τw : τ w = 1 - w
  τi : τ i = i
section Exists
variable (m : ℕ)
abbrev Q1 : Type := QuadraticAlgebra ℚ (-(m : ℚ)) 1
abbrev Q2 : Type := QuadraticAlgebra (Q1 m) (-1) 0
attribute [local simp] QuadraticAlgebra.re_one QuadraticAlgebra.im_one
end Exists
namespace Biq
variable {F : Type} [Field F] [CharZero F] {m : ℕ} (B : Biq F m)
end Biq
end PositivityTheory.HtPt.Kftwo


