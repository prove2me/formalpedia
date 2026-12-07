-- Prove2me | Definitions.hex_f4.hex_8d.Def_P05UniformSupport
-- name    : P05UniformSupport
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-06T15:39:05.130832+00:00
-- url     : https://prove2.me/theorems/f48d8567-baf3-54aa-aef9-57295c99eaff
-- title:
--   Finite Boolean distributions and uniform k-coordinate marginals
-- statement:
--   A distribution is a nonnegative normalized real-valued mass function on the finite type of Boolean strings. Uniformity is specified by the push-forward mass of every value under each injective k-coordinate projection.
-- source:
--   Scoped formalization of research item P05-A (event P05:v3:20261206T125900Z:01). This is a finite-distribution structural subresult; it is distinct from the registered result named ‘Minimum support for uniform genuine P6 stage marginals’, which concerns selected stage marginals rather than arbitrary k-dimensional distributions.

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

set_option autoImplicit false

namespace P05UniformSupport

/-- A finite probability mass function given by nonnegative normalized weights. -/
def IsPMF {α : Type} [Fintype α] (p : α → ℝ) : Prop :=
  (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1

/-- Mass of an image point under a finite map. -/
noncomputable def push {α β : Type} [Fintype α]
    (p : α → ℝ) (f : α → β) (y : β) : ℝ := by
  classical
  exact ∑ x : {x // f x = y}, p x

/-- The image distribution is uniform when every fiber has mass `1 / |β|`. -/
def UniformImage {α β : Type} [Fintype α] [Fintype β]
    (p : α → ℝ) (f : α → β) : Prop :=
  ∀ y, push p f y = 1 / (Fintype.card β : ℝ)

/-- Boolean strings indexed by a finite coordinate set. -/
abbrev BitString (n : ℕ) := Fin n → Bool

/-- Every injectively selected set of `k` coordinates has the uniform joint marginal. -/
def KUniform {N k : ℕ} (p : BitString N → ℝ) : Prop :=
  ∀ e : Fin k → Fin N, Function.Injective e →
    UniformImage p (fun x i => x (e i))

/-- Positive-probability atoms of a finite mass function. -/
noncomputable def supportPoints {α : Type} [Fintype α] (p : α → ℝ) : Finset α :=
  Finset.univ.filter (fun x => p x ≠ 0)

end P05UniformSupport


