-- Prove2me | Definitions.hex_ec.hex_92.Def_SurrealSumMission_SumOp
-- name    : SurrealSumMission_SumOp
-- status  : Definition
-- author  : @opfromthestart
-- created : 2026-12-01T20:06:00.23723+00:00
-- url     : https://prove2.me/theorems/ec926819-472f-50f9-aa41-17bd63e49082
-- title:
--   Choice-free surreal summation operator
-- statement:
--   A summation operator on families of elements of the ordered field: additive, extensional, unit-normalised on singletons and homogeneous.
-- source:
--   Conway, On Numbers and Games, ch. 2; Gonshor, An Introduction to the Theory of Surreal Numbers, Thm 2.1

import Mathlib.Algebra.Order.Field.Basic
import Definitions.hex_6f.hex_d6.Def_SurrealSumMission_SurrealLike

variable (F : Type*) [SurrealSumMission_SurrealLike F]

/-- A linear summation operator on `F`-valued sequences: additive, pointwise
congruent, taking value `1` on each unit singleton, and homogeneous over `F`.
Agreement with general finite sums follows by homogeneity. The value assigned
to the constant-one family is deliberately left unconstrained. -/
structure SurrealSumMission_SumOp where
  S : (ℕ → F) → F
  add : ∀ f g : ℕ → F, S (fun n => f n + g n) = S f + S g
  congr : ∀ f g : ℕ → F, (∀ n, f n = g n) → S f = S g
  singleton : ∀ k : ℕ, S (fun n => if n = k then 1 else 0) = 1
  scale : ∀ (c : F) (f : ℕ → F), S (fun n => c * f n) = c * S f


