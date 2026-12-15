-- Prove2me | Definitions.hex_fc.hex_fb.Def_YangMillsTransferCore_Defs
-- name    : YangMillsTransferCore_Defs
-- status  : Definition
-- author  : @Meshaal Alenezi
-- created : 2026-12-15T01:53:17.879721+00:00
-- url     : https://prove2.me/theorems/fcfbe0f1-81ad-5084-afb9-03946485c119
-- title:
--   Abstract vacuum-projected discrete transfer data
-- statement:
--   Abstract discrete transfer data, iteration, vacuum projection, and logarithmic gap notation. No physical Yang–Mills theory is asserted.
-- source:
--   Original user-supplied auxiliary development for the Yang–Mills research program, final research archive dated 2026-12-15, SHA-256 0e4a839d1cb8c0a526403a4a9f090e1eac368666e4e8673ff288343ddcb65a72; work/LeanYangMills/Transfer.lean, declaration YangMills.VacuumTransfer, lines 7–13. This is a scoped auxiliary result, not a statement from Jaffe–Witten and not a claim of the Clay theorem.

import Mathlib

namespace YangMills
open scoped ComplexConjugate BigOperators
open Filter Topology

/-- Discrete transfer data: a bounded transfer operator `T` and a bounded
projection `Q` onto the complement of the vacuum. `Q` must commute with `T`. -/
structure VacuumTransfer (H : Type*) [NormedAddCommGroup H] [NormedSpace ℂ H] where
  T : H →L[ℂ] H
  Q : H →L[ℂ] H
  Q_idem : Q.comp Q = Q
  commute : T.comp Q = Q.comp T

/-- Apply `T` exactly `n` times, without identifying it with a semigroup at real time. -/
def VacuumTransfer.step {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (V : VacuumTransfer H) (n : ℕ) (x : H) : H :=
  Nat.iterate (fun y => V.T y) n x

lemma VacuumTransfer.step_zero {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (V : VacuumTransfer H) (x : H) : V.step 0 x = x := rfl

lemma VacuumTransfer.step_succ {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (V : VacuumTransfer H) (n : ℕ) (x : H) :
    V.step (n + 1) x = V.T (V.step n x) := by
  simp [step, Function.iterate_succ_apply']

lemma VacuumTransfer.commute_apply {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (V : VacuumTransfer H) (x : H) : V.T (V.Q x) = V.Q (V.T x) :=
  congrArg (fun F : H →L[ℂ] H => F x) V.commute

lemma VacuumTransfer.idem_apply {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (V : VacuumTransfer H) (x : H) : V.Q (V.Q x) = V.Q x :=
  congrArg (fun F : H →L[ℂ] H => F x) V.Q_idem

lemma VacuumTransfer.step_comm {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (V : VacuumTransfer H) (n : ℕ) (x : H) :
    V.step n (V.Q x) = V.Q (V.step n x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    calc
      V.step (n + 1) (V.Q x) = V.T (V.step n (V.Q x)) := V.step_succ n _
      _ = V.Q (V.T (V.step n x)) := by rw [ih, V.commute_apply]
      _ = V.Q (V.step (n + 1) x) := by rw [V.step_succ]

lemma VacuumTransfer.step_idem {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (V : VacuumTransfer H) (n : ℕ) (x : H) :
    V.Q (V.step n (V.Q x)) = V.step n (V.Q x) := by
  rw [V.step_comm, V.idem_apply, ← V.step_comm]



/-- Diagonal scalar observable associated with the vacuum-subtracted transfer evolution. -/
noncomputable def VacuumTransfer.observe {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (V : VacuumTransfer H) (x : H) (n : ℕ) : ℂ :=
  inner ℂ (V.Q x) (V.step n (V.Q x))





/-- A discrete positive transfer gap in energy units; `r` is a contraction ratio. -/
noncomputable def gapOfContraction (r : ℝ) : ℝ := -Real.log r







end YangMills


