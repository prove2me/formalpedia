-- Prove2me | Definitions.hex_e5.hex_cc.Def_PNPMission_SDP_RationalGaussJordan
-- name    : PNPMission_SDP_RationalGaussJordan
-- status  : Definition
-- author  : @Frank Vega
-- created : 2026-12-03T12:57:56.142127+00:00
-- url     : https://prove2.me/theorems/e5cc0abd-9928-50b3-8ffc-c279e230956f
-- title:
--   SDP solver work: Rational Gauss Jordan
-- statement:
--   Part of the formalization toward `PNPMission.bhpz_sdp_solver` (solving the basic semidefinite relaxation of MAX NAE-3SAT): a module of definitions together with their proved supporting lemmas, uploaded unchanged from the mission's Lean code (`Theorems/Lemmas/RationalGaussJordan.lean`).
--
--   Executable pivoted rational Gauss–Jordan elimination. Both augmented halves
--   are materialized after every row transformation. Successful output is proved
--   to be a two-sided inverse through an invariant of the actual computation.
--   Completeness for every nonsingular matrix and bit complexity are not asserted.
-- source:
--   https://github.com/frankvegadelgado/pnp/blob/p-versus-np/prove2me/mission_goal/Theorems/Lemmas/RationalGaussJordan.lean; repository https://github.com/frankvegadelgado/pnp, branch p-versus-np

/-
Executable pivoted rational Gauss–Jordan elimination. Both augmented halves
are materialized after every row transformation. Successful output is proved
to be a two-sided inverse through an invariant of the actual computation.
Completeness for every nonsingular matrix and bit complexity are not asserted.
-/
import Definitions.hex_0f.hex_f6.Def_PNPMission_SDP_RationalPsdOracle

open Matrix
namespace PNPMission.RationalGaussJordan

structure State (n : ℕ) where
  reducedRows : Vector (Vector ℚ n) n
  inverseRows : Vector (Vector ℚ n) n

def left {n : ℕ} (s : State n) : Matrix (Fin n) (Fin n) ℚ :=
  PNPMission.RationalPsd.matrixOfRows s.reducedRows

def right {n : ℕ} (s : State n) : Matrix (Fin n) (Fin n) ℚ :=
  PNPMission.RationalPsd.matrixOfRows s.inverseRows

@[noinline] def fromMatrices {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℚ) : State n :=
  ⟨PNPMission.RationalPsd.materialize A,PNPMission.RationalPsd.materialize B⟩

@[simp] theorem left_fromMatrices {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℚ) :
    left (fromMatrices A B)=A := PNPMission.RationalPsd.matrixOfRows_materialize A

@[simp] theorem right_fromMatrices {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℚ) :
    right (fromMatrices A B)=B := PNPMission.RationalPsd.matrixOfRows_materialize B

/-- Swap the selected pivot row into row j, normalize, and eliminate column j
from all other rows. The coefficients always come from the reduced half C. -/
def transform {n : ℕ} (C : Matrix (Fin n) (Fin n) ℚ) (j p : Fin n)
    (X : Matrix (Fin n) (Fin n) ℚ) : Matrix (Fin n) (Fin n) ℚ := fun i l =>
  if i=j then (C p j)⁻¹*X p l
  else X (Equiv.swap j p i) l-(C (Equiv.swap j p i) j/C p j)*X p l

/-- The row operation is applied equally to both augmented halves. This
identity needs no nonsingularity assumption and executes no inverse search. -/
theorem transform_mul {n : ℕ} (C X Y : Matrix (Fin n) (Fin n) ℚ) (j p : Fin n) :
    transform C j p (X*Y)=transform C j p X*Y := by
  ext i l
  by_cases hi : i=j
  · simp [transform,hi,Matrix.mul_apply,Finset.mul_sum,mul_assoc]
  · simp [transform,hi,Matrix.mul_apply,sub_mul,Finset.sum_sub_distrib,
      Finset.mul_sum,mul_assoc]

/-- Deterministic first nonzero pivot at or below j. -/
def pivot {n : ℕ} (s : State n) (j : Fin n) : Option (Fin n) :=
  (List.finRange n).find? (fun i => decide (j.val ≤ i.val ∧ left s i j ≠ 0))

def step {n : ℕ} (s : State n) (j : Fin n) : Option (State n) :=
  match pivot s j with
  | none => none
  | some p => some (fromMatrices (transform (left s) j p (left s))
      (transform (left s) j p (right s)))

/-- Every successful step preserves the augmented inverse relation. -/
theorem step_invariant {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (s t : State n)
    (j : Fin n) (hS : right s*A=left s) (h : step s j=some t) :
    right t*A=left t := by
  cases hp : pivot s j with
  | none => simp [step,hp] at h
  | some p =>
    have ht : fromMatrices (transform (left s) j p (left s))
        (transform (left s) j p (right s))=t := by simpa [step,hp] using h
    rw [← ht,left_fromMatrices,right_fromMatrices,← transform_mul,hS]

def run {n : ℕ} : List (Fin n) → State n → Option (State n)
  | [],s => some s
  | j::js,s => match step s j with
    | none => none
    | some t => run js t

theorem run_invariant {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ)
    (js : List (Fin n)) (s t : State n) (hS : right s*A=left s)
    (h : run js s=some t) : right t*A=left t := by
  induction js generalizing s with
  | nil =>
    have he : s=t := by simpa only [run,Option.some.injEq] using h
    simpa only [← he] using hS
  | cons j js ih =>
    cases hs : step s j with
    | none => simp [run,hs] at h
    | some u =>
      apply ih u (step_invariant A s u j hS hs)
      simpa [run,hs] using h

/-- At most n pivot stages. No determinant, adjugate, permutation enumeration,
or Boolean assignment enumeration is evaluated. `none` is failure to produce
an inverse and is not used as an infeasibility certificate. -/
def inverse {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) :
    Option (Matrix (Fin n) (Fin n) ℚ) :=
  match run (List.finRange n) (fromMatrices A 1) with
  | none => none
  | some s => if left s=1 then some (right s) else none

theorem inverse_some {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℚ)
    (h : inverse A=some B) : A*B=1 ∧ B*A=1 := by
  unfold inverse at h
  cases hr : run (List.finRange n) (fromMatrices A 1) with
  | none => simp [hr] at h
  | some s =>
    simp only [hr] at h
    split_ifs at h with hc
    have hB : right s=B := Option.some.inj h
    have hi := run_invariant A (List.finRange n) (fromMatrices A 1) s
      (by simp) hr
    have hBA : B*A=1 := by rw [← hB,hi,hc]
    exact ⟨mul_eq_one_comm.mpr hBA,hBA⟩

end PNPMission.RationalGaussJordan


