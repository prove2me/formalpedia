-- Prove2me | Definitions.hex_0f.hex_f6.Def_PNPMission_SDP_RationalPsdOracle
-- name    : PNPMission_SDP_RationalPsdOracle
-- status  : Definition
-- author  : @Frank Vega
-- created : 2026-12-03T12:48:25.890157+00:00
-- url     : https://prove2.me/theorems/0ff66b5f-4ac8-5443-8116-6ba21eab6818
-- title:
--   SDP solver work: Rational Psd Oracle
-- statement:
--   Part of the formalization toward `PNPMission.bhpz_sdp_solver` (solving the basic semidefinite relaxation of MAX NAE-3SAT): a module of definitions together with their proved supporting lemmas, uploaded unchanged from the mission's Lean code (`Theorems/Lemmas/RationalPsdOracle.lean`).
--
--   Exact rational PSD tests and separating witnesses.
--   This module is independent of the admitted optimization and rounding theorems.
-- source:
--   https://github.com/frankvegadelgado/pnp/blob/p-versus-np/prove2me/mission_goal/Theorems/Lemmas/RationalPsdOracle.lean; repository https://github.com/frankvegadelgado/pnp, branch p-versus-np

/- Exact rational PSD tests and separating witnesses.
This module is independent of the admitted optimization and rounding theorems. -/
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Topology.Instances.Rat
import Mathlib.Topology.NhdsWithin
import Mathlib.Tactic
import Init.Data.Vector.OfFn

namespace PNPMission.RationalPsd

section Algebra
variable {K : Type*} [Field K]

def quad {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (x : Fin n → K) : K :=
  ∑ i, x i * ∑ j, A i j*x j

def tail {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) K) : Matrix (Fin n) (Fin n) K :=
  fun i j => A i.succ j.succ

def rowDot {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) K) (x : Fin n → K) : K :=
  ∑ j, A 0 j.succ*x j

def schur {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) K) : Matrix (Fin n) (Fin n) K :=
  fun i j => A i.succ j.succ - A 0 i.succ*A 0 j.succ/A 0 0

theorem quad_cons {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) K)
    (hs : ∀ i j, A i j = A j i) (t : K) (x : Fin n → K) :
    quad A (Fin.cons t x) = A 0 0*t^2+2*t*rowDot A x+quad (tail A) x := by
  have hc : (∑ i : Fin n, x i*(A i.succ 0*t)) = t*rowDot A x := by
    unfold rowDot
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [hs i.succ 0]
    ring
  calc
    quad A (Fin.cons t x) = t*(A 0 0*t+rowDot A x)+
        (∑ i : Fin n, x i*(A i.succ 0*t))+quad (tail A) x := by
      simp only [quad,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,rowDot,tail,
        mul_add,Finset.sum_add_distrib]
      ring
    _ = _ := by rw [hc]; ring

theorem quad_sub {n : ℕ} (A B : Matrix (Fin n) (Fin n) K) (x : Fin n → K) :
    quad (A-B) x = quad A x-quad B x := by
  simp [quad,sub_mul,Finset.sum_sub_distrib,mul_sub]

theorem quad_rank_one {n : ℕ} (r : Fin n → K) (a : K) (x : Fin n → K) :
    quad (fun i j => r i*r j/a) x = (∑ i, r i*x i)^2/a := by
  unfold quad
  rw [pow_two]
  simp only [Finset.mul_sum,Finset.sum_mul,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem quad_schur {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) K) (x : Fin n → K) :
    quad (schur A) x = quad (tail A) x-(rowDot A x)^2/A 0 0 := by
  change quad (tail A-(show Matrix (Fin n) (Fin n) K from
    fun i j => A 0 i.succ*A 0 j.succ/A 0 0)) x = _
  rw [quad_sub,quad_rank_one]
  rfl

theorem square_completion {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) K)
    (hs : ∀ i j, A i j = A j i) (ha : A 0 0 ≠ 0) (t : K) (x : Fin n → K) :
    quad A (Fin.cons t x) = A 0 0*(t+rowDot A x/A 0 0)^2+quad (schur A) x := by
  rw [quad_cons A hs,quad_schur]
  field_simp [ha]
  ring

theorem schur_symmetric {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) K)
    (hs : ∀ i j, A i j = A j i) : ∀ i j, schur A i j = schur A j i := by
  intro i j
  unfold schur
  rw [hs i.succ j.succ]
  ring

theorem quad_basis {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (k : Fin n) :
    quad A (Pi.single k 1) = A k k := by
  simp [quad,Pi.single_apply,ite_mul,mul_ite]

theorem rowDot_basis {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) K) (k : Fin n) :
    rowDot A (Pi.single k 1) = A 0 k.succ := by
  simp [rowDot,Pi.single_apply,mul_ite]

end Algebra

/-- Rational nonnegativity of the quadratic form. A later density lemma
connects this predicate to Mathlib's real positive semidefiniteness. -/
def RationalPSD {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) : Prop :=
  ∀ x : Fin n → ℚ, 0 ≤ quad A x

/-- A certified answer: PSD over the rationals or an explicit rational
vector on which the quadratic form is strictly negative. -/
inductive Answer {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) where
  | positive (proof : RationalPSD A)
  | negative (vector : Fin n → ℚ) (proof : quad A vector < 0)

/-- Extensional matrix copy retained for compatibility. A function-valued
return can be arity-expanded by the compiler; executable call sites below
materialize data first and then call `matrixOfRows`. -/
def freeze {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) : Matrix (Fin n) (Fin n) ℚ :=
  let rows := Vector.ofFn (fun i => Vector.ofFn (fun j => A i j))
  fun i j => rows[i.val][j.val]

@[simp] theorem freeze_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) : freeze A = A := by
  ext i j
  simp [freeze]

/-- Materialized array data. The non-function return type forces evaluation
before constructing a curried matrix lookup. -/
@[noinline] def materialize {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) : Vector (Vector ℚ n) n :=
  Vector.ofFn (fun i => Vector.ofFn (fun j => A i j))

/-- A lookup function over already materialized data. The boundary prevents
inlining the array construction into every entry lookup. -/
@[noinline] def matrixOfRows {n : ℕ} (rows : Vector (Vector ℚ n) n) : Matrix (Fin n) (Fin n) ℚ :=
  fun i j => rows[i.val][j.val]

@[simp] theorem matrixOfRows_materialize {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) :
    matrixOfRows (materialize A) = A := by
  ext i j
  simp [matrixOfRows,materialize]

theorem cons_head_tail {K : Type*} {n : ℕ} (x : Fin (n+1) → K) :
    Fin.cons (x 0) (fun i => x i.succ) = x := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp

/-- Exact elimination with rational arithmetic. It returns a PSD proof or an
explicit negative direction. No enumeration of assignments or principal
subsets is used. A bit-level polynomial runtime theorem is not asserted. -/
def eliminate : (n : ℕ) → (A : Matrix (Fin n) (Fin n) ℚ) →
    (∀ i j, A i j = A j i) → Answer A
  | 0, A, _ => .positive (by intro x; simp [quad])
  | n+1, A, hs =>
    if hn : A 0 0 < 0 then
      .negative (Pi.single 0 1) (by simpa [quad_basis] using hn)
    else if hz : A 0 0 = 0 then
      let bad : Finset (Fin n) := Finset.univ.filter (fun j => A 0 j.succ ≠ 0)
      if hb : bad.Nonempty then
        let j := bad.min' hb
        have hj : A 0 j.succ ≠ 0 := (Finset.mem_filter.mp (Finset.min'_mem bad hb)).2
        let t := -(A j.succ j.succ+1)/(2*A 0 j.succ)
        .negative (Fin.cons t (Pi.single j 1)) (by
          rw [quad_cons A hs, rowDot_basis, quad_basis]
          simp only [tail, hz, zero_mul, zero_add]
          dsimp [t]
          field_simp [hj]
          nlinarith [sq_nonneg (A 0 j.succ)])
      else
        have hrow : ∀ j : Fin n, A 0 j.succ = 0 := by
          intro j
          by_contra hj
          exact hb ⟨j, by simp [bad,hj]⟩
        let rows := materialize (tail A)
        match eliminate n (matrixOfRows rows) (by
          intro i j
          simpa only [rows,matrixOfRows_materialize,tail] using hs i.succ j.succ) with
        | .positive hp => .positive (by
            have hp' : RationalPSD (tail A) := by simpa only [rows,matrixOfRows_materialize] using hp
            intro x
            have h := hp' (fun i => x i.succ)
            have hr : rowDot A (fun i => x i.succ) = 0 := by simp [rowDot,hrow]
            have he := quad_cons A hs (x 0) (fun i => x i.succ)
            rw [cons_head_tail,hz,hr] at he
            simpa [he] using h)
        | .negative v hv => .negative (Fin.cons 0 v) (by
            have hv' : quad (tail A) v < 0 := by simpa only [rows,matrixOfRows_materialize] using hv
            rw [quad_cons A hs]
            simpa [neg_div] using hv')
    else
      have ha : 0 < A 0 0 := lt_of_le_of_ne (le_of_not_gt hn) (Ne.symm hz)
      let rows := materialize (schur A)
      match eliminate n (matrixOfRows rows) (by
        intro i j
        simpa only [rows,matrixOfRows_materialize] using schur_symmetric A hs i j) with
      | .positive hp => .positive (by
          have hp' : RationalPSD (schur A) := by simpa only [rows,matrixOfRows_materialize] using hp
          intro x
          have h := hp' (fun i => x i.succ)
          have he := square_completion A hs hz (x 0) (fun i => x i.succ)
          rw [cons_head_tail] at he
          have hn0 : 0 ≤ A 0 0*(x 0+rowDot A (fun i => x i.succ)/A 0 0)^2 := by positivity
          linarith)
      | .negative v hv => .negative (Fin.cons (-rowDot A v/A 0 0) v) (by
          have hv' : quad (schur A) v < 0 := by simpa only [rows,matrixOfRows_materialize] using hv
          rw [square_completion A hs hz]
          simpa [neg_div] using hv')

end PNPMission.RationalPsd


