-- Prove2me | solution 1 for Mata2024.Bridges.rawSwitchCashRestart
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T18:44:12.775192+00:00
-- url     : https://prove2.me/submissions/c9377361-3ead-4462-93cc-5a366f4b1590

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000

theorem solution {E : Type} [DecidableEq E] (q : E→ℝ) (i : E) (x : ℝ)
    (B : E → ℝ≥0×(ℝ×(ℝ≥0→ℝ)) → ℝ) (F : E → ℝ≥0×(ℝ×(ℝ≥0→ℝ)) → ℝ≥0∞) :
    let A := {a : ℕ×E×E // a.2.1 ≠ a.2.2}
    let U := (ℕ→E×ℝ≥0)×(((ℕ×E)→(ℝ≥0→ℝ))×(A→ℝ))
    let state (i : E) (p : U) (n : ℕ) := if n = 0 then i else (p.1 (n-1)).1
    let hold (p : U) (n : ℕ) := (p.1 n).2
    let drv (i : E) (p : U) (n : ℕ) := p.2.1 (n,state i p n)
    let mark (i : E) (p : U) (n : ℕ) :=
      if h : state i p n ≠ state i p (n+1) then p.2.2 ⟨(n,state i p n,state i p (n+1)),h⟩ else 0
    let z (i : E) (x : ℝ) (p : U) : ℕ → ℝ := Nat.rec x (fun n y => B (state i p n) (hold p n,y,drv i p n)+mark i p n)
    let d (i : E) (p : U) (n : ℕ) := ENNReal.ofReal (Real.exp (-(∑ k ∈ Finset.range n,q (state i p k)*(hold p k:ℝ))))
    let cash (i : E) (x : ℝ) (p : U) := ∑' n,d i p n * F (state i p n) (hold p n,z i x p n,drv i p n)
    let shift (p : U) : U :=
      (fun n => p.1 (n+1),fun a => p.2.1 (a.1+1,a.2),fun a => p.2.2 ⟨(a.val.1+1,a.val.2),a.property⟩)
    ∀ p : U, cash i x p = F i (hold p 0,x,drv i p 0) +
      d i p 1 * cash (state i p 1) (z i x p 1) (shift p) := by
  dsimp only
  let A := {a : ℕ×E×E // a.2.1 ≠ a.2.2}
  let U := (ℕ→E×ℝ≥0)×(((ℕ×E)→(ℝ≥0→ℝ))×(A→ℝ))
  let state (i : E) (p : U) (n : ℕ) := if n = 0 then i else (p.1 (n-1)).1
  let hold (p : U) (n : ℕ) := (p.1 n).2
  let drv (i : E) (p : U) (n : ℕ) := p.2.1 (n,state i p n)
  let mark (i : E) (p : U) (n : ℕ) :=
    if h : state i p n ≠ state i p (n+1) then p.2.2 ⟨(n,state i p n,state i p (n+1)),h⟩ else 0
  let z (i : E) (x : ℝ) (p : U) : ℕ → ℝ := Nat.rec x (fun n y => B (state i p n) (hold p n,y,drv i p n)+mark i p n)
  let Q (i : E) (p : U) (k : ℕ) := q (state i p k)*(hold p k:ℝ)
  let d (i : E) (p : U) (n : ℕ) := ENNReal.ofReal (Real.exp (-(∑ k ∈ Finset.range n,Q i p k)))
  let f (i : E) (x : ℝ) (p : U) (n : ℕ) := d i p n * F (state i p n) (hold p n,z i x p n,drv i p n)
  let cash (i : E) (x : ℝ) (p : U) := ∑' n,f i x p n
  let shift (p : U) : U :=
    (fun n => p.1 (n+1),fun a => p.2.1 (a.1+1,a.2),fun a => p.2.2 ⟨(a.val.1+1,a.val.2),a.property⟩)
  intro p
  let j := state i p 1
  let y := z i x p 1
  let P := shift p
  have hs (n : ℕ) : state j P n = state i p (n+1) := by cases n <;> rfl
  have hh (n : ℕ) : hold P n = hold p (n+1) := rfl
  have hD (n : ℕ) : drv j P n = drv i p (n+1) := by
    change p.2.1 (n+1,state j P n) = p.2.1 (n+1,state i p (n+1))
    rw [hs]
  have hM (n : ℕ) : mark j P n = mark i p (n+1) := by
    unfold mark
    rw [hs,hs]
  have hz (n : ℕ) : z j y P n = z i x p (n+1) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change B (state j P n) (hold P n,z j y P n,drv j P n)+mark j P n =
        B (state i p (n+1)) (hold p (n+1),z i x p (n+1),drv i p (n+1))+mark i p (n+1)
      rw [ih,hs,hh,hD,hM]
  have hq (n : ℕ) : Q j P n = Q i p (n+1) := by unfold Q; rw [hs,hh]
  have hd (n : ℕ) : d i p (n+1) = d i p 1*d j P n := by
    unfold d
    rw [Finset.sum_range_succ',Finset.sum_range_one,neg_add,Real.exp_add,
      ENNReal.ofReal_mul (Real.exp_nonneg _),mul_comm]
    simp_rw [hq]
  have hf (n : ℕ) : f i x p (n+1) = d i p 1 * f j y P n := by
    unfold f
    rw [hd,hs,hh,hD,hz,mul_assoc]
  have h0 : f i x p 0 = F i (hold p 0,x,drv i p 0) := by simp [f,d,Q,state,z]
  change cash i x p = _+d i p 1*cash j y P
  unfold cash
  rw [tsum_eq_zero_add' ENNReal.summable, h0]
  simp_rw [hf,ENNReal.tsum_mul_left]
  simp [hold,drv,state]
