-- Prove2me | solution 1 for P06_MycielskiUnconditionalStepResult
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-19T00:27:49.891939+00:00
-- url     : https://prove2.me/submissions/373c43b3-ee8c-445f-9581-1715f497a819

import Definitions.hex_6a.hex_3f.Def_P06_MycielskiUnconditionalStepModel
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

noncomputable section
namespace P06MycielskiUnconditionalStep

local instance : CharP P 2 :=
  charP_of_injective_algebraMap
    (R := ZMod 2) (A := P) (MvPolynomial.C_injective Nat (ZMod 2)) 2

theorem row_telescope (s : P) (ys : List P) :
    rowH s ys + rowJ ys = (1 + s) * rowK s ys := by
  have htwo : (2 : P) = 0 := CharP.cast_eq_zero P 2
  induction ys with
  | nil =>
      simp [rowH, rowJ, rowK]
      rw [← two_mul (1 : P), htwo]
      simp
  | cons y ys ih =>
      change (1 + s * y) * rowH s ys + (1 + y) * rowJ ys =
        (1 + s) * (y * rowJ ys + (1 + s * y) * rowK s ys)
      have ih' : rowH s ys = (1 + s) * rowK s ys + rowJ ys := by
        calc
          rowH s ys = rowH s ys + rowJ ys + rowJ ys := by
            ring_nf
            rw [htwo]
            simp
          _ = (1 + s) * rowK s ys + rowJ ys := by rw [ih]
      rw [ih']
      ring_nf
      rw [htwo]
      simp

theorem recolor_coverage (x s y : P) :
    1 + recolor x s y = (1 + x) * (1 + s * y) := by
  unfold recolor
  ring_nf

theorem row_coverage_native (guard w s F : P) (ys : List P) (t : P) :
    rowCoverageLift guard w s F (rowK s ys) (rowJ ys) ((1 + s) * F)
      ((1 + t) * rowJ ys) (w * t) = (guard * w) * F * rowH s ys := by
  unfold rowCoverageLift
  have htwo : (2 : P) = 0 := CharP.cast_eq_zero P 2
  have htel := row_telescope s ys
  have hH : rowH s ys = (1 + s) * rowK s ys + rowJ ys := by
    calc
      rowH s ys = rowH s ys + rowJ ys + rowJ ys := by
        ring_nf
        rw [htwo]
        simp
      _ = (1 + s) * rowK s ys + rowJ ys := by rw [htel]
  rw [hH]
  ring_nf
  rw [htwo]
  simp

theorem edge_native (x s y x' s' y' : P) :
    edgeLift (x * x') (y * x') (x * y') (s * s') x y x' y' s s' =
      recolor x s y * recolor x' s' y' := by
  unfold edgeLift recolor
  ring

theorem rowOld_eq_factors (s : P) (pairs : List (P × P)) :
    rowOld s pairs = rowBase pairs * rowShadowProduct s pairs := by
  induction pairs with
  | nil => simp [rowOld, rowBase, rowShadowProduct, rowH]
  | cons p ps ih =>
      change (1 + recolor p.1 s p.2) * rowOld s ps =
        ((1 + p.1) * rowBase ps) * ((1 + s * p.2) * rowShadowProduct s ps)
      rw [recolor_coverage, ih]
      ring

theorem clauseLift_native {V : Type} {G : SimpleGraph V} {q : Nat}
    (w : Nat → P) (x y : V → Nat → P) (a : Nat) (i : Slot G q) :
    newClauseLift q w x y a i = apexGuard w a * oldClause q x y a i := by
  cases i with
  | inl v =>
      change rowCoverageSourceLift (guardPrefix w a) (w a) (x v a)
          (rowPairs q x y a v) (y v a) =
        apexGuard w a * rowOld (x v a) (rowPairs q x y a v)
      rw [rowOld_eq_factors]
      calc
        rowCoverageSourceLift (guardPrefix w a) (w a) (x v a)
            (rowPairs q x y a v) (y v a) =
            (guardPrefix w a * w a) * rowBase (rowPairs q x y a v) *
              rowH (x v a) ((rowPairs q x y a v).map Prod.snd) := by
                exact row_coverage_native (guardPrefix w a) (w a) (x v a)
                  (rowBase (rowPairs q x y a v))
                  ((rowPairs q x y a v).map Prod.snd) (y v a)
        _ = apexGuard w a *
            (rowBase (rowPairs q x y a v) *
              rowShadowProduct (x v a) (rowPairs q x y a v)) := by
                simp [apexGuard, rowShadowProduct]
                ring
  | inr ec =>
      rcases ec with ⟨e, c⟩
      change apexGuard w a *
          edgeLift
            (x e.1.1 (skipColor a c) * x e.1.2 (skipColor a c))
            (y e.1.1 (skipColor a c) * x e.1.2 (skipColor a c))
            (x e.1.1 (skipColor a c) * y e.1.2 (skipColor a c))
            (x e.1.1 a * x e.1.2 a)
            (x e.1.1 (skipColor a c)) (y e.1.1 (skipColor a c))
            (x e.1.2 (skipColor a c)) (y e.1.2 (skipColor a c))
            (x e.1.1 a) (x e.1.2 a) =
        apexGuard w a *
          (recolor (x e.1.1 (skipColor a c)) (x e.1.1 a)
              (y e.1.1 (skipColor a c)) *
           recolor (x e.1.2 (skipColor a c)) (x e.1.2 a)
              (y e.1.2 (skipColor a c)))
      rw [edge_native]

theorem clauseLift_zero {V : Type} {G : SimpleGraph V} {q : Nat}
    (w : Nat → P) (x y : V → Nat → P) (a : Nat) (i : Slot G q) :
    zeroClauseLift (q := q) w x y a i = 0 := by
  cases i <;> simp [zeroClauseLift, rowCoverageLift, edgeLift]

theorem apex_partition (q : Nat) (w : Nat → P) :
    apexCoverage q w + guardSum q w = 1 := by
  have htwo : (2 : P) = 0 := CharP.cast_eq_zero P 2
  induction q with
  | zero => simp [apexCoverage, guardSum]
  | succ q ih =>
      have hguard : guardSum (q + 1) w = guardSum q w + apexGuard w q := by
        unfold guardSum
        rw [Finset.sum_range_succ]
      rw [apexCoverage, Finset.prod_range_succ, hguard]
      calc
        apexCoverage q w * (1 + w q) +
            (guardSum q w + apexGuard w q) =
            (apexCoverage q w + guardSum q w) +
              apexCoverage q w * w q + w q * apexCoverage q w := by
                simp [apexGuard, guardPrefix, apexCoverage]
                ring
        _ = 1 + apexCoverage q w * w q + w q * apexCoverage q w := by rw [ih]
        _ = 1 := by
          ring_nf
          rw [htwo]
          simp

theorem unconditional_slot_step {V : Type} [Fintype V]
    {G : SimpleGraph V} {q : Nat} (w : Nat → P)
    (x y : V → Nat → P) (Q : Nat → Slot G q → P)
    (oldCertificate : ∀ a ∈ Finset.range (q + 1),
      (∑ i : Slot G q, Q a i * oldClause q x y a i) = 1) :
    apexCoverage (q + 1) w + guardSum (q + 1) w = 1 ∧
      (composedCertificate (q := q + 1) (apexCoverage (q + 1) w)
        Q (newClauseLift q w x y) = 1 ∧
       composedCertificate (q := q + 1) 0 Q (zeroClauseLift (q := q) w x y) = 0) := by
  have hNative : ∀ a ∈ Finset.range (q + 1), ∀ i : Slot G q,
      newClauseLift q w x y a i = apexGuard w a * oldClause q x y a i := by
    intro a ha i
    exact clauseLift_native w x y a i
  have hZero : ∀ a ∈ Finset.range (q + 1), ∀ i : Slot G q,
      zeroClauseLift (q := q) w x y a i = 0 := by
    intro a ha i
    exact clauseLift_zero w x y a i
  have hrow : ∀ a ∈ Finset.range (q + 1),
      (∑ i : Slot G q, Q a i * newClauseLift q w x y a i) = apexGuard w a := by
    intro a ha
    calc
      (∑ i : Slot G q, Q a i * newClauseLift q w x y a i) =
          ∑ i : Slot G q, Q a i * (apexGuard w a * oldClause q x y a i) := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [hNative a ha i]
      _ = apexGuard w a *
          (∑ i : Slot G q, Q a i * oldClause q x y a i) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i hi
            ring
      _ = apexGuard w a := by rw [oldCertificate a ha]; simp
  have hsum :
      (∑ a ∈ Finset.range (q + 1),
        ∑ i : Slot G q, Q a i * newClauseLift q w x y a i) =
        guardSum (q + 1) w := by
    unfold guardSum
    apply Finset.sum_congr rfl
    intro a ha
    exact hrow a ha
  constructor
  · exact apex_partition (q + 1) w
  constructor
  · calc
      composedCertificate (q := q + 1) (apexCoverage (q + 1) w)
          Q (newClauseLift q w x y) =
          apexCoverage (q + 1) w + guardSum (q + 1) w := by
            unfold composedCertificate
            rw [hsum]
      _ = 1 := apex_partition (q + 1) w
  · unfold composedCertificate
    simp only [zero_add]
    apply Finset.sum_eq_zero
    intro a ha
    apply Finset.sum_eq_zero
    intro i hi
    rw [hZero a ha i]
    simp

/-- Root release theorem: the source-lift transfer is derived from the explicit
row/edge recoloring formulas; only the old chart certificates remain premises. -/
theorem solution {V : Type} [Fintype V] {G : SimpleGraph V} {q : Nat}
    (w : Nat → P) (x y : V → Nat → P) (Q : Nat → Slot G q → P)
    (oldCertificate : ∀ a ∈ Finset.range (q + 1),
      (∑ i : Slot G q, Q a i * oldClause q x y a i) = 1) :
    apexCoverage (q + 1) w + guardSum (q + 1) w = 1 ∧
      (composedCertificate (q := q + 1) (apexCoverage (q + 1) w)
        Q (newClauseLift q w x y) = 1 ∧
       composedCertificate (q := q + 1) 0 Q (zeroClauseLift (q := q) w x y) = 0) :=
  unconditional_slot_step w x y Q oldCertificate

#print axioms solution
end P06MycielskiUnconditionalStep
end
/-- Platform root theorem. -/
theorem solution {V : Type} [Fintype V] {G : SimpleGraph V} {q : Nat}
    (w : Nat → P06MycielskiUnconditionalStep.P)
    (x y : V → Nat → P06MycielskiUnconditionalStep.P)
    (Q : Nat → P06MycielskiUnconditionalStep.Slot G q →
      P06MycielskiUnconditionalStep.P)
    (oldCertificate : ∀ a ∈ Finset.range (q + 1),
      (∑ i : P06MycielskiUnconditionalStep.Slot G q,
        Q a i * P06MycielskiUnconditionalStep.oldClause q x y a i) = 1) :
    P06MycielskiUnconditionalStep.apexCoverage (q + 1) w +
        P06MycielskiUnconditionalStep.guardSum (q + 1) w = 1 ∧
      (P06MycielskiUnconditionalStep.composedCertificate
        (q := q + 1) (P06MycielskiUnconditionalStep.apexCoverage (q + 1) w)
        Q (P06MycielskiUnconditionalStep.newClauseLift q w x y) = 1 ∧
       P06MycielskiUnconditionalStep.composedCertificate
        (q := q + 1) 0 Q
        (P06MycielskiUnconditionalStep.zeroClauseLift (q := q) w x y) = 0) :=
  P06MycielskiUnconditionalStep.solution w x y Q oldCertificate

#print axioms _root_.solution
