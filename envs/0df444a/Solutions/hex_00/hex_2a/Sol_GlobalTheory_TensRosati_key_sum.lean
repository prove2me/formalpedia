-- Prove2me | solution 1 for GlobalTheory.TensRosati.key_sum
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-14T06:22:52.686364+00:00
-- url     : https://prove2.me/submissions/42ad5d71-fc79-453a-8f3a-e4f1f9acd2f6

import Mathlib
set_option maxHeartbeats 400000

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open scoped CategoryTheory.Obj
noncomputable section
variable {Q : Type} [AddCommGroup Q] {r : ℕ}

theorem solution (L : Fin r → Fin r → Q) (W A A' : Matrix (Fin r) (Fin r) ℤ)
    (h : A.transpose * (W + W.transpose) = (W + W.transpose) * A') :
    ∑ i, ∑ j, W i j • (∑ k, A i k • L k j + ∑ k, A j k • L k i) =
      ∑ i, ∑ j, W i j • (∑ l, A' j l • L i l + ∑ l, A' i l • L j l) := by
  have e1 : ∑ i, ∑ j, W i j • (∑ k, A i k • L k j) = ∑ k, ∑ j, (∑ i, W i j * A i k) • L k j := by
    simp only [Finset.smul_sum, smul_smul, Finset.sum_smul]
    calc ∑ i, ∑ j, ∑ k, (W i j * A i k) • L k j = ∑ i, ∑ k, ∑ j, (W i j * A i k) • L k j :=
          Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
      _ = ∑ k, ∑ i, ∑ j, (W i j * A i k) • L k j := Finset.sum_comm
      _ = ∑ k, ∑ j, ∑ i, (W i j * A i k) • L k j :=
          Finset.sum_congr rfl (fun k _ => Finset.sum_comm)
  have e2 : ∑ i, ∑ j, W i j • (∑ k, A j k • L k i) = ∑ k, ∑ j, (∑ i, W j i * A i k) • L k j := by
    simp only [Finset.smul_sum, smul_smul, Finset.sum_smul]
    calc ∑ i, ∑ j, ∑ k, (W i j * A j k) • L k i = ∑ i, ∑ k, ∑ j, (W i j * A j k) • L k i :=
          Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
      _ = ∑ k, ∑ i, ∑ j, (W i j * A j k) • L k i := Finset.sum_comm
  have e3 : ∑ i, ∑ j, W i j • (∑ l, A' j l • L i l) = ∑ i, ∑ l, (∑ j, W i j * A' j l) • L i l := by
    simp only [Finset.smul_sum, smul_smul, Finset.sum_smul]
    exact Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
  have e4 : ∑ i, ∑ j, W i j • (∑ l, A' i l • L j l) = ∑ i, ∑ l, (∑ j, W j i * A' j l) • L i l := by
    simp only [Finset.smul_sum, smul_smul, Finset.sum_smul]
    calc ∑ i, ∑ j, ∑ l, (W i j * A' i l) • L j l = ∑ j, ∑ i, ∑ l, (W i j * A' i l) • L j l := Finset.sum_comm
      _ = ∑ j, ∑ l, ∑ i, (W i j * A' i l) • L j l :=
          Finset.sum_congr rfl (fun j _ => Finset.sum_comm)
  have hL : ∀ k j, (∑ i, W i j * A i k) + (∑ i, W j i * A i k) = (A.transpose * (W + W.transpose)) k j := by
    intro k j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.add_apply, mul_add, Finset.sum_add_distrib]
    congr 1 <;> exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  have hR : ∀ i l, (∑ j, W i j * A' j l) + (∑ j, W j i * A' j l) = ((W + W.transpose) * A') i l := by
    intro i l
    simp [Matrix.mul_apply, add_mul, Finset.sum_add_distrib]
  simp only [Finset.sum_add_distrib, smul_add]
  rw [e1, e2, e3, e4]
  calc _ = ∑ k, ∑ j, ((A.transpose * (W + W.transpose)) k j) • L k j := by
        simp only [← Finset.sum_add_distrib, ← add_smul, hL]
    _ = ∑ i, ∑ l, (((W + W.transpose) * A') i l) • L i l := by rw [h]
    _ = _ := by simp only [← Finset.sum_add_distrib, ← add_smul, hR]

