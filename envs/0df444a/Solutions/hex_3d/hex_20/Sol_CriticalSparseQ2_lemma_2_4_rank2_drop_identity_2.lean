-- Prove2me | solution 2 for CriticalSparseQ2.lemma_2_4_rank2_drop_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T22:07:47.519952+00:00
-- url     : https://prove2.me/submissions/2681d3df-a150-4082-800f-56c88747282d

import Definitions.hex_46.hex_96.Def_CriticalSparseQ2Core_8PXTTR

open CriticalSparseQ2

theorem solution (g1 g2 g3 w1 w2 w3 r1 r2 r3 : Int)
    (h1 : g1 + w1 * w1 = r1 * r1)
    (h2 : g2 + w2 * w2 = r2 * r2)
    (h3 : g3 + w3 * w3 = r3 * r3) :
    ∀ i j : Fin 3,
      dScaled r1 r2 r3 i * g0Mat g1 g2 g3 w1 w2 w3 i j * dScaled r1 r2 r3 j =
        (if i = j then (r1 * r2 * r3) * (r1 * r2 * r3) else 0) -
        uScaled w1 w2 w3 r1 r2 r3 i * uScaled w1 w2 w3 r1 r2 r3 j := by
  have hg1 : g1 = r1 * r1 - w1 * w1 := by omega
  have hg2 : g2 = r2 * r2 - w2 * w2 := by omega
  have hg3 : g3 = r3 * r3 - w3 * w3 := by omega
  intro i j
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ =>
    simp only [dScaled, g0Mat, uScaled, ↓reduceIte]
    rw [hg1]
    have e1 : r2 * r3 * (r1 * r1 - w1 * w1) * (r2 * r3) =
        r2 * r3 * (r1 * r1) * (r2 * r3) - r2 * r3 * (w1 * w1) * (r2 * r3) := by
      rw [Int.mul_sub, Int.sub_mul]
    rw [e1]
    have t1 : r2 * r3 * (r1 * r1) * (r2 * r3) = r1 * r2 * r3 * (r1 * r2 * r3) := by ac_rfl
    have t2 : r2 * r3 * (w1 * w1) * (r2 * r3) = w1 * (r2 * r3) * (w1 * (r2 * r3)) := by ac_rfl
    rw [t1, t2]
  | ⟨0, _⟩, ⟨1, _⟩ =>
    simp only [dScaled, g0Mat, uScaled]
    have hne : (⟨0, by omega⟩ : Fin 3) ≠ ⟨1, by omega⟩ := by intro h; cases h
    simp only [hne, ↓reduceIte]
    have t : r2 * r3 * -(w1 * w2) * (r1 * r3) = -(w1 * (r2 * r3) * (w2 * (r1 * r3))) := by
      rw [Int.mul_neg, Int.neg_mul]; congr 1; ac_rfl
    rw [t, Int.zero_sub]
  | ⟨0, _⟩, ⟨2, _⟩ =>
    simp only [dScaled, g0Mat, uScaled]
    have hne : (⟨0, by omega⟩ : Fin 3) ≠ ⟨2, by omega⟩ := by intro h; cases h
    simp only [hne, ↓reduceIte]
    have t : r2 * r3 * -(w1 * w3) * (r1 * r2) = -(w1 * (r2 * r3) * (w3 * (r1 * r2))) := by
      rw [Int.mul_neg, Int.neg_mul]; congr 1; ac_rfl
    rw [t, Int.zero_sub]
  | ⟨1, _⟩, ⟨0, _⟩ =>
    simp only [dScaled, g0Mat, uScaled]
    have hne : (⟨1, by omega⟩ : Fin 3) ≠ ⟨0, by omega⟩ := by intro h; cases h
    simp only [hne, ↓reduceIte]
    have t : r1 * r3 * -(w2 * w1) * (r2 * r3) = -(w2 * (r1 * r3) * (w1 * (r2 * r3))) := by
      rw [Int.mul_neg, Int.neg_mul]; congr 1; ac_rfl
    rw [t, Int.zero_sub]
  | ⟨1, _⟩, ⟨1, _⟩ =>
    simp only [dScaled, g0Mat, uScaled, ↓reduceIte]
    rw [hg2]
    have e2 : r1 * r3 * (r2 * r2 - w2 * w2) * (r1 * r3) =
        r1 * r3 * (r2 * r2) * (r1 * r3) - r1 * r3 * (w2 * w2) * (r1 * r3) := by
      rw [Int.mul_sub, Int.sub_mul]
    rw [e2]
    have t1 : r1 * r3 * (r2 * r2) * (r1 * r3) = r1 * r2 * r3 * (r1 * r2 * r3) := by ac_rfl
    have t2 : r1 * r3 * (w2 * w2) * (r1 * r3) = w2 * (r1 * r3) * (w2 * (r1 * r3)) := by ac_rfl
    rw [t1, t2]
  | ⟨1, _⟩, ⟨2, _⟩ =>
    simp only [dScaled, g0Mat, uScaled]
    have hne : (⟨1, by omega⟩ : Fin 3) ≠ ⟨2, by omega⟩ := by intro h; cases h
    simp only [hne, ↓reduceIte]
    have t : r1 * r3 * -(w2 * w3) * (r1 * r2) = -(w2 * (r1 * r3) * (w3 * (r1 * r2))) := by
      rw [Int.mul_neg, Int.neg_mul]; congr 1; ac_rfl
    rw [t, Int.zero_sub]
  | ⟨2, _⟩, ⟨0, _⟩ =>
    simp only [dScaled, g0Mat, uScaled]
    have hne : (⟨2, by omega⟩ : Fin 3) ≠ ⟨0, by omega⟩ := by intro h; cases h
    simp only [hne, ↓reduceIte]
    have t : r1 * r2 * -(w3 * w1) * (r2 * r3) = -(w3 * (r1 * r2) * (w1 * (r2 * r3))) := by
      rw [Int.mul_neg, Int.neg_mul]; congr 1; ac_rfl
    rw [t, Int.zero_sub]
  | ⟨2, _⟩, ⟨1, _⟩ =>
    simp only [dScaled, g0Mat, uScaled]
    have hne : (⟨2, by omega⟩ : Fin 3) ≠ ⟨1, by omega⟩ := by intro h; cases h
    simp only [hne, ↓reduceIte]
    have t : r1 * r2 * -(w3 * w2) * (r1 * r3) = -(w3 * (r1 * r2) * (w2 * (r1 * r3))) := by
      rw [Int.mul_neg, Int.neg_mul]; congr 1; ac_rfl
    rw [t, Int.zero_sub]
  | ⟨2, _⟩, ⟨2, _⟩ =>
    simp only [dScaled, g0Mat, uScaled, ↓reduceIte]
    rw [hg3]
    have e3 : r1 * r2 * (r3 * r3 - w3 * w3) * (r1 * r2) =
        r1 * r2 * (r3 * r3) * (r1 * r2) - r1 * r2 * (w3 * w3) * (r1 * r2) := by
      rw [Int.mul_sub, Int.sub_mul]
    rw [e3]
    have t1 : r1 * r2 * (r3 * r3) * (r1 * r2) = r1 * r2 * r3 * (r1 * r2 * r3) := by ac_rfl
    have t2 : r1 * r2 * (w3 * w3) * (r1 * r2) = w3 * (r1 * r2) * (w3 * (r1 * r2)) := by ac_rfl
    rw [t1, t2]
