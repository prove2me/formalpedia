-- Prove2me | solution 1 for Romaniv2026ClearRings.matrix_isClearRing
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T08:38:47.313909+00:00
-- url     : https://prove2.me/submissions/828bcc11-c528-40ca-83ec-98d54bedf1e4

import Definitions.hex_e2.hex_3d.Def_Romaniv2026ClearRings_Defs
import Mathlib

open Matrix

open Romaniv2026ClearRings

namespace P2M_28830e09

open Romaniv2026ClearRings Matrix

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] {T : Type*} [Ring T]

lemma isUnit_fromBlocks_diag {A : Matrix m m T} {D : Matrix n n T}
    (hA : IsUnit A) (hD : IsUnit D) : IsUnit (fromBlocks A 0 0 D) := by
  obtain ⟨a, rfl⟩ := hA
  obtain ⟨d, rfl⟩ := hD
  refine isUnit_iff_exists.mpr ⟨fromBlocks (↑a⁻¹) 0 0 (↑d⁻¹), ?_, ?_⟩
  · rw [fromBlocks_multiply, ← fromBlocks_one]
    simp
  · rw [fromBlocks_multiply, ← fromBlocks_one]
    simp

lemma isUnit_fromBlocks_lower (X : Matrix n m T) :
    IsUnit (fromBlocks (1 : Matrix m m T) 0 X (1 : Matrix n n T)) := by
  refine isUnit_iff_exists.mpr ⟨fromBlocks 1 0 (-X) 1, ?_, ?_⟩
  · rw [fromBlocks_multiply, ← fromBlocks_one]
    simp
  · rw [fromBlocks_multiply, ← fromBlocks_one]
    simp

lemma isUnit_fromBlocks_upper (Y : Matrix m n T) :
    IsUnit (fromBlocks (1 : Matrix m m T) Y 0 (1 : Matrix n n T)) := by
  refine isUnit_iff_exists.mpr ⟨fromBlocks 1 (-Y) 0 1, ?_, ?_⟩
  · rw [fromBlocks_multiply, ← fromBlocks_one]
    simp
  · rw [fromBlocks_multiply, ← fromBlocks_one]
    simp

lemma block_clear (hm : IsClearRing (Matrix m m T)) (hn : IsClearRing (Matrix n n T)) :
    IsClearRing (Matrix (m ⊕ n) (m ⊕ n) T) := by
  intro M
  rw [← fromBlocks_toBlocks M]
  obtain ⟨R1, U1, ⟨V1, hV1, hR1⟩, hU1, hA⟩ := hm M.toBlocks₁₁
  obtain ⟨W1, hUW, hWU⟩ := isUnit_iff_exists.mp hU1
  obtain ⟨R2, U2, ⟨V2, hV2, hR2⟩, hU2, hS⟩ :=
    hn (M.toBlocks₂₂ - M.toBlocks₂₁ * W1 * M.toBlocks₁₂)
  refine ⟨fromBlocks R1 0 0 R2, fromBlocks U1 M.toBlocks₁₂ M.toBlocks₂₁ (M.toBlocks₂₂ - R2),
    ⟨fromBlocks V1 0 0 V2, isUnit_fromBlocks_diag hV1 hV2, ?_⟩, ?_, ?_⟩
  · simp [fromBlocks_multiply, hR1, hR2]
  · have hfac : fromBlocks U1 M.toBlocks₁₂ M.toBlocks₂₁ (M.toBlocks₂₂ - R2) =
        fromBlocks (1 : Matrix m m T) 0 (M.toBlocks₂₁ * W1) (1 : Matrix n n T) *
          fromBlocks U1 0 0 U2 * fromBlocks (1 : Matrix m m T) (W1 * M.toBlocks₁₂) 0
            (1 : Matrix n n T) := by
      rw [fromBlocks_multiply, fromBlocks_multiply]
      have e1 : M.toBlocks₂₁ * W1 * U1 = M.toBlocks₂₁ := by
        rw [Matrix.mul_assoc, hWU, Matrix.mul_one]
      have e2 : U1 * (W1 * M.toBlocks₁₂) = M.toBlocks₁₂ := by
        rw [← Matrix.mul_assoc, hUW, Matrix.one_mul]
      have e3 : M.toBlocks₂₂ - R2 = M.toBlocks₂₁ * W1 * M.toBlocks₁₂ + U2 := by
        rw [sub_eq_iff_eq_add] at hS
        rw [hS]
        abel
      simp [e1, e2, e3, Matrix.mul_assoc]
    rw [hfac]
    exact ((isUnit_fromBlocks_lower _).mul (isUnit_fromBlocks_diag hU1 hU2)).mul
      (isUnit_fromBlocks_upper _)
  · rw [fromBlocks_add, ← hA]
    simp

lemma clear_of_ringEquiv {R S : Type*} [Ring R] [Ring S] (e : R ≃+* S) (h : IsClearRing R) :
    IsClearRing S := by
  intro a
  obtain ⟨r, u, ⟨v, hv, hr⟩, hu, ha⟩ := h (e.symm a)
  refine ⟨e r, e u, ⟨e v, hv.map e, by rw [← map_mul, ← map_mul, hr]⟩, hu.map e, ?_⟩
  rw [← map_add, ← ha, RingEquiv.apply_symm_apply]

lemma clear_of_subsingleton {R : Type*} [Ring R] [Subsingleton R] : IsClearRing R := by
  intro a
  exact ⟨0, a, ⟨1, isUnit_one, by simp⟩, isUnit_of_subsingleton a, by simp⟩

end P2M_28830e09

theorem solution (T : Type) [Ring T] (hT : IsClearRing T) (n : ℕ) :
    IsClearRing (Matrix (Fin n) (Fin n) T) := by
  induction n with
  | zero => exact P2M_28830e09.clear_of_subsingleton
  | succ k ih =>
    have h1 : IsClearRing (Matrix (Fin 1) (Fin 1) T) :=
      P2M_28830e09.clear_of_ringEquiv (Matrix.uniqueRingEquiv).symm hT
    have h2 := P2M_28830e09.block_clear ih h1
    exact P2M_28830e09.clear_of_ringEquiv (Matrix.reindexRingEquiv T finSumFinEquiv) h2

