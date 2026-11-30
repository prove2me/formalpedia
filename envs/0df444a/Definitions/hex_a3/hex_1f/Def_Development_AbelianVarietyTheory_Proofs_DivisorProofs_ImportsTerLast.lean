-- Prove2me | Definitions.hex_a3.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsTerLast
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsTerLast
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T11:46:43.168137+00:00
-- url     : https://prove2.me/theorems/a31fce9f-43aa-59fb-b78f-7175fbe3f446
-- title:
--   Imports Ter Last
-- statement:
--   Definitions and structural lemmas for Imports Ter Last, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ImportsTerLast.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace GlobalTheory.AbelianSumIdentitySecond
open Matrix
theorem main {R : Type} [CommRing R] {n r : ℕ} {X Y : Matrix (Fin n) (Fin r) R}
    {Xs Ys : Matrix (Fin r) (Fin n) R}
    (h1 : Xs * X = (0 : Matrix (Fin r) (Fin r) R)) (h2 : Ys * Y = (0 : Matrix (Fin r) (Fin r) R))
    (h3 : Xs * Y = (1 : Matrix (Fin r) (Fin r) R)) (h4 : Ys * X = (1 : Matrix (Fin r) (Fin r) R))
    (A B A' B' : Matrix (Fin r) (Fin r) R) :
    ((1 : Matrix (Fin n) (Fin n) R) + X * A * Ys + Y * B * Xs) *
        ((1 : Matrix (Fin n) (Fin n) R) + X * A' * Ys + Y * B' * Xs) =
      (1 : Matrix (Fin n) (Fin n) R) + X * (A + A' + A * A') * Ys + Y * (B + B' + B * B') * Xs := by
  have e1 : X * A * Ys * (X * A' * Ys) = X * (A * A') * Ys := by
    calc X * A * Ys * (X * A' * Ys) = X * A * (Ys * X) * A' * Ys := by
          simp only [Matrix.mul_assoc]
      _ = X * (A * A') * Ys := by rw [h4, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have e2 : X * A * Ys * (Y * B' * Xs) = 0 := by
    calc X * A * Ys * (Y * B' * Xs) = X * A * (Ys * Y) * B' * Xs := by
          simp only [Matrix.mul_assoc]
      _ = 0 := by rw [h2]; simp
  have e3 : Y * B * Xs * (X * A' * Ys) = 0 := by
    calc Y * B * Xs * (X * A' * Ys) = Y * B * (Xs * X) * A' * Ys := by
          simp only [Matrix.mul_assoc]
      _ = 0 := by rw [h1]; simp
  have e4 : Y * B * Xs * (Y * B' * Xs) = Y * (B * B') * Xs := by
    calc Y * B * Xs * (Y * B' * Xs) = Y * B * (Xs * Y) * B' * Xs := by
          simp only [Matrix.mul_assoc]
      _ = Y * (B * B') * Xs := by rw [h3, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, e1, e2, e3, e4]
  abel
end GlobalTheory.AbelianSumIdentitySecond
example : ∀ {R : Type} [inst : CommRing R] {n r : ℕ} {X Y : Matrix (Fin n) (Fin r) R} {Xs Ys : Matrix (Fin r) (Fin n) R}, Xs * X = (0 : Matrix (Fin r) (Fin r) R) → Ys * Y = (0 : Matrix (Fin r) (Fin r) R) → Xs * Y = (1 : Matrix (Fin r) (Fin r) R) → Ys * X = (1 : Matrix (Fin r) (Fin r) R) → ∀ (A B A' B' : Matrix (Fin r) (Fin r) R), ((1 : Matrix (Fin n) (Fin n) R) + X * A * Ys + Y * B * Xs) * ((1 : Matrix (Fin n) (Fin n) R) + X * A' * Ys + Y * B' * Xs) = (1 : Matrix (Fin n) (Fin n) R) + X * (A + A' + A * A') * Ys + Y * (B + B' + B * B') * Xs := @GlobalTheory.AbelianSumIdentitySecond.main


