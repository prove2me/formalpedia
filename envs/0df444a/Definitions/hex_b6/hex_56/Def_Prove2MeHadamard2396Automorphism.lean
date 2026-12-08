-- Prove2me | Definitions.hex_b6.hex_56.Def_Prove2MeHadamard2396Automorphism
-- name    : Prove2MeHadamard2396Automorphism
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T06:14:15.998398+00:00
-- url     : https://prove2.me/theorems/b6562a4d-05a4-5b3d-acbf-886be1bb4470
-- title:
--   Automorphism order 479 is impossible for a Hadamard matrix of order 2396 — definitions
-- statement:
--   The binary sign convention represents entries by ±1, so the orthogonality test uses exact integer products. A signed action permutes rows and columns independently and multiplies them by prescribed signs. The preserving pairs are counted as the signed row-column stabilizer.
-- source:
--   Egan–Kotsireas–London–Ó Catháin, frontier Table 5, order 2396 automorphism obstruction, https://arxiv.org/html/2610.27175v2

import Mathlib

namespace Prove2MeHadamard2396Automorphism

def sign (b : Bool) : ℤ := if b then 1 else -1

def Hadamard {n : ℕ} (H : Fin n → Fin n → Bool) : Prop :=
  ∀ i j : Fin n, i ≠ j → (∑ k, sign (H i k)*sign (H j k))=0

structure SignedAction (n : ℕ) where
  row : Equiv.Perm (Fin n)
  col : Equiv.Perm (Fin n)
  rowSign : Fin n → Bool
  colSign : Fin n → Bool

def Preserves {n : ℕ} (H : Fin n → Fin n → Bool) (a : SignedAction n) : Prop :=
  ∀ i j : Fin n, sign (a.rowSign i)*sign (a.colSign j)*sign (H (a.row i) (a.col j))=sign (H i j)

end Prove2MeHadamard2396Automorphism


