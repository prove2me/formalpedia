-- Prove2me | Definitions.hex_5a.hex_1b.Def_LorchLinear
-- name    : LorchLinear
-- status  : Definition
-- author  : @Yuxuan Xu
-- created : 2026-12-13T13:38:27.750955+00:00
-- url     : https://prove2.me/theorems/5a1b3174-4a6c-52e4-a1c6-161f8f298e51
-- title:
--   Lorch linear construction over $\mathbb Z_p$
-- statement:
--   The matrix and digit-vector data for Lorch's linear construction: $L_r$, $L$, $\tilde L$, the two modified columns, $\delta$, digit/location vectors, and the inverse-location definition of the constructed square. Invertibility and all construction properties are left as the corresponding theorem obligations.
-- source:
--   John Lorch, *Linear Type-p Most-Perfect Squares*, arXiv:1712.09600v1 (2017), §§3--4, equations (1)--(3), pp. 4--6, https://arxiv.org/abs/1712.09600v1

import Mathlib
import Definitions.hex_fa.hex_2a.Def_LorchTypeP

set_option autoImplicit false

/-!
# Lorch's linear construction over a prime field

The column rules of Lorch, *Linear Type-p Most-Perfect Squares*, §§3–4.
The construction uses prime `p` and `r ≥ 2`; no invertibility is assumed in the
statement layer: it is a goal of Lemma 4.1.
-/

namespace MagicSquares
namespace TypeP

open Finset

variable {p r : ℕ} [Fact p.Prime]

/-- `L_r`, with its source indices converted from one-based to zero-based. -/
def Lmat (r : ℕ) : Matrix (Fin r) (Fin r) ℕ :=
  fun i j => if i.val + j.val + 2 > r then 1 else 0

/-- The block matrix `[[0, L_r], [L_r, 0]]`. -/
def Lfull (r : ℕ) : Matrix (Fin (2 * r)) (Fin (2 * r)) ℕ :=
  fun i j =>
    if (i.val < r ∧ r ≤ j.val ∧ i.val + (j.val - r) + 2 > r) ∨
        (r ≤ i.val ∧ j.val < r ∧ (i.val - r) + j.val + 2 > r) then 1 else 0

/-- Subtract `(e₁ + e_{r+1})` from every column of `Lfull`. -/
def Ltilde (r : ℕ) : Matrix (Fin (2 * r)) (Fin (2 * r)) ℤ :=
  fun i j => (Lfull r i j : ℤ) - (if i.val = 0 ∨ i.val = r then 1 else 0)

/-- The first correction sum, converted to zero-based columns. -/
noncomputable def corrFirst (r : ℕ) (i : Fin (2 * r)) : ZMod p :=
  ∑ k : Fin (2 * r), if 1 ≤ k.val ∧ k.val ≤ r - 2 then
    (-1 : ZMod p) ^ (r - k.val + 1) * (Ltilde r i k : ZMod p) else 0

/-- The correction sum for the last specially modified column. -/
noncomputable def corrLast (r : ℕ) (i : Fin (2 * r)) : ZMod p :=
  ∑ k : Fin (2 * r), if r + 1 ≤ k.val ∧ k.val ≤ 2 * r - 2 then
    (-1 : ZMod p) ^ (2 * r - k.val + 1) * (Ltilde r i k : ZMod p) else 0

/-- Lorch's matrix `M`, defined by the three column rules rather than by the
parity-dependent display matrix. -/
noncomputable def LorchM (r : ℕ) : Matrix (Fin (2 * r)) (Fin (2 * r)) (ZMod p) :=
  fun i j =>
    (Ltilde r i j : ZMod p) + (if j.val = r - 1 then corrFirst r i else 0) +
      (if j.val = 2 * r - 1 then corrLast r i else 0)

/-- The vector `δ` of equation (3). -/
noncomputable def delta (r : ℕ) : Fin (2 * r) → ZMod p :=
  fun k => (-1 : ZMod p) ^ (r + (if k.val < r then k.val else k.val - r) + 1)

/-- The base-`p` digits of `Λ`, least-significant component first. -/
def digitVec (m Λ : ℕ) : Fin m → ZMod p :=
  fun k => ((Λ / p ^ k.val : ℕ) : ZMod p)

/-- Reassemble an integer from its base-`p` digits. -/
noncomputable def symVal (m : ℕ) (d : Fin m → ZMod p) : ℕ :=
  ∑ k : Fin m, (d k).val * p ^ k.val

/-- Row digits followed by column digits, each most-significant first. -/
noncomputable def locVec (r : ℕ) (i j : ℕ) : Fin (2 * r) → ZMod p :=
  fun k =>
    if k.val < r then ((i / p ^ (r - 1 - k.val) : ℕ) : ZMod p)
    else ((j / p ^ (r - 1 - (k.val - r)) : ℕ) : ZMod p)

/-- The constructed square at location `v`: the symbol whose location vector is `M⁻¹ v`. -/
noncomputable def linSq (r : ℕ) (M : Matrix (Fin (2 * r)) (Fin (2 * r)) (ZMod p)) :
    Square (p ^ r) ℕ :=
  fun i j => symVal (2 * r) (Matrix.mulVec M⁻¹ (locVec (p := p) r i.val j.val))

end TypeP
end MagicSquares


