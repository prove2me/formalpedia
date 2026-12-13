-- Prove2me | Definitions.hex_af.hex_20.Def_LorchLinear_v3
-- name    : LorchLinear_v3
-- status  : Definition
-- author  : @Yuxuan Xu
-- created : 2026-12-13T14:23:52.497552+00:00
-- url     : https://prove2.me/theorems/af20d233-b20d-5f9e-abc7-74ff5a32c3a2
-- title:
--   Lorch linear construction, corrected zero-based column corrections
-- statement:
--   Lorch's matrix, special vector, digit maps and inverse-location construction, with both column corrections faithful to the paper: $k+3\le r$ with sign power $r-k$ for the first, and $r\le k\wedge k+3\le 2r$ with sign power $2r-k$ for the second. These bounds are empty at $r=2$ and avoid natural-subtraction artefacts.
-- source:
--   John Lorch, *Linear Type-p Most-Perfect Squares*, arXiv:1712.09600v1, §§3--4, equations (1)--(3), pp. 4--6, https://arxiv.org/abs/1712.09600v1. Correct reindexing of $j_{\rm one-based}=k_{\rm zero-based}+1$; checked that the correction sums are empty at $r=2$ and that $M\delta=e_0+e_r$ for representative primes/orders.

import Mathlib
import Definitions.hex_fa.hex_2a.Def_LorchTypeP

set_option autoImplicit false

/-!
# Lorch's linear construction over a prime field, version 3

The first- and second-column corrections use the exact zero-based ranges
`k.val + 3 ≤ r` and `r ≤ k.val ∧ k.val + 3 ≤ 2 * r`, which are empty for `r = 2`
without relying on natural-number subtraction. The corresponding sign exponents
are `r - k.val` and `2 * r - k.val`. The other definitions are unchanged.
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
  ∑ k : Fin (2 * r), if k.val + 3 ≤ r then
    (-1 : ZMod p) ^ (r - k.val) * (Ltilde r i k : ZMod p) else 0

/-- The correction sum for the last specially modified column. -/
noncomputable def corrLast (r : ℕ) (i : Fin (2 * r)) : ZMod p :=
  ∑ k : Fin (2 * r), if r ≤ k.val ∧ k.val + 3 ≤ 2 * r then
    (-1 : ZMod p) ^ (2 * r - k.val) * (Ltilde r i k : ZMod p) else 0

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


