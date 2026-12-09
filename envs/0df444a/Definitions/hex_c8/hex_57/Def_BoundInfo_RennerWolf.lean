-- Prove2me | Definitions.hex_c8.hex_57.Def_BoundInfo_RennerWolf
-- name    : BoundInfo_RennerWolf
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:27:02.257426+00:00
-- url     : https://prove2.me/theorems/c857eef9-43de-540e-937b-abe2000477aa
-- title:
--   The Renner–Wolf candidate of Appendix H
-- statement:
--   $X,Y\in\{0,1,2,3\}$ (`Fin 4`), $a\ge0$, $c_a=(1+8a)^{-1}$, $E_{xy}$ the matrix unit. Eve has two shared symbols with slices
--   $$M_0=c_a\big(\tfrac18E_{00}+\tfrac18E_{11}+\tfrac14E_{22}\big),\qquad M_1=c_a\big(\tfrac18E_{01}+\tfrac18E_{10}+\tfrac14E_{33}\big)$$
--   (H.1), and for every cross-block cell $(x,y)\in(\{0,1\}\times\{2,3\})\cup(\{2,3\}\times\{0,1\})$ (H.2) the unique symbol $(x,y)$ with slice $c_a\,a\,E_{xy}$ (H.3). The honest marginal is (H.4).
--
--   **Formalization Note** Eve's alphabet is `Fin 2 ⊕ {p : Fin 4 × Fin 4 // IsCrossCell p}`.
-- source:
--   Pauwels, Gisin, Renner, arXiv:2607.25838v2, Eqs. (H.1)-(H.4), p. 14

import Mathlib
import Definitions.hex_94.hex_d0.Def_BoundInfo_InfoTheory

set_option autoImplicit false

open Classical

noncomputable section

/-!
The Renner–Wolf candidate of Appendix H (Pauwels, Gisin, Renner, arXiv:2607.25838v2,
Eqs. (H.1)-(H.4), p. 14). `X, Y ∈ {0,1,2,3}` are `Fin 4`; `c_a = (1 + 8a)⁻¹`.
Eve's alphabet is the two shared symbols `0, 1` (`Sum.inl`) together with one symbol for every
cross-block cell `(x, y) ∈ ({0,1} × {2,3}) ∪ ({2,3} × {0,1})` (`Sum.inr`).
-/

namespace BoundInfo

/-- The cross-block cells (H.2): `({0,1} × {2,3}) ∪ ({2,3} × {0,1})`. -/
def IsCrossCell (p : Fin 4 × Fin 4) : Prop :=
  ((p.1 : ℕ) < 2 ∧ 2 ≤ (p.2 : ℕ)) ∨ (2 ≤ (p.1 : ℕ) ∧ (p.2 : ℕ) < 2)

/-- Eve's alphabet for the Renner–Wolf candidate. -/
abbrev RWEve := Fin 2 ⊕ {p : Fin 4 × Fin 4 // IsCrossCell p}

/-- `c_a = (1 + 8a)⁻¹`. -/
def rwConst (a : ℝ) : ℝ := (1 + 8 * a)⁻¹

/-- The two shared slices (H.1) without the factor `c_a`:
`M₀/c_a = E₀₀/8 + E₁₁/8 + E₂₂/4`, `M₁/c_a = E₀₁/8 + E₁₀/8 + E₃₃/4`. -/
def rwSharedSlice : Fin 2 → Matrix (Fin 4) (Fin 4) ℝ :=
  fun s => if s = 0 then
      !![1/8, 0, 0, 0; 0, 1/8, 0, 0; 0, 0, 1/4, 0; 0, 0, 0, 0]
    else
      !![0, 1/8, 0, 0; 1/8, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1/4]

/-- The Renner–Wolf candidate source: `P(x, y, s) = c_a M_s(x, y)` for the shared symbols, and the
cross-block symbol `(x', y')` has slice `c_a a E_{x'y'}` (H.3). -/
def rwSource (a : ℝ) : Fin 4 × Fin 4 × RWEve → ℝ :=
  fun p => match p.2.2 with
    | Sum.inl s => rwConst a * rwSharedSlice s p.1 p.2.1
    | Sum.inr c => if c.1 = (p.1, p.2.1) then rwConst a * a else 0

end BoundInfo


