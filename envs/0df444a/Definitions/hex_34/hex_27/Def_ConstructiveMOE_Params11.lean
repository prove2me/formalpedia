-- Prove2me | Definitions.hex_34.hex_27.Def_ConstructiveMOE_Params11
-- name    : ConstructiveMOE_Params11
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:35:17.817803+00:00
-- url     : https://prove2.me/theorems/3427a673-970b-5dbb-b342-45e6877d5ee3
-- title:
--   The parameters of Theorem 1.1 ($k=2^{32}$, $L=25/8$, $\eta=64k$, $m=350k(k-1)$) and its channel $\Phi$, unitaries $U_j$ and damping operator $F$
-- statement:
--   $k=2^{32}$, $r=k(k-1)$, $L=25/8$ (4.16), $\eta:=64k$, $m=350r$; then $M=(16k^2)^{4m}=2^{272m}$, $G=SL_2(\mathbb Z/M\mathbb Z)$ and $d=|G|$. `Phi11`, `U11`, `F11` are the channel (1.3), the unitaries (3.3) and the damping operator (3.13) for these parameters.
-- source:
--   L. Shou, A. V. Gorshkov, A constructive violation of additivity of minimum output von Neumann entropy, arXiv:2609.23946v2, Section 4.1, pp. 10–11, (4.16)–(4.19); Theorem 1.1, p. 2

import Mathlib
import Definitions.hex_3c.hex_d9.Def_ConstructiveMOE_Damping

open Matrix

/-!
# The parameters of Theorem 1.1 and its channel `Φ`

Shou–Gorshkov, arXiv:2609.23946v2, Section 4.1, pp. 10–11, (4.16)–(4.19); Theorem 1.1, p. 2.

`k = 2^32`, `r = k(k − 1)`, `L = 25/8 = 3.125` (4.16), `η := 64k` (so `ε = √r/η ≤ 1/64`),
`m = 350r`; then `n = 16m + 8m log₂ k = 272m`, `M = 2^n = (16k²)^{4m}`, `G = SL₂(Z/MZ)` and
`d = |G| = 3 · 2^{3n−2}` (4.19). `Φ₁₁` is the channel (1.3) for these parameters, with unitaries
`U₁₁ j` and damping operator `F₁₁`.
-/

namespace ConstructiveMOE

noncomputable section

/-- `k = 2^32` (Theorem 1.1, (4.17)). -/
def k11 : ℕ := 2 ^ 32

instance k11_neZero : NeZero k11 := ⟨by unfold k11; positivity⟩

/-- `r = k(k − 1)` (p. 11). -/
def r11 : ℕ := k11 * (k11 - 1)

/-- `m = 350r` (p. 11). -/
def m11 : ℕ := 350 * r11

/-- `η := 64k` (p. 11). -/
def eta11 : ℕ := 64 * k11

/-- `L = 3.125 = 25/8` (4.16). -/
def L11 : ℝ := 25 / 8

/-- The input group `G = SL₂(Z/MZ)`, `M = (16k²)^{4m} = 2^{272m}`, of Theorem 1.1. -/
abbrev G11 := SLmod k11 m11

/-- The unitaries `U_1, …, U_k` of Theorem 1.1 (3.3). -/
def U11 : Fin k11 → Matrix G11 G11 ℂ := Ugen k11 m11

/-- The hermitian damping operator `F` of Theorem 1.1 (3.13). -/
def F11 : Matrix G11 G11 ℂ := Fdamp k11 m11 eta11 L11

/-- The channel `Φ : M_d(C) → M_k(C)` of Theorem 1.1 (1.3). -/
def Phi11 : Matrix G11 G11 ℂ → Matrix (Fin k11) (Fin k11) ℂ := Phi k11 m11 eta11 L11

end

end ConstructiveMOE


