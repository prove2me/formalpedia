-- Prove2me | Definitions.hex_5b.hex_02.Def_SymBoolDeficit_Profile
-- name    : SymBoolDeficit_Profile
-- status  : Definition
-- author  : @Chengu Wang
-- created : 2026-12-12T18:35:37.298885+00:00
-- url     : https://prove2.me/theorems/5b0292c8-a757-50dd-b7d1-19bcc1ee3423
-- title:
--   Boolean profiles, the interpolation degree $\deg q_F$, the deficit $\delta(F)$ and $\Delta(n)$
-- statement:
--   A **profile** on $n$ variables is a function $F:\{0,\ldots,n\}\to\{0,1\}$; it records the value $F(|x|)$ of a symmetric Boolean function $f:\{0,1\}^n\to\{0,1\}$ at Hamming weight $|x|$. It is **nonconstant** if it takes both values.
--
--   For real (or rational) data $G$ on the grid $\{0,\ldots,N\}$, $q_G$ denotes the unique polynomial of degree at most $N$ with $q_G(x)=G(x)$ for $x=0,\ldots,N$ (Lagrange interpolation; `gridInterpolant`). For a profile, $q_F\in\mathbb Q[X]$ interpolates the $0/1$ values of $F$, and
--   $$\delta(F)=n-\deg q_F,\qquad \Delta(n)=\max_{F\ \text{nonconstant}}\delta(F)$$
--   are the **degree deficit** of $F$ and the maximal deficit on $n$ variables. (`maxDeficit 0 = 0`, since there is no nonconstant profile for $n=0$.)
--
--   The **sign word** of $F$ is $Z_k=2F(k)-1\in\{-1,1\}$ for $0\le k\le n$ (set to $0$ for $k>n$, where the source does not use it), and $\ell=\log(n+3)$ is the logarithmic scale used throughout the paper.
-- source:
--   X. Sun, C. Wang, *Degree Lower Bounds for Symmetric Boolean Functions: Breaking the Prime-Gap Barrier*, arXiv:2611.26446v1, https://arxiv.org/abs/2611.26446v1, Section 1 (definitions of the profile $F$, $q_F$, $\delta(F)$, $\Delta(n)$), Section 3.1 ($\ell=\log(n+3)$) and equation (3.2) (sign word $Z_k=2F(k)-1$)

import Mathlib

/-!
# Boolean profiles, interpolation degree and the degree deficit

Source: X. Sun, C. Wang, *Degree Lower Bounds for Symmetric Boolean Functions: Breaking the
Prime-Gap Barrier*, Section 1 (profile `F`, `q_F`, `δ(F)`, `Δ(n)`), Section 3.1 (conventions,
`ℓ = log(n+3)`) and equation (3.3) (sign word `Z_k = 2F(k) - 1`).
-/

namespace SymBoolDeficit

open Polynomial

/-- A Boolean profile on the grid `0, …, n`: the value `F(k)` of a symmetric Boolean function at
Hamming weight `k`. -/
abbrev Profile (n : ℕ) := Fin (n + 1) → Bool

/-- A profile is nonconstant if it takes both values. -/
def Nonconstant {n : ℕ} (F : Profile n) : Prop := ∃ i j : Fin (n + 1), F i ≠ F j

/-- The Boolean values `false ↦ 0`, `true ↦ 1` in a ring. -/
def boolValue {K : Type} [Zero K] [One K] (b : Bool) : K := if b then 1 else 0

/-- The unique polynomial of degree at most `N` taking the prescribed values `H(x)` at the grid
points `x = 0, 1, …, N` (Lagrange interpolation). -/
noncomputable def gridInterpolant {K : Type} [Field K] {N : ℕ} (H : Fin (N + 1) → K) : K[X] :=
  Lagrange.interpolate Finset.univ (fun i : Fin (N + 1) => (i.val : K)) H

/-- `q_F ∈ ℚ[X]`: the polynomial of degree at most `n` interpolating the 0/1 values of `F`
on the grid `0, …, n`. -/
noncomputable def interpolant {n : ℕ} (F : Profile n) : ℚ[X] :=
  gridInterpolant (fun i => boolValue (K := ℚ) (F i))

/-- `deg q_F` (for a nonconstant profile `q_F ≠ 0`). -/
noncomputable def degree {n : ℕ} (F : Profile n) : ℕ := (interpolant F).natDegree

/-- The degree deficit `δ(F) = n - deg q_F`. -/
noncomputable def deficit {n : ℕ} (F : Profile n) : ℕ := n - degree F

open Classical in
/-- `Δ(n)`: the largest deficit of a nonconstant profile on `0, …, n` (value `0` if there is no
nonconstant profile, i.e. only for `n = 0`). -/
noncomputable def maxDeficit (n : ℕ) : ℕ :=
  (Finset.univ.filter (fun F : Profile n => Nonconstant F)).sup deficit

/-- The sign word `Z_k = 2F(k) - 1 ∈ {-1, 1}` for `0 ≤ k ≤ n`; it is set to `0` for `k > n`,
where the source does not define it. -/
def signWord {n : ℕ} (F : Profile n) (k : ℕ) : ℤ :=
  if h : k ≤ n then (if F ⟨k, Nat.lt_succ_of_le h⟩ then 1 else -1) else 0

/-- `ℓ = log(n + 3)` (natural logarithm). -/
noncomputable def ellOf (n : ℕ) : ℝ := Real.log (n + 3)

end SymBoolDeficit


