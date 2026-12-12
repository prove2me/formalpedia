-- Prove2me | Definitions.hex_aa.hex_cc.Def_SymBoolDeficit_Cube
-- name    : SymBoolDeficit_Cube
-- status  : Definition
-- author  : @Chengu Wang
-- created : 2026-12-12T18:35:56.322009+00:00
-- url     : https://prove2.me/theorems/aacc544c-bfa6-5a97-8ba1-92dd4b4f9c67
-- title:
--   The Boolean cube: exact real degree, symmetry, Fourier coefficients, parity and $t$-resilience
-- statement:
--   A point $x\in\{0,1\}^n$ is encoded by its set of coordinates equal to one, so the Hamming weight $|x|$ is the size of that set.
--
--   - The **exact real degree** $\deg_{\mathbb R}(u)$ of $u:\{0,1\}^n\to\mathbb R$ is the total degree of the unique multilinear polynomial in $\mathbb R[x_1,\ldots,x_n]$ that agrees with $u$ at every point of $\{0,1\}^n$.
--   - For a profile $F$, `onCube F` is the function $x\mapsto F(|x|)\in\{0,1\}\subset\mathbb R$.
--   - A function on the cube is **symmetric** if its value depends only on $|x|$.
--   - For $S\subseteq[n]$, $\chi_S(x)=(-1)^{\sum_{i\in S}x_i}$ and $\widehat u(S)=2^{-n}\sum_{x\in\{0,1\}^n}u(x)\chi_S(x)$. The parity function is $\chi_{[n]}(x)=(-1)^{|x|}$; $u$ is balanced when $\widehat u(\varnothing)=0$.
--   - The **sign form** of $f:\{0,1\}^n\to\{0,1\}$ is $u=2f-1$.
--   - $f$ is **$t$-resilient** if it stays balanced after any $t$ of its inputs are fixed: for every set $S$ of $t$ coordinates and every assignment to them, exactly half of the inputs consistent with the assignment have $f=1$.
-- source:
--   X. Sun, C. Wang, *Degree Lower Bounds for Symmetric Boolean Functions: Breaking the Prime-Gap Barrier*, arXiv:2611.26446v1, https://arxiv.org/abs/2611.26446v1, Section 1 (exact real degree $\deg_{\mathbb R}$, symmetric functions) and Section 1.2 (Fourier coefficients $\widehat u(S)$, balancedness, parity $\chi_{[n]}$, sign form, $t$-resilience)

import Mathlib
import Definitions.hex_5b.hex_02.Def_SymBoolDeficit_Profile

/-!
# The Boolean cube: exact real degree, symmetry, Fourier coefficients, resilience

Source: X. Sun, C. Wang, *Degree Lower Bounds for Symmetric Boolean Functions: Breaking the
Prime-Gap Barrier*, Section 1 (exact real degree, symmetric functions, profiles) and
Section 1.2 (Fourier coefficients, balancedness, parity, `t`-resilience, sign form).
-/

namespace SymBoolDeficit

open Finset

/-- A point `x ∈ {0,1}^n` of the Boolean cube, encoded by its set of coordinates equal to one.
The Hamming weight `|x|` is the cardinality of this set. -/
abbrev Cube (n : ℕ) := Finset (Fin n)

/-- The real coordinates `(x_1, …, x_n) ∈ {0,1}^n` of a cube point. -/
def cubePoint {n : ℕ} (x : Cube n) : Fin n → ℝ := fun i => if i ∈ x then 1 else 0

/-- The exact real degree `deg_ℝ(u)`: the total degree of the unique multilinear real polynomial
that agrees with `u` at every point of `{0,1}^n`. (The set below is the singleton containing
that degree.) -/
noncomputable def exactRealDegree {n : ℕ} (u : Cube n → ℝ) : ℕ :=
  sInf {d : ℕ | ∃ p : MvPolynomial (Fin n) ℝ, (∀ i, p.degreeOf i ≤ 1) ∧
    (∀ x : Cube n, MvPolynomial.eval (cubePoint x) p = u x) ∧ p.totalDegree = d}

/-- The real-valued function `x ↦ F(|x|)` on `{0,1}^n` defined by a profile `F`. -/
def onCube {n : ℕ} (F : Profile n) : Cube n → ℝ := fun x =>
  boolValue (K := ℝ) (F ⟨x.card, Nat.lt_succ_of_le (by simpa using x.card_le_univ)⟩)

/-- A function on the cube is symmetric if its value depends only on the Hamming weight. -/
def IsSymmetric {n : ℕ} {β : Type} (f : Cube n → β) : Prop :=
  ∀ x y : Cube n, x.card = y.card → f x = f y

/-- The Fourier character `χ_S(x) = (-1)^{∑_{i ∈ S} x_i}`. -/
def character {n : ℕ} (S x : Cube n) : ℝ := (-1) ^ (S ∩ x).card

/-- The parity function `χ_{[n]}(x) = (-1)^{|x|}`. -/
def parity {n : ℕ} (x : Cube n) : ℝ := character Finset.univ x

/-- The Fourier coefficient `û(S) = 2^{-n} ∑_{x ∈ {0,1}^n} u(x) χ_S(x)`. -/
noncomputable def fourierCoeff {n : ℕ} (u : Cube n → ℝ) (S : Cube n) : ℝ :=
  (2 : ℝ)⁻¹ ^ n * ∑ x : Cube n, u x * character S x

/-- The sign form `u = 2f - 1 : {0,1}^n → {-1, 1}` of a Boolean function `f`. -/
def signForm {n : ℕ} (f : Cube n → Bool) : Cube n → ℝ := fun x => 2 * boolValue (K := ℝ) (f x) - 1

/-- `f` is `t`-resilient: it stays balanced after any `t` of its inputs are fixed. That is, for
every set `S` of `t` coordinates and every assignment of those coordinates (the set `a ⊆ S` of
coordinates set to one), among the inputs `x` agreeing with that assignment on `S`, exactly as
many have `f(x) = 1` as have `f(x) = 0`. -/
def IsResilient {n : ℕ} (t : ℕ) (f : Cube n → Bool) : Prop :=
  ∀ S : Cube n, S.card = t → ∀ a ∈ S.powerset,
    (univ.filter (fun x : Cube n => x ∩ S = a ∧ f x = true)).card =
      (univ.filter (fun x : Cube n => x ∩ S = a ∧ f x = false)).card

end SymBoolDeficit


