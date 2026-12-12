-- Prove2me | Definitions.hex_47.hex_94.Def_SymBoolFunc_Basic
-- name    : SymBoolFunc_Basic
-- status  : Definition
-- author  : @Chengu Wang
-- created : 2026-12-12T20:15:52.761358+00:00
-- url     : https://prove2.me/theorems/4794979d-90b9-5b6e-b121-26054c3e325b
-- title:
--   Boolean profiles, grid interpolant $q_F$, degree, deficit $\delta(F)$ and maximal deficit $\Delta(n)$
-- statement:
--   This bundle sets up the basic objects of the problem (Section 1, *Introduction*).
--
--   - **`Profile n`**: a Boolean *profile* on $\{0,\ldots,n\}$, i.e. a map $F:\{0,\ldots,n\}\to\{0,1\}$ (encoded as `Fin (n+1) → Bool`). A symmetric Boolean function $f$ on $\{0,1\}^n$ is $f(x)=F(|x|)$.
--   - **`Nonconstant F`**: $F$ is nonconstant, i.e. there are $i,j$ with $F(i)\neq F(j)$.
--   - **`boolValue b`**: the value of a Boolean in a ring, $\mathrm{true}\mapsto 1$, $\mathrm{false}\mapsto 0$ (with the two `@[simp]` evaluation rules).
--   - **`gridInterpolant H`**: for a field $K$ of characteristic zero and data $H:\{0,\ldots,n\}\to K$, the Lagrange interpolant, i.e. the unique polynomial of degree at most $n$ with $q(i)=H(i)$ for $i=0,\ldots,n$. The accompanying lemmas record injectivity of the grid $i\mapsto i$, the interpolation property, uniqueness (any $p$ with $\deg p<n+1$ and the same grid values equals the interpolant), and that constant data interpolate to the constant polynomial.
--   - **`interpolant F`**: the polynomial $q_F\in\mathbb Q[X]$ of degree at most $n$ interpolating the $0/1$ values of $F$ on the grid; `eval_interpolant` states $q_F(i)=F(i)$.
--   - **`degree F`** $=\deg q_F$ (natural-number degree).
--   - **`deficit F`** $=\delta(F)=n-\deg q_F$.
--   - **`maxDeficit n`** $=\Delta(n)=\max_{F\ \text{nonconstant}}\delta(F)$, taken to be $0$ if there is no nonconstant profile.
--
--   $$\delta(F)=n-\deg q_F,\qquad \Delta(n)=\max_{F\text{ nonconstant}}\delta(F).$$
--
--   These are the quantities of the main result: Theorem 1.2 asserts $\Delta(n)\le Cn^{1/3}(\log n)^{2/3}$, and every later module works with a nonconstant profile of large deficit.
--
--   **Formalization Note.** The degree is Mathlib's `natDegree`, so the zero polynomial (constant-false profile) has degree $0$; that profile is constant and is excluded from $\Delta(n)$. The subtraction $n-\deg q_F$ is truncated, which is harmless since $\deg q_F\le n$.
-- source:
--   X. Sun, C. Wang, Degree Lower Bounds for Symmetric Boolean Functions, arXiv:2611.26446v1, https://arxiv.org/abs/2611.26446, Section 1 (Introduction): definition of $q_F$, $\delta(F)$, $\Delta(n)$; used in Theorem 1.2 and Lemma 3.1. Lean source: https://github.com/wcgbg/sym-bool-func-deg/blob/4d9a59ca028f5098e3cd303ebea71ac7882a842c/lean/SymBoolFunc/Basic.lean

import Mathlib

namespace SymBoolFunc

open Polynomial

/-- Values at the integer weights of an `n`-variable Boolean function. -/
abbrev Profile (n : ℕ) := Fin (n + 1) → Bool

/-- Constants are excluded from the degree-deficit problem. -/
def Nonconstant {n : ℕ} (F : Profile n) : Prop := ∃ i j, F i ≠ F j

/-- The values zero and one in a coefficient ring. -/
def boolValue {K : Type*} [Zero K] [One K] (b : Bool) : K := if b then 1 else 0

@[simp] theorem boolValue_false {K : Type*} [Zero K] [One K] :
    boolValue (K := K) false = 0 := rfl

@[simp] theorem boolValue_true {K : Type*} [Zero K] [One K] :
    boolValue (K := K) true = 1 := rfl

section Interpolation

variable {K : Type*} [Field K] [CharZero K] {n : ℕ}

theorem grid_injective : Function.Injective (fun i : Fin (n + 1) => (i.val : K)) := by
  intro i j h
  exact Fin.ext (Nat.cast_injective h)

/-- The unique polynomial of degree at most `n` with the prescribed grid values. -/
noncomputable def gridInterpolant (H : Fin (n + 1) → K) : K[X] :=
  Lagrange.interpolate Finset.univ (fun i => (i.val : K)) H

@[simp] theorem eval_gridInterpolant (H : Fin (n + 1) → K) (i : Fin (n + 1)) :
    (gridInterpolant H).eval (i.val : K) = H i :=
  Lagrange.eval_interpolate_at_node H grid_injective.injOn (Finset.mem_univ i)

theorem eq_gridInterpolant {p : K[X]} (hp : p.degree < (n + 1 : ℕ))
    (H : Fin (n + 1) → K) (heval : ∀ i, p.eval (i.val : K) = H i) :
    p = gridInterpolant H := by
  apply Lagrange.eq_interpolate_of_eval_eq H
    (grid_injective (K := K) (n := n)).injOn
  · simpa using hp
  · exact fun i _ => heval i

@[simp] theorem gridInterpolant_const (c : K) :
    gridInterpolant (fun _ : Fin (n + 1) => c) = C c := by
  symm
  apply eq_gridInterpolant
  · exact lt_of_le_of_lt degree_C_le (by exact_mod_cast Nat.zero_lt_succ n)
  · simp

end Interpolation

/-- Rational interpolation of a Boolean profile. -/
noncomputable def interpolant {n : ℕ} (F : Profile n) : ℚ[X] :=
  gridInterpolant (fun i => boolValue (F i))

/-- The degree of the profile interpolant. -/
noncomputable def degree {n : ℕ} (F : Profile n) : ℕ := (interpolant F).natDegree

/-- Degree deficit; only nonconstant profiles enter the maximum. -/
noncomputable def deficit {n : ℕ} (F : Profile n) : ℕ := n - degree F

/-- Maximum deficit, with value zero if there are no nonconstant profiles. -/
noncomputable def maxDeficit (n : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun F : Profile n => Nonconstant F)).sup deficit

@[simp] theorem eval_interpolant {n : ℕ} (F : Profile n) (i : Fin (n + 1)) :
    (interpolant F).eval (i.val : ℚ) = boolValue (F i) := eval_gridInterpolant _ i

end SymBoolFunc


