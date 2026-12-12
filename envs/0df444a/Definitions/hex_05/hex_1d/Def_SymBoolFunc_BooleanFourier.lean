-- Prove2me | Definitions.hex_05.hex_1d.Def_SymBoolFunc_BooleanFourier
-- name    : SymBoolFunc_BooleanFourier
-- status  : Definition
-- author  : @Chengu Wang
-- created : 2026-12-12T20:44:24.434515+00:00
-- url     : https://prove2.me/theorems/051d10da-46d7-5c36-bcf5-57b3564b9c1d
-- title:
--   Characters $\chi_S(x)=(-1)^{\sum_{i\in S}x_i}$ and Fourier coefficients $\widehat u(S)$ on $\{0,1\}^n$
-- statement:
--   Vertices $x\in\{0,1\}^n$ are encoded as subsets $X=\{i:x_i=1\}$.
--
--   - **`signedCoordinate X i`** $=(-1)^{x_i}$, i.e. $-1$ if $i\in X$ and $1$ otherwise.
--   - **`cubeCharacter S X`** $=\chi_S(x)=\prod_{i\in S}(-1)^{x_i}=(-1)^{|S\cap X|}$.
--   - **`cubeFourierCoeff f S`**: the Fourier coefficient
--   $$\widehat u(S)=2^{-n}\sum_{x\in\{0,1\}^n}u(x)\chi_S(x).$$
--
--   The lemmas record $\bigl((-1)^{x_i}\bigr)^2=1$, $\chi_\varnothing=1$, $\chi_S(x)=(-1)^{|S\cap X|}$, $\chi_S^2=1$ and $\chi_{[n]}(x)=(-1)^{|x|}$ (the parity function).
--
--   These are the notions of Section 1.2 (*Corollaries*). Corollary 1.3 bounds the minimum Fourier degree of balanced symmetric sign functions other than $\pm\chi_{[n]}$. Corollary 1.4 is stated via $\widehat u(S)=0$ for $|S|\le t$.
-- source:
--   X. Sun, C. Wang, Degree Lower Bounds for Symmetric Boolean Functions, arXiv:2611.26446v1, https://arxiv.org/abs/2611.26446, Section 1.2 (Corollaries 1.3 and 1.4: Fourier coefficients and characters). Lean source: https://github.com/wcgbg/sym-bool-func-deg/blob/4d9a59ca028f5098e3cd303ebea71ac7882a842c/lean/SymBoolFunc/BooleanFourier.lean

import Mathlib
import Definitions.hex_47.hex_94.Def_SymBoolFunc_Basic
import Definitions.hex_38.hex_e7.Def_SymBoolFunc_Moments
import Definitions.hex_42.hex_d2.Def_SymBoolFunc_Cube
import Definitions.hex_87.hex_21.Def_SymBoolFunc_Multilinear
import Definitions.hex_38.hex_90.Def_SymBoolFunc_Degree

namespace SymBoolFunc

open Finset

variable {n : ℕ}

def signedCoordinate (X : Cube n) (i : Fin n) : ℝ := if i ∈ X then -1 else 1

def cubeCharacter (S X : Cube n) : ℝ := ∏ i ∈ S, signedCoordinate X i

@[simp] theorem signedCoordinate_sq (X : Cube n) (i : Fin n) : signedCoordinate X i ^ 2 = 1 := by
  unfold signedCoordinate
  split_ifs <;> norm_num

@[simp] theorem cubeCharacter_empty (X : Cube n) : cubeCharacter ∅ X = 1 := by
  simp [cubeCharacter]

theorem cubeCharacter_eq_neg_one_pow (S X : Cube n) :
    cubeCharacter S X = (-1 : ℝ) ^ (S ∩ X).card := by
  unfold cubeCharacter signedCoordinate
  rw [Finset.prod_ite]
  have he : S.filter (fun i ↦ i ∈ X) = S ∩ X := by ext i; simp
  simp only [prod_const, one_pow, mul_one, he]

@[simp] theorem cubeCharacter_sq (S X : Cube n) : cubeCharacter S X ^ 2 = 1 := by
  simp only [cubeCharacter, ← prod_pow, signedCoordinate_sq, prod_const_one]

@[simp] theorem cubeCharacter_univ (X : Cube n) : cubeCharacter univ X = (-1 : ℝ) ^ X.card := by
  simp [cubeCharacter_eq_neg_one_pow]

noncomputable def cubeFourierCoeff (f : Cube n → ℝ) (S : Cube n) : ℝ :=
  ((2 : ℝ) ^ n)⁻¹ * ∑ X : Cube n, f X * cubeCharacter S X

end SymBoolFunc


