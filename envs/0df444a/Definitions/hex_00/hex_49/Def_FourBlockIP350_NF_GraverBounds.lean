-- Prove2me | Definitions.hex_00.hex_49.Def_FourBlockIP350_NF_GraverBounds
-- name    : FourBlockIP350_NF_GraverBounds
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T16:05:07.813986+00:00
-- url     : https://prove2.me/theorems/0049048b-a835-4fd0-bcf4-730b1caa6300
-- title:
--   Graver $\ell_1$ bounds for generalized hmBcfold matrices
-- statement:
--   Three explicit quantities used for the Graver elements of generalized $n$-fold matrices.
--
--   1. For an integer vector $g$ indexed by a finite set $V$, its $\ell_1$-norm is $\|g\|_1=\sum_{j\in V}|g_j|$.
--   2. For a $K\times K$ integer matrix with entries of absolute value at most $\Delta$, the $\ell_1$-norm of every Graver element is at most
--   $$g_1(K,\Delta)=K\,(2K\Delta+1)^K .$$
--   3. For a generalized $n$-fold matrix with $K\times K$ blocks and entries at most $\Delta$ in absolute value, the $\ell_1$-norm of every Graver element is at most
--   $$G(K,\Delta)=\bigl(2K\cdot K\Delta\,g_1(K,\Delta)+1\bigr)^K\, g_1(K,\Delta),$$
--   a bound independent of the number $n$ of bricks.
--
--   These are the constants of the Graver-best augmentation algorithm behind Theorem 2.8 (generalized $n$-fold optimization).
--
--   **Formalization Note** `l1`, `g1` and `graverBound` live in namespace `FourBlockIP350.NF`; `g1` and `graverBound` are natural numbers.
-- source:
--   Eisenbrand–Hunkenschröder–Klein, Faster algorithms for integer programs with block structure (ICALP 2018, arXiv:1802.06289), Lemma 2 and the n-fold Graver bound (Lemma 3); used in Theorem 2.8 of 'A Fixed-Parameter Algorithm for 4-Block Integer Programming' (STOC 2027 #350)

import Mathlib
import Definitions.hex_e7.hex_1c.Def_FourBlockIP350_Main_Decomposition
namespace FourBlockIP350.NF
open FourBlockIP350.Main
open scoped BigOperators
def l1 {V : Type} [Fintype V] (g : V → ℤ) : ℤ := ∑ j, |g j|
def g1 (K Δ : ℕ) : ℕ := K * (2 * K * Δ + 1) ^ K
def graverBound (K Δ : ℕ) : ℕ := (2 * K * (K * Δ * g1 K Δ) + 1) ^ K * g1 K Δ
end FourBlockIP350.NF


