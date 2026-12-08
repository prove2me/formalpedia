-- Prove2me | Definitions.hex_48.hex_8a.Def_AHU_FFT_Algorithm71
-- name    : AHU_FFT_Algorithm71
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T12:53:37.75867+00:00
-- url     : https://prove2.me/theorems/488a718d-b127-510f-9cea-78c18e899c9a
-- title:
--   Algorithm 7.1, the fast Fourier transform of Fig. 7.3 (p. 261)
-- statement:
--   Algorithm 7.1 on input $a=[a_0,\dots,a_{n-1}]^T$, $n=2^k$, as printed in Fig. 7.3: (1) $r_{0k}=\sum_{j=0}^{n-1}a_jx^j$; (2) for $m=k-1$ down to $0$, (3) for $l=0$ step $2^{m+1}$ until $n-1$: (4) let $r_{l,m+1}=\sum_{j=0}^{2^{m+1}-1}a_jx^j$, (5) $s\leftarrow\mathrm{rev}(l/2^m)$, (6) $r_{lm}\leftarrow\sum_{j=0}^{2^m-1}(a_j+\omega^sa_{j+2^m})x^j$, (7) $r_{l+2^m,m}\leftarrow\sum_{j=0}^{2^m-1}(a_j+\omega^{s+n/2}a_{j+2^m})x^j$; (8) for $l=0$ until $n-1$, $b_{\mathrm{rev}(l)}\leftarrow r_{l0}$. The output is $[b_0,\dots,b_{n-1}]^T$.
--
--   **Formalization Note** The polynomials $r_{lm}$ live in $R[x]$; the array with second subscript $m$ is a function of $l$, and entries the loop does not assign keep their previous value (they are never read). `fftTable k ω a d` is the array $r_{\cdot,k-d}$ after $d$ passes of line 2. Line 8 is written $b_i=r_{\mathrm{rev}(i),0}$ (rev is an involution of $\{0,\dots,2^k-1\}$), the constant $r_{l0}$ being read as its coefficient of $x^0$.
-- source:
--   Aho, Hopcroft & Ullman, The Design and Analysis of Computer Algorithms (1974), Algorithm 7.1, p. 261

import Mathlib
import Definitions.hex_05.hex_34.Def_AHU_FFT_BitReverse

/-!
Algorithm 7.1 (the fast Fourier transform, Fig. 7.3) — Aho, Hopcroft & Ullman, *The Design and
Analysis of Computer Algorithms* (1974), §7.2, p. 261.

Input: `a = [a₀, …, a_{n-1}]ᵀ` with `n = 2^k`.  Output: `F(a) = [b₀, …, b_{n-1}]ᵀ`.
The program of Fig. 7.3:
```
1. let r_{0k} be ∑_{j=0}^{n-1} a_j x^j;
2. for m ← k − 1 step −1 until 0 do
3.   for l ← 0 step 2^{m+1} until n − 1 do
       begin
4.       let r_{l,m+1} be ∑_{j=0}^{2^{m+1}-1} a_j x^j;   (the a_j are now its coefficients)
5.       s ← rev(l/2^m);
6.       r_{lm}(x) ← ∑_{j=0}^{2^m-1} (a_j + ω^s a_{j+2^m}) x^j;
7.       r_{l+2^m,m}(x) ← ∑_{j=0}^{2^m-1} (a_j + ω^{s+n/2} a_{j+2^m}) x^j
       end;
8. for l ← 0 until n − 1 do b_{rev(l)} ← r_{l0}
```
Encodings.  The polynomials `r_{lm}` are elements of `R[X]`; the array of polynomials with second
subscript `m` is a function `ℕ → R[X]` of the first subscript `l` (entries that the loop of
line 3 does not assign keep their previous value; the algorithm never reads them).
`fftTable k ω a d` is the array after `d` executions of the body of line 2, i.e. the array
`r_{·, k-d}`; `fftTable k ω a k` is `r_{·, 0}`.  Line 8 assigns the constant polynomial `r_{l0}`
to `b_{rev(l)}`; since `rev` is a bijection of `{0, …, 2^k − 1}` onto itself and an involution,
this is `b_i = r_{rev(i), 0}`, and the constant is read as the coefficient of `x⁰`.
-/

namespace AHU.FFT

open Polynomial

variable {R : Type*} [CommRing R]

/-- One execution of the body of line 2 for a given `m` (lines 3–7): from the array
`r = r_{·, m+1}` compute the array `r_{·, m}`.  For `l < 2^k` a multiple of `2^{m+1}` and
`s = rev(l/2^m)`, entry `l` is set by line 6 and entry `l + 2^m` by line 7; every other entry is
left unchanged. -/
noncomputable def fftPass (k : ℕ) (ω : R) (m : ℕ) (r : ℕ → R[X]) : ℕ → R[X] :=
  fun l' =>
    if l' < 2 ^ k ∧ 2 ^ (m + 1) ∣ l' then
      -- line 6, with `l = l'` and `s = rev(l/2^m)`
      ∑ j ∈ Finset.range (2 ^ m),
        C ((r l').coeff j + ω ^ (bitRev k (l' / 2 ^ m)) * (r l').coeff (j + 2 ^ m)) * X ^ j
    else if 2 ^ m ≤ l' ∧ l' - 2 ^ m < 2 ^ k ∧ 2 ^ (m + 1) ∣ l' - 2 ^ m then
      -- line 7, with `l = l' − 2^m` and `s = rev(l/2^m)`
      ∑ j ∈ Finset.range (2 ^ m),
        C ((r (l' - 2 ^ m)).coeff j +
            ω ^ (bitRev k ((l' - 2 ^ m) / 2 ^ m) + 2 ^ k / 2) * (r (l' - 2 ^ m)).coeff (j + 2 ^ m)) *
          X ^ j
    else r l'

/-- The array `r_{·, k-d}` after `d` executions of the loop of line 2 (`m = k−1, …, k−d`).
`d = 0` is line 1: `r_{0k} = ∑_{j=0}^{n-1} a_j x^j` (other entries `0`, never read). -/
noncomputable def fftTable (k : ℕ) (ω : R) (a : Fin (2 ^ k) → R) : ℕ → ℕ → R[X]
  | 0 => fun l => if l = 0 then ∑ j : Fin (2 ^ k), C (a j) * X ^ (j : ℕ) else 0
  | d + 1 => fftPass k ω (k - 1 - d) (fftTable k ω a d)

/-- The output of Algorithm 7.1 (line 8): `b_{rev(l)} ← r_{l0}`, i.e. `b_i` is the constant
`r_{rev(i), 0}`. -/
noncomputable def fft (k : ℕ) (ω : R) (a : Fin (2 ^ k) → R) : Fin (2 ^ k) → R :=
  fun i => (fftTable k ω a k (bitRev k i)).coeff 0

end AHU.FFT


