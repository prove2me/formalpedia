-- Prove2me | Definitions.hex_b6.hex_4d.Def_AHU_FFT_DFT
-- name    : AHU_FFT_DFT
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T12:51:41.779911+00:00
-- url     : https://prove2.me/theorems/b64db268-b5d4-58d8-ac3d-80d5dda76f9e
-- title:
--   The DFT matrix A = (ω^{ij}), the discrete Fourier transform F and its inverse F^{-1} (§7.1, pp. 253–254)
-- statement:
--   For a length-$n$ vector $a=[a_0,\dots,a_{n-1}]^T$ over a commutative ring $R$ and $\omega\in R$: $A$ is the $n\times n$ matrix with $A[i,j]=\omega^{ij}$ ($0\le i,j<n$); the **discrete Fourier transform** is $F(a)=Aa$, with $i$th component $\sum_{k=0}^{n-1}a_k\omega^{ik}$; the **inverse transform** is $F^{-1}(a)=A^{-1}a$, with $i$th component $\frac1n\sum_{k=0}^{n-1}a_k\omega^{-ik}$; the matrix with entries $\frac1n\omega^{-ij}$ is also defined (Lemma 7.1).
--
--   **Formalization Note** The book defines these under the standing assumptions that $\omega$ is a principal $n$th root of unity and $n$ is invertible in $R$ (p. 253); the definitions take any $\omega$ and every theorem binds those assumptions. Vectors are functions `Fin n → R`; $1/n$ is `Ring.inverse (n : R)` and $\omega^{-ik}$ is `(Ring.inverse ω)^(i*k)`, the genuine inverses under the standing assumptions.
-- source:
--   Aho, Hopcroft & Ullman, The Design and Analysis of Computer Algorithms (1974), §7.1, pp. 253–254

import Mathlib

/-!
The discrete Fourier transform and its inverse over a commutative ring — Aho, Hopcroft &
Ullman, *The Design and Analysis of Computer Algorithms* (1974), §7.1, pp. 253–254.

For a length-`n` vector `a = [a₀, …, a_{n-1}]ᵀ` over a commutative ring `R`, with `ω` a
principal `n`th root of unity and `n` invertible in `R` (the standing assumptions of p. 253,
bound as hypotheses in every theorem that uses these definitions):
* `A` is the `n × n` matrix with `A[i, j] = ω^{ij}`, `0 ≤ i, j < n`;
* `F(a) = Aa`, whose `i`th component is `∑_{k=0}^{n-1} a_k ω^{ik}` (p. 253);
* `F⁻¹(a) = A⁻¹a`, whose `i`th component is `(1/n) ∑_{k=0}^{n-1} a_k ω^{-ik}` (pp. 253–254).

Encodings: vectors of length `n` are functions `Fin n → R` (indices `0, …, n-1` as in the
book); `1/n` is `Ring.inverse (n : R)` and `ω^{-ik}` is `(Ring.inverse ω)^{ik}`.  Under the
standing assumptions `n` is a unit and so is `ω` (`ω · ω^{n-1} = 1`, footnote p. 253), so these
are the genuine inverses.
-/

namespace AHU.FFT

variable {R : Type*} [CommRing R]

/-- The `n × n` matrix `A` with `A[i, j] = ω^{ij}` for `0 ≤ i, j < n` (p. 253). -/
def dftMatrix (ω : R) (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => ω ^ ((i : ℕ) * (j : ℕ))

/-- The `n × n` matrix whose `ij`th element is `(1/n) ω^{-ij}` (Lemma 7.1, p. 253). -/
noncomputable def invDftMatrix (ω : R) (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => Ring.inverse (n : R) * Ring.inverse ω ^ ((i : ℕ) * (j : ℕ))

/-- The discrete Fourier transform `F(a) = Aa`: its `i`th component is
`∑_{k=0}^{n-1} a_k ω^{ik}` (p. 253). -/
def dft (ω : R) {n : ℕ} (a : Fin n → R) : Fin n → R :=
  fun i => ∑ k : Fin n, a k * ω ^ ((i : ℕ) * (k : ℕ))

/-- The inverse discrete Fourier transform `F⁻¹(a) = A⁻¹a`: its `i`th component is
`(1/n) ∑_{k=0}^{n-1} a_k ω^{-ik}` (pp. 253–254). -/
noncomputable def idft (ω : R) {n : ℕ} (a : Fin n → R) : Fin n → R :=
  fun i => Ring.inverse (n : R) * ∑ k : Fin n, a k * Ring.inverse ω ^ ((i : ℕ) * (k : ℕ))

end AHU.FFT


