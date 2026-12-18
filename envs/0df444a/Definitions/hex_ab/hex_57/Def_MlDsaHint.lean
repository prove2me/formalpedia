-- Prove2me | Definitions.hex_ab.hex_57.Def_MlDsaHint
-- name    : MlDsaHint
-- status  : Definition
-- author  : @Brian Carpenter
-- created : 2026-12-18T03:02:37.66317+00:00
-- url     : https://prove2.me/theorems/ab57d1ea-c243-531d-bac0-c5ffa2aa5df4
-- title:
--   ML-DSA hint encoding HintBitPack and HintBitUnpack (FIPS 204 Algorithms 20 and 21)
-- statement:
--   **Hint encoding of ML-DSA.** In FIPS 204 a hint is a vector $\mathbf h\in R_2^k$ of $k$ polynomials of degree below $256$ whose coefficients are $0$ or $1$, with at most $\omega$ ones in total. Here a polynomial with binary coefficients is given by the finite set of its positions $j\in\{0,\dots,255\}$ with coefficient $1$, and a hint is the list of these $k$ sets. A byte string is a list of numbers in $\{0,\dots,255\}$.
--
--   *`hintBitPack ω h`* (Algorithm 20) is the byte string of length $\omega+k$ whose first $\omega$ bytes are the positions of the ones of $\mathbf h[0]$ in increasing order, then those of $\mathbf h[1]$, and so on, followed by zeros, and whose last $k$ bytes are, for $i=0,\dots,k-1$, the number of positions written after processing $\mathbf h[i]$ (the running value of Index, reduced to a byte).
--
--   *`hintBitUnpack ω k y`* (Algorithm 21) for $y$ of length $\omega+k$ reads $y$ as follows, with Index starting at $0$. For $i=0,\dots,k-1$ in turn: if $y[\omega+i]<\mathrm{Index}$ or $y[\omega+i]>\omega$ the result is $\bot$ (here `none`); otherwise, with First the current Index, while Index $<y[\omega+i]$: if Index $>$ First and $y[\mathrm{Index}-1]\ge y[\mathrm{Index}]$ the result is $\bot$; otherwise the coefficient $y[\mathrm{Index}]$ of $\mathbf h[i]$ is set to $1$ and Index increases by $1$. After all $k$ polynomials, if some $y[n]\neq0$ with $\mathrm{Index}\le n\le\omega-1$ the result is $\bot$; otherwise the result is $\mathbf h$ (a list of $k$ sets).
--
--   Not modeled: the surrounding signature encoding (`sigEncode`, `sigDecode`, Algorithms 26 and 27), the other conversions of Section 7.1 and the choice of $\omega$ (80, 55, 75 in the standard; the statements assume only $\omega<256$, so that a count fits in one byte).
-- source:
--   NIST FIPS 204 (Aug 13 2024), https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.204.pdf, Section 7.1, Algorithms 20 and 21; Section 7.2 (sigEncode, Algorithms 26 and 27)

import Mathlib

/-!
# ML-DSA hint encoding (NIST FIPS 204 Algorithms 20 and 21)

A hint `h ∈ R_2^k` is a vector of `k` polynomials with binary coefficients, each given by the set of
positions `j ∈ {0, …, 255}` of its coefficients equal to `1`; it is a list of `k` finite sets of `Fin 256`.
`hintBitPack ω h` is `HintBitPack(h)` (Algorithm 20) for a hint with at most `ω` ones: the first `ω` bytes
list the positions of the ones of `h[0], h[1], …` in increasing order within each polynomial, followed by
zeros; byte `ω + i` is the running count of positions written after processing `h[i]`.
`hintBitUnpack ω k y` is `HintBitUnpack(y)` (Algorithm 21) for a byte string `y` of length `ω + k`:
the list `h` of `k` position sets, or `none` (the algorithm's `⊥`) for a malformed `y`.

Not modeled: the surrounding signature encoding `sigEncode`, `sigDecode` (Algorithms 26 and 27), the
rest of the standard's data conversions, and the constraint `ω + k ≤ 255`-style limits beyond `ω < 256`
needed for a count to fit in one byte.
-/

namespace MlDsaHint

/-- The writing loops of Algorithm 20. `packRows h n` processes the polynomials of `h` in order, with
`n` the current value of `Index`; it returns the positions written (in increasing order within each
polynomial) and the bytes `Index` stored after each polynomial. -/
def packRows : List (Finset (Fin 256)) → ℕ → List (Fin 256) × List (Fin 256)
  | [], _ => ([], [])
  | s :: t, n =>
      let l := s.sort (· ≤ ·)
      let r := packRows t (n + l.length)
      (l ++ r.1, Fin.ofNat 256 (n + l.length) :: r.2)

/-- `HintBitPack(h)` (Algorithm 20): the `ω` position bytes, zero padded, then the `k` counts. -/
def hintBitPack (ω : ℕ) (h : List (Finset (Fin 256))) : List (Fin 256) :=
  let r := packRows h 0
  r.1 ++ List.replicate (ω - r.1.length) 0 ++ r.2

/-- The `while` loop of Algorithm 21 (lines 7 to 14): reads `y[idx], …, y[stop - 1]`, where `first` is the
value of `Index` at the start of the polynomial; returns `none` if two consecutive positions inside the
polynomial are not strictly increasing (line 9). -/
def readRow (y : List (Fin 256)) (first : ℕ) (idx stop : ℕ) : Option (List (Fin 256)) :=
  if idx < stop then
    if first < idx ∧ y.getD (idx - 1) 0 ≥ y.getD idx 0 then none
    else (readRow y first (idx + 1) stop).map (y.getD idx 0 :: ·)
  else some []
termination_by stop - idx

/-- The `for` loop of Algorithm 21 (lines 3 to 15) over `k` further polynomials, starting at polynomial
number `i` with `Index = idx`; returns the polynomials read and the final `Index`. -/
def unpackRows (y : List (Fin 256)) (ω : ℕ) : ℕ → ℕ → ℕ →
    Option (List (Finset (Fin 256)) × ℕ)
  | 0, _, idx => some ([], idx)
  | k + 1, i, idx =>
      let c := (y.getD (ω + i) 0).val
      if c < idx ∨ ω < c then none
      else
        match readRow y idx idx c with
        | none => none
        | some l => (unpackRows y ω k (i + 1) c).map fun p => (l.toFinset :: p.1, p.2)

/-- `HintBitUnpack(y)` (Algorithm 21): `none` is `⊥`. Lines 16 to 19 check that the unused position
bytes `y[Index], …, y[ω - 1]` are zero. -/
def hintBitUnpack (ω k : ℕ) (y : List (Fin 256)) : Option (List (Finset (Fin 256))) :=
  match unpackRows y ω k 0 0 with
  | none => none
  | some (rows, idx) =>
      if (List.range' idx (ω - idx)).all (fun n => y.getD n 0 = 0) then some rows else none

end MlDsaHint


