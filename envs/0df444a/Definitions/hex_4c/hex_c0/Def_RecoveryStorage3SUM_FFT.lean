-- Prove2me | Definitions.hex_4c.hex_c0.Def_RecoveryStorage3SUM_FFT
-- name    : RecoveryStorage3SUM_FFT
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T04:24:48.698229+00:00
-- url     : https://prove2.me/theorems/4cc0fe3f-d098-43fd-9fea-310e3eb8ea33
-- title:
--   Fixed-point FFT pipeline for residue-class counts of $A+B \bmod p$
-- statement:
--   A fixed-point complex FFT pipeline that computes the residue-class counts of $A+B \bmod p$ using integer arithmetic only. This is the algorithm behind Lemma 2.1.
--
--   **Fixed-point numbers.** A pair $(x,y)\in\mathbb Z^2$ stands for $(x+iy)/S$, where $S$ is a positive integer scale. The product $\mathrm{fmul}_S$ multiplies two such pairs as complex numbers and divides each coordinate by $S$, rounding down.
--
--   **Roots of unity.** The half-angle iteration starts from $(-S,0)$, which stands for $e^{i\pi}$. It applies
--
--   $$c_{s+1}=\Bigl\lfloor\sqrt{S(S+c_s)/2}\Bigr\rfloor,\qquad d_{s+1}=\Bigl\lfloor\sqrt{S(S-c_s)/2}\Bigr\rfloor,$$
--
--   so that $(c_s,d_s)\approx S\,(\cos(\pi/2^s),\sin(\pi/2^s))$. The twiddle table $W_m$ approximates $S\omega^m$ by repeated fixed-point multiplication with $\omega\approx S e^{2\pi i/L}$.
--
--   **Transform.** The FFT of length $L=2^k$ is the Stockham radix-2 scheme in $k$ stages. With $m=2^s$ and $h=2^{k-s-1}$, stage $s$ maps $X$ to $Y$ by
--
--   $$Y_{2rm+j}=X_{rm+j}+W_{jh}\,X_{(r+h)m+j},\qquad Y_{2rm+j+m}=X_{rm+j}-W_{jh}\,X_{(r+h)m+j},$$
--
--   for $r<h$ and $j<m$.
--
--   **Pipeline.** Set $k=\lceil\log_2(2p)\rceil$, $L=2^k$, and $S=2^{20}L^8(n+2)^8$, where $n$ bounds $|A|$ and $|B|$.
--
--   1. Form the residue histograms of $A$ and $B$, scaled by $S$.
--   2. Transform both histograms.
--   3. Multiply the transforms pointwise.
--   4. Conjugate the product and transform it again; this is the inverse transform up to the factor $L$.
--   5. Divide the real parts by $LS$, rounding to the nearest integer.
--   6. Fold modulo $p$: the value at $r<p$ is $\tilde c_r+\tilde c_{r+p}$.
--
--   The pipeline is designed so that, with the scale $S$ above, it returns exactly $\mathrm{cong}(r)=|\{(a,b)\in A\times B: a+b\equiv r \pmod p\}|$.
-- source:
--   Carmel, Kosoburd, Krauthgamer, STOC 2027 submission #561, Lemma 2.1, p.6, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/561.pdf ; fixed-point FFT as in Schönhage–Strassen (1971) / Knuth TAOCP Vol. 2, §4.3.3.C

import Mathlib
import Definitions.hex_59.hex_01.Def_RecoveryStorage3SUM_Adaptive_Construction

set_option autoImplicit false

namespace RecoveryStorage3SUM.FFT

/-- A fixed-point complex number `(x, y)`, standing for `(x + i y) / S`. -/
abbrev Fx := ℤ × ℤ

/-- Fixed-point complex product, each coordinate rounded down: `((x₁y₁ - x₂y₂)/S, (x₁y₂ + x₂y₁)/S)`. -/
def fmul (S : ℤ) (x y : Fx) : Fx :=
  ((x.1 * y.1 - x.2 * y.2) / S, (x.1 * y.2 + x.2 * y.1) / S)

/-- Half-angle iteration: level `s` approximates `S · (cos (π / 2^s), sin (π / 2^s))`, via
`cos(θ/2) = √((1 + cos θ)/2)` and `sin(θ/2) = √((1 - cos θ)/2)` with floor square roots. -/
def halfAngle (S : ℕ) : ℕ → Fx
  | 0 => (-(S : ℤ), 0)
  | s + 1 =>
    let c := (halfAngle S s).1
    ((Nat.sqrt (S * ((S : ℤ) + c).toNat / 2) : ℤ), (Nat.sqrt (S * ((S : ℤ) - c).toNat / 2) : ℤ))

/-- The twiddle table: `tw S ω m` approximates `S ω^m` by repeated fixed-point multiplication. -/
def tw (S : ℕ) (ω : Fx) : ℕ → Fx
  | 0 => ((S : ℤ), 0)
  | m + 1 => fmul S (tw S ω m) ω

/-- Stage `s` of the Stockham radix-2 FFT of length `2^k` with twiddles `W`. With `m = 2^s` and
`h = 2^(k-s-1)`, the input holds `2h` transforms of length `m` (row `r` at positions `r m + j`), the
output holds `h` transforms of length `2m`:
`Y[2rm + j] = X[rm + j] + W[jh] X[(r+h)m + j]` and `Y[2rm + j + m] = X[rm + j] - W[jh] X[(r+h)m + j]`. -/
def stage (S k : ℕ) (W : ℕ → Fx) (s : ℕ) (X : ℕ → Fx) (idx : ℕ) : Fx :=
  let m := 2 ^ s
  let h := 2 ^ (k - s - 1)
  let r := idx / (2 * m)
  let j' := idx % (2 * m)
  let j := j' % m
  let t := fmul S (W (j * h)) (X ((r + h) * m + j))
  if j' < m then X (r * m + j) + t else X (r * m + j) - t

/-- The first `s` stages applied to `X`. -/
def fftAux (S k : ℕ) (W : ℕ → Fx) (X : ℕ → Fx) : ℕ → ℕ → Fx
  | 0 => X
  | s + 1 => stage S k W s (fftAux S k W X s)

/-- The fixed-point FFT of length `2^k`. -/
def fft (S k : ℕ) (W : ℕ → Fx) (X : ℕ → Fx) : ℕ → Fx := fftAux S k W X k

/-- The histogram of residues mod `p` of a list. -/
def hist (p : ℕ) (xs : List ℤ) (i : ℕ) : ℤ :=
  ((xs.filter fun a => RecoveryStorage3SUM.Adaptive.residue p a = i).length : ℤ)

/-- The transform order `k = ⌈log₂ (2p)⌉`, so that `2^k ≥ 2p`. -/
def order (p : ℕ) : ℕ := Nat.clog 2 (2 * p)

/-- The fixed-point scale `S = 2^20 L^8 (n + 2)^8` for `L = 2^k`. -/
def scale (L n : ℕ) : ℕ := 2 ^ 20 * L ^ 8 * (n + 2) ^ 8

/-- The fixed-point pipeline for the residue-class counts of `A + B mod p`: histograms, two forward
transforms, a pointwise product, a conjugated forward transform (the inverse up to the factor `L`),
rounding, and folding modulo `p`. `n` bounds the list lengths. -/
def congPipeline (n p : ℕ) (as bs : List ℤ) (r : ℕ) : ℤ :=
  let k := order p
  let L := 2 ^ k
  let S := scale L n
  let W := tw S (halfAngle S (k - 1))
  let xa : ℕ → Fx := fun i => if i < p then (hist p as i * S, 0) else (0, 0)
  let xb : ℕ → Fx := fun i => if i < p then (hist p bs i * S, 0) else (0, 0)
  let fa := fft S k W xa
  let fb := fft S k W xb
  let fc : ℕ → Fx := fun i => let c := fmul S (fa i) (fb i); (c.1, -c.2)
  let D := fft S k W fc
  let cc : ℕ → ℤ := fun u => ((D u).1 + (L * S / 2 : ℕ)) / ((L * S : ℕ) : ℤ)
  cc r + cc (r + p)

end RecoveryStorage3SUM.FFT


