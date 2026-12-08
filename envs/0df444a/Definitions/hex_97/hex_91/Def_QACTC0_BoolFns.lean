-- Prove2me | Definitions.hex_97.hex_91.Def_QACTC0_BoolFns
-- name    : QACTC0_BoolFns
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:15:22.8702+00:00
-- url     : https://prove2.me/theorems/97913cf3-dc99-5b3c-968d-5ebeec3d3b14
-- title:
--   Symmetric functions, $\mathrm{EX}_k$, $\mathrm{Th}_{\ge k}$, $\mathrm{MOD}_m$, the lift $f^{\uparrow m}$, truncated parity and $\mathrm{Ind}$
-- statement:
--   Boolean functions used throughout the paper (§2, p. 8; Eq. (5), p. 17; Appendix B, p. 23; Appendix C, pp. 25–26). For $x\in\{0,1\}^n$ let $|x|$ be its Hamming weight.
--
--   1. $f:\{0,1\}^n\to\{0,1\}$ is **symmetric** if $f(x)$ depends only on $|x|$.
--   2. $\mathrm{EX}_k(x)=1_{|x|=k}$ and $\mathrm{Th}_{\ge k}(x)=1_{|x|\ge k}$ for $k\ge0$.
--   3. $\mathrm{MOD}_m(x)=1_{|x|\equiv 1\ (\mathrm{mod}\ m)}$ (residue $1$, as printed; used for $m\ge2$); $\mathrm{Parity}=\mathrm{MOD}_2$ is the published `GeoQAC.parityFn`.
--   4. The lift $f^{\uparrow m}:(\{0,1\}^n)^m\to\{0,1\}$ of Eq. (5): $f^{\uparrow m}(x^{(1)},\dots,x^{(m)})=f(x^{(1)})$ if $x^{(1)}=\dots=x^{(m)}$, and $0$ otherwise; $\mathrm{Parity}^{\uparrow m}$ is the lift of parity (p. 26).
--   5. The truncated parity $f_t:\{0,1\}^m\to\{0,1\}$, $f_t(z)=\mathrm{Parity}(z)$ if $|z|\le t$ and $0$ otherwise (p. 25).
--   6. The indexing function $\mathrm{Ind}(x,i)=x_{i_1\cdots i_{\log n}}$ on $\{0,1\}^n\times\{0,1\}^{\log n}$ (p. 23), for $n=2^\ell$.
--
--   **Formalization Note** Bit strings are `Fin n → Bool`; the Hamming weight is the published `GeoQAC.Supplement.hammingWeight`. The lift is `1` iff all blocks agree and $f$ of some block is `1` (for $m\ge1$ this is Eq. (5); its printed left side $f^{\uparrow k}$ is a typo for $f^{\uparrow m}$; likewise "for all $y_1,\dots,y_c\in(\{0,1\}^n)^m$" on p. 26 means $y_1,\dots,y_m\in\{0,1\}^n$). $\mathrm{Ind}$ takes one string of length $2^\ell+\ell$: the first $2^\ell$ bits are $x$ (positions $0,\dots,2^\ell-1$ for the paper's $1,\dots,n$), the last $\ell$ bits the address in binary with $i_1$ most significant.
-- source:
--   Grier, Morris, Wu, QAC⁰ Contains TC⁰ (with Many Copies of the Input), arXiv:2601.03243v1, §2, p. 8; Eq. (5), p. 17; Appendix B, p. 23; Appendix C.1, p. 25; Appendix C.2, p. 26

import Mathlib
import Definitions.hex_4b.hex_e3.Def_GeoQAC_Supplement_hammingWeight
import Definitions.hex_7f.hex_46.Def_GeoQAC_parityFn

/-!
# Symmetric Boolean functions, `EX_k`, `Th_{≥k}`, `MOD_m`, the lift `f^{↑m}` and indexing

Grier, Morris, Wu, *QAC⁰ Contains TC⁰ (with Many Copies of the Input)*, arXiv:2601.03243v1,
§2, p. 8: "For a Boolean function `f : {0,1}^n → {0,1}`, we say `f` is symmetric if `f(x)` depends
only on `|x|`. For integer `k ≥ 0`, we use `EX_k` to denote the exact threshold function of Hamming
weight `k`, defined by `EX_k(x) = 1_{|x|=k}`; and use `Th_{≥k}` to denote the threshold function of
Hamming weight `k`, defined by `Th_{≥k}(x) = 1_{|x|≥k}`. For each integer `m ≥ 2`, we define
`MOD_m : {0,1}^n → {0,1}` by `MOD_m(x) = 1_{|x| ≡ 1 (mod m)}`. We also reserve `Parity = MOD_2`."
Eq. (5), p. 17: `f^{↑m}(x^{(1)}, …, x^{(m)}) = f(x^{(1)})` if `x^{(1)} = ⋯ = x^{(m)}`, and `0`
otherwise. Appendix B, p. 23: `Ind(x_1, …, x_n, i_1, …, i_{log n}) = x_{i_1 ⋯ i_{log n}}`.
Appendix C.1, p. 25 (display before (9)): `f(z) = Parity(z)` if `|z| ≤ t`, and `0` otherwise.

**Formalization Note.**
* Bit strings are `Fin n → Bool` (`true` is `1`); the Hamming weight is the published
  `GeoQAC.Supplement.hammingWeight`, and `Parity` is the published `GeoQAC.parityFn` (odd weight,
  which is `MOD_2` with residue `1`).
* `MOD_m` is stated with residue `1`, as printed; the theorems use it for `m ≥ 2` only.
* The lift takes `m` blocks `X : Fin m → (Fin n → Bool)`. Its value is `1` iff all blocks are equal
  and `f` of some (hence every, hence the first) block is `1`; for `m ≥ 1` this is Eq. (5), and the
  printed left side `f^{↑k}` of (5) is read as `f^{↑m}` (typo; the text below (5) says so).
* `Ind` is stated for `n = 2^ℓ` (so that `log n = ℓ` is an integer, as the domain
  `{0,1}^n × {0,1}^{log n}` presupposes); the input is one string of length `2^ℓ + ℓ`, its first
  `2^ℓ` bits are `x`, the last `ℓ` bits are the address `i_1 ⋯ i_ℓ`, read in binary with `i_1` the
  most significant bit (positions `0, …, 2^ℓ − 1` stand for the paper's `1, …, n`).
-/

namespace QACTC0

open GeoQAC.Supplement

/-- `f` is symmetric (p. 8): `f(x)` depends only on the Hamming weight `|x|`. -/
def IsSymmetric {n : ℕ} (f : (Fin n → Bool) → Bool) : Prop :=
  ∀ x y : Fin n → Bool, hammingWeight x = hammingWeight y → f x = f y

/-- The exact threshold function `EX_k(x) = 1_{|x| = k}` (p. 8). -/
def exFn (n k : ℕ) (x : Fin n → Bool) : Bool :=
  decide (hammingWeight x = k)

/-- The threshold function `Th_{≥k}(x) = 1_{|x| ≥ k}` (p. 8). -/
def thFn (n k : ℕ) (x : Fin n → Bool) : Bool :=
  decide (k ≤ hammingWeight x)

/-- `MOD_m(x) = 1_{|x| ≡ 1 (mod m)}` (p. 8; residue `1` as printed, used for `m ≥ 2`). -/
def modOneFn (m n : ℕ) (x : Fin n → Bool) : Bool :=
  decide (hammingWeight x % m = 1 % m)

/-- The lift `f^{↑m} : ({0,1}^n)^m → {0,1}` of Eq. (5), p. 17: `f(x^{(1)})` if all `m` blocks are
equal, `0` otherwise. -/
def lift {n m : ℕ} (f : (Fin n → Bool) → Bool) (X : Fin m → Fin n → Bool) : Bool :=
  decide ((∀ j j', X j = X j') ∧ ∃ j, f (X j) = true)

/-- `Parity^{↑m}(y_1, …, y_m) = Parity(y_1) · 1_{y_1 = ⋯ = y_m}` (Appendix C.2, p. 26; the printed
range "for all `y_1, …, y_c ∈ ({0,1}^n)^m`" is read as `y_1, …, y_m ∈ {0,1}^n`, a typo). -/
def parityLift (n m : ℕ) (Y : Fin m → Fin n → Bool) : Bool :=
  lift (GeoQAC.parityFn n) Y

/-- The truncated parity `f_t : {0,1}^m → {0,1}` of Appendix C.1 (p. 25):
`f_t(z) = Parity(z)` if `|z| ≤ t`, and `0` otherwise. -/
def truncParity (m t : ℕ) (z : Fin m → Bool) : Bool :=
  decide (hammingWeight z ≤ t) && GeoQAC.parityFn m z

/-- The binary value `i_1 ⋯ i_ℓ` of an address `i : Fin ℓ → Bool`, `i_1 = i 0` most significant,
as an index in `Fin (2^ℓ)` (the sum is below `2^ℓ`, so the reduction modulo `2^ℓ` changes
nothing). -/
def binVal (ℓ : ℕ) (i : Fin ℓ → Bool) : Fin (2 ^ ℓ) :=
  ⟨(∑ j : Fin ℓ, if i j then 2 ^ (ℓ - 1 - (j : ℕ)) else 0) % 2 ^ ℓ,
    Nat.mod_lt _ (Nat.two_pow_pos ℓ)⟩

/-- The indexing function `Ind : {0,1}^n × {0,1}^{log n} → {0,1}` (Appendix B, p. 23) for
`n = 2^ℓ`: `Ind(x, i) = x_{i_1 ⋯ i_ℓ}`, on the string `z = x ∘ i` of length `2^ℓ + ℓ`. -/
def indFn (ℓ : ℕ) (z : Fin (2 ^ ℓ + ℓ) → Bool) : Bool :=
  z (Fin.castAdd ℓ (binVal ℓ (fun j => z (Fin.natAdd (2 ^ ℓ) j))))

end QACTC0


