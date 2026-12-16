-- Prove2me | Definitions.hex_54.hex_5f.Def_Nishibuchi2026_Defs
-- name    : Nishibuchi2026_Defs
-- status  : Definition
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T22:23:01.034382+00:00
-- url     : https://prove2.me/theorems/545fed96-75ad-592e-bfe0-bda637a058ce
-- title:
--   Wall-Sun-Sun primes, the functions E, O, F, the index set I_θ, the matrix K_n, the sets S_p, T_p and the functions f1, f2, g1, g2
-- statement:
--   fibIndex p = p - (p/5) with (p/5) = jacobiSym p 5. IsWSS p: p prime and p^2 divides Nat.fib (fibIndex p). E u k x = 1/(x+u)^k + (-1)^k/(x-u)^k and O u k x = 1/(x+u)^k - (-1)^k/(x-u)^k over any field. F u k x = sum over integers i with |i - x| < u and i ≡ u mod 2 of 1/|i - x|^k (rational x). Iθ θ m = {2v-1 : 1 <= v <= θ m} ∪ {2v : 1 <= v <= (1-θ) m} (m = N n). Kentry a b = (1/(b-a) - 1/(b+a)) (F a 1 (1/3) - F a 1 (1/5) - F b 1 (1/3) + F b 1 (1/5)) if a ≠ b, else F a 2 (1/3) - F a 2 (1/5); Kmat θ m is K_n on Iθ θ m. S p: even t with p/5 < t < p/3; T p: even t with p/3 < t < 3p/5. Mθ θ = max(5θ, 10(1-θ)); f1, f2 (Lemma 4) and g1, g2 (proof of the Theorem) as in the paper.
-- source:
--   Y. Nishibuchi, Infinitude of non-Wall-Sun-Sun primes, arXiv:2612.24870 (2026), Sections 1 to 3

import Mathlib

/-!
# Definitions for Nishibuchi (2026), "Infinitude of non-Wall-Sun-Sun primes"

arXiv:2612.24870. A prime `p` is a Wall-Sun-Sun prime when `p ^ 2` divides `F_{p - (p/5)}`,
where `F` is the Fibonacci sequence (`Nat.fib`) and `(p/5)` is the Legendre symbol, here the
Jacobi symbol `jacobiSym p 5` (equal to the Legendre symbol since `5` is prime).

The paper's objects used in its proof, with the paper's names:
* `E u k x`, `O u k x`: the even and odd functions `E_{u,k}`, `O_{u,k}` (Section 2).
* `F u k x`: the finite sum `F_{u,k}(x)` over integers `i ≡ u (mod 2)` with `|i - x| < u`.
* `Iθ θ m`: the index set `I_θ` with `m = N n`.
* `Kmat θ m`: the `Nn × Nn` matrix `K_n` with `α = 1/5`, `β = 1/3`.
* `S p`, `T p`: the even integers in `(p/5, p/3)` and in `(p/3, 3p/5)`.
* `f1`, `f2`, `g1`, `g2`, `Mθ`: the functions and the constant `M` of Lemma 4 and of the
  proof of the Theorem.
-/

open Finset

namespace Nishibuchi2026

/-- The index `p - (p/5)` of the Fibonacci number in the Wall-Sun-Sun condition. -/
def fibIndex (p : ℕ) : ℕ := ((p : ℤ) - jacobiSym (p : ℤ) 5).toNat

/-- `p` is a Wall-Sun-Sun prime: `p` is prime and `p ^ 2 ∣ F_{p - (p/5)}`. -/
def IsWSS (p : ℕ) : Prop := p.Prime ∧ p ^ 2 ∣ Nat.fib (fibIndex p)

/-- `E_{u,k}(x) = 1/(x+u)^k + (-1)^k/(x-u)^k`. -/
def E {K : Type*} [Field K] (u : K) (k : ℕ) (x : K) : K :=
  1 / (x + u) ^ k + (-1) ^ k / (x - u) ^ k

/-- `O_{u,k}(x) = 1/(x+u)^k - (-1)^k/(x-u)^k`. -/
def O {K : Type*} [Field K] (u : K) (k : ℕ) (x : K) : K :=
  1 / (x + u) ^ k - (-1) ^ k / (x - u) ^ k

/-- `F_{u,k}(x) = ∑_{i ∈ ℤ, |i - x| < u, i ≡ u (mod 2)} 1/|i - x|^k`. The range
`[⌈x⌉ - u, ⌊x⌋ + u]` contains every integer `i` with `|i - x| < u`. -/
noncomputable def F (u k : ℕ) (x : ℚ) : ℚ :=
  ∑ i ∈ (Icc (⌈x⌉ - (u : ℤ)) (⌊x⌋ + (u : ℤ))).filter
      (fun i : ℤ => |(i : ℚ) - x| < u ∧ i % 2 = (u : ℤ) % 2),
    1 / |(i : ℚ) - x| ^ k

/-- The index set `I_θ = {2v - 1 | 1 ≤ v ≤ θ m} ∪ {2v | 1 ≤ v ≤ (1 - θ) m}`, with `m = N n`. -/
def Iθ (θ : ℚ) (m : ℕ) : Finset ℕ :=
  ((Icc 1 m : Finset ℕ).filter (fun v : ℕ => (v : ℚ) ≤ θ * m)).image (fun v => 2 * v - 1) ∪
    ((Icc 1 m : Finset ℕ).filter (fun v : ℕ => (v : ℚ) ≤ (1 - θ) * m)).image (fun v => 2 * v)

/-- The `(a, b)` entry of `K_n`, with `α = 1/5` and `β = 1/3`. -/
noncomputable def Kentry (a b : ℕ) : ℚ :=
  if a ≠ b then
    (1 / ((b : ℚ) - a) - 1 / ((b : ℚ) + a)) *
      (F a 1 (1 / 3) - F a 1 (1 / 5) - F b 1 (1 / 3) + F b 1 (1 / 5))
  else F a 2 (1 / 3) - F a 2 (1 / 5)

/-- The matrix `K_n` with index set `I_θ` (here `m = N n`). -/
noncomputable def Kmat (θ : ℚ) (m : ℕ) : Matrix (Iθ θ m) (Iθ θ m) ℚ :=
  Matrix.of fun a b => Kentry a b

/-- `S_p = 2ℤ ∩ (αp, βp)` (its elements are positive, so they are listed as naturals). -/
def S (p : ℕ) : Finset ℕ := (range p).filter (fun t => Even t ∧ p < 5 * t ∧ 3 * t < p)

/-- `T_p = 2ℤ ∩ (βp, γp)`. -/
def T (p : ℕ) : Finset ℕ := (range p).filter (fun t => Even t ∧ p < 3 * t ∧ 5 * t < 3 * p)

/-- `M = max {5θ, 10(1 - θ)}`. -/
noncomputable def Mθ (θ : ℝ) : ℝ := max (5 * θ) (10 * (1 - θ))

/-- `f_1` of Lemma 4. -/
noncomputable def f1 (θ x : ℝ) : ℝ :=
  1 - 1 / 2 * max 0 (min (min (min (2 * θ) (2 / 3 * x)) (x - 2 * (1 - θ))) (2 * x - 2 * θ))
    - 1 / 2 * max 0 (min (min (2 * (1 - θ)) (1 / 5 * x)) (x - 2 * θ))

/-- `f_2` of Lemma 4. -/
noncomputable def f2 (θ x : ℝ) : ℝ :=
  1 - 1 / 2 * max 0 (min (min (min (2 * θ) (2 / 5 * x)) (x - 2 * (1 - θ))) (2 * x - 2 * θ))
    - 1 / 2 * max 0 (min (min (2 * (1 - θ)) (1 / 3 * x)) (x - 2 * θ))

/-- `g_1` of the proof of the Theorem. -/
noncomputable def g1 (θ x : ℝ) : ℝ :=
  max 0 (2 * min (1 / 3 * x) θ + 2 * min (1 / 10 * x) (1 - θ) - 1 / 15 * x - 1)

/-- `g_2` of the proof of the Theorem. -/
noncomputable def g2 (θ x : ℝ) : ℝ :=
  max 0 (2 * min (1 / 5 * x) θ + 2 * min (1 / 6 * x) (1 - θ) - 2 / 15 * x - 1)

end Nishibuchi2026


