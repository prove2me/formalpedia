-- Prove2me | Definitions.hex_13.hex_66.Def_CityPRG
-- name    : CityPRG
-- status  : Definition
-- author  : @axhoover
-- created : 2026-12-02T23:28:35.171536+00:00
-- url     : https://prove2.me/theorems/13664654-daf3-50af-b113-4b55f44046c7
-- title:
--   Pseudorandom generators: next-bit test, hybrids, stretch and Blum–Micali
-- statement:
--   Uniform probability on finite types; bit strings `Fin n → Bool`; distinguishers, next-bit predictors, multi-sample distinguishers and hardcore predictors with finite nonempty coins; PRG, next-bit, multi-sample and hardcore advantages; the iterated generator `iterG` and the Blum–Micali generator `bmGen`; and the fixed reductions `yaoPred`, `nbDist`, `hybRed`, `stretchRed`, `bmRed`.
-- source:
--   Blum, Micali, How to Generate Cryptographically Strong Sequences of Pseudo-Random Bits, SIAM J. Comput. 1984, https://doi.org/10.1137/0213053; Yao, Theory and Applications of Trapdoor Functions, FOCS 1982, https://doi.org/10.1109/SFCS.1982.45

import Mathlib

/-!
# Pseudorandom generators: next-bit test, hybrids, stretch, Blum–Micali

* Bit strings of length `n` are functions `Fin n → Bool`. A generator with seed type `S` and
  output length `n` is a function `S → (Fin n → Bool)`; the seed is uniform on `S`.
* Distinguishers, next-bit predictors and hardcore-bit predictors have finite nonempty coin
  sets and are otherwise computationally unbounded; all bounds are exact (concrete security).
* Fixed reductions, defined before any generator or adversary: Yao's predictor `yaoPred`,
  the converse distinguisher `nbDist`, the multi-sample hybrid reduction `hybRed`, the
  stretch-extension reduction `stretchRed` and the Blum–Micali reduction `bmRed`.

All randomness is uniform over finite types.
-/

namespace CityPRG

/-- Probability of an event under the uniform distribution on a finite type
(`0` if the type is empty). -/
noncomputable def prob {Ω : Type*} [Fintype Ω] (E : Ω → Prop) : ℝ := by
  classical
  exact ((Finset.univ.filter E).card : ℝ) / (Fintype.card Ω : ℝ)

/-! ## Distinguishers and the PRG game -/

/-- A distinguisher for strings of length `n`, with finite coins `Ω`. -/
structure Dist (n : ℕ) where
  Ω : Type
  [fintypeΩ : Fintype Ω]
  [nonemptyΩ : Nonempty Ω]
  run : Ω → (Fin n → Bool) → Bool

attribute [instance] Dist.fintypeΩ Dist.nonemptyΩ

/-- PRG advantage: `|Pr[D(G(x)) = 1] - Pr[D(y) = 1]|` for uniform seed `x` and uniform
string `y`. -/
noncomputable def advPRG {S : Type} [Fintype S] {n : ℕ} (G : S → Fin n → Bool) (D : Dist n) :
    ℝ :=
  |prob (fun p : D.Ω × S => D.run p.1 (G p.2) = true) -
    prob (fun p : D.Ω × (Fin n → Bool) => D.run p.1 p.2 = true)|

/-! ## Next-bit unpredictability -/

/-- The first `i` bits (prefix) of a string. -/
def pre {n : ℕ} (y : Fin n → Bool) (i : Fin n) : Fin i.val → Bool :=
  fun j => y ⟨j.val, lt_trans j.isLt i.isLt⟩

/-- A predictor that sees `k` bits and guesses the next one. -/
structure Pred (k : ℕ) where
  Ω : Type
  [fintypeΩ : Fintype Ω]
  [nonemptyΩ : Nonempty Ω]
  guess : Ω → (Fin k → Bool) → Bool

attribute [instance] Pred.fintypeΩ Pred.nonemptyΩ

/-- Next-bit advantage at position `i`: `|Pr[P(G(x)₍<i₎) = G(x)ᵢ] - 1/2|`. -/
noncomputable def advNB {S : Type} [Fintype S] {n : ℕ}
    (G : S → Fin n → Bool) (i : Fin n) (P : Pred i.val) : ℝ :=
  |prob (fun p : P.Ω × S => P.guess p.1 (pre (G p.2) i) = G p.2 i) - 1 / 2|

/-- **Yao's predictor** at position `i`. Coins: the distinguisher's coins and a uniform
string `r`. On a pre `u` of length `i` it runs `D` on `(u, rᵢ, rᵢ₊₁, …)` and outputs
`rᵢ` if `D` accepts and `¬rᵢ` otherwise. -/
def yaoPred {n : ℕ} (D : Dist n) (i : Fin n) : Pred i.val where
  Ω := D.Ω × (Fin n → Bool)
  guess p u :=
    if D.run p.1 (fun j => if h : j.val < i.val then u ⟨j.val, h⟩ else p.2 j)
    then p.2 i else !(p.2 i)

/-- The converse reduction: accept iff the predictor guesses bit `i` from the pre. -/
def nbDist {n : ℕ} (i : Fin n) (P : Pred i.val) : Dist n where
  Ω := P.Ω
  run ω y := decide (P.guess ω (pre y i) = y i)

/-! ## Many samples -/

/-- A distinguisher for `q` strings of length `n`. -/
structure DistQ (q n : ℕ) where
  Ω : Type
  [fintypeΩ : Fintype Ω]
  [nonemptyΩ : Nonempty Ω]
  run : Ω → (Fin q → Fin n → Bool) → Bool

attribute [instance] DistQ.fintypeΩ DistQ.nonemptyΩ

/-- `q`-sample PRG advantage: `q` outputs on independent seeds versus `q` uniform strings. -/
noncomputable def advPRGq {S : Type} [Fintype S] {q n : ℕ} (G : S → Fin n → Bool)
    (D : DistQ q n) : ℝ :=
  |prob (fun p : D.Ω × (Fin q → S) => D.run p.1 (fun k => G (p.2 k)) = true) -
    prob (fun p : D.Ω × (Fin q → Fin n → Bool) => D.run p.1 p.2 = true)|

/-- **Hybrid reduction** at index `j`: samples before `j` are outputs of `G` on its own
seeds, sample `j` is the challenge, samples after `j` are its own uniform strings. -/
def hybRed {S : Type} [Fintype S] [Nonempty S] {q n : ℕ} (G : S → Fin n → Bool)
    (D : DistQ q n) (j : Fin q) : Dist n where
  Ω := D.Ω × (Fin q → S) × (Fin q → Fin n → Bool)
  run p y := D.run p.1 (fun k => if k < j then G (p.2.1 k) else if k = j then y else p.2.2 k)

/-! ## Stretch extension -/

/-- The state after `k` steps of the iterated generator: apply `G₁` and keep the last `s`
bits. -/
def stateAt {s : ℕ} (G₁ : (Fin s → Bool) → Fin (s + 1) → Bool) :
    (Fin s → Bool) → ℕ → Fin s → Bool
  | x, 0 => x
  | x, k + 1 => stateAt G₁ (fun t => G₁ x t.succ) k

/-- The iterated generator: bit `k` is the first bit of `G₁` applied to the `k`-th state. -/
def iterG {s : ℕ} (G₁ : (Fin s → Bool) → Fin (s + 1) → Bool) (m : ℕ) (x : Fin s → Bool) :
    Fin m → Bool :=
  fun k => G₁ (stateAt G₁ x k.val) 0

/-- **Stretch reduction** at index `j`. On a challenge `z` of length `s + 1` it outputs `j`
uniform bits, then `z₀`, then the iterated generator started from the last `s` bits of `z`,
and runs `D` on the result. -/
def stretchRed {s m : ℕ} (G₁ : (Fin s → Bool) → Fin (s + 1) → Bool) (D : Dist m)
    (j : Fin m) : Dist (s + 1) where
  Ω := D.Ω × (Fin m → Bool)
  run p z := D.run p.1 (fun k =>
    if k.val < j.val then p.2 k
    else if k.val = j.val then z 0
    else G₁ (stateAt G₁ (fun t => z t.succ) (k.val - j.val - 1)) 0)

/-! ## Blum–Micali -/

/-- The Blum–Micali generator with `m` output bits: bit `j` is `h(f^(m-1-j)(x))`. -/
def bmGen {X : Type} (f : X → X) (h : X → Bool) (m : ℕ) (x : X) : Fin m → Bool :=
  fun j => h (f^[m - 1 - j.val] x)

/-- A hardcore-bit predictor: given `f(w)` it guesses `h(w)`. -/
structure HCAdv (X : Type) where
  Ω : Type
  [fintypeΩ : Fintype Ω]
  [nonemptyΩ : Nonempty Ω]
  guess : Ω → X → Bool

attribute [instance] HCAdv.fintypeΩ HCAdv.nonemptyΩ

/-- Hardcore advantage: `|Pr[B(f(w)) = h(w)] - 1/2|` for uniform `w`. -/
noncomputable def advHC {X : Type} [Fintype X] (f : X → X) (h : X → Bool) (B : HCAdv X) : ℝ :=
  |prob (fun p : B.Ω × X => B.guess p.1 (f p.2) = h p.2) - 1 / 2|

/-- **Blum–Micali reduction** at position `i`. On `y = f(w)` it computes the bits
`h(f^(i-1-j)(y))` for `j < i` and runs the next-bit predictor on them. -/
def bmRed {X : Type} (f : X → X) (h : X → Bool) {m : ℕ} (i : Fin m) (P : Pred i.val) :
    HCAdv X where
  Ω := P.Ω
  guess ω y := P.guess ω (fun j => h (f^[i.val - 1 - j.val] y))

end CityPRG


