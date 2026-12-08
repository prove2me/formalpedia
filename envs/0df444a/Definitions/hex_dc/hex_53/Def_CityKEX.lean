-- Prove2me | Definitions.hex_dc.hex_53.Def_CityKEX
-- name    : CityKEX
-- status  : Definition
-- author  : @axhoover
-- created : 2026-12-07T22:37:42.151409+00:00
-- url     : https://prove2.me/theorems/dc533829-8a25-5f5b-abdd-8af591f16f63
-- title:
--   Key exchange from LWE with reconciliation (definitions)
-- statement:
--   The model shared by every statement of the mission. `prob E` is the probability of an event under the uniform distribution on a finite type. For $v\in\mathbb{Z}_q$ ($q\ge1$ arbitrary), `absZ v` is the absolute value of the representative in $(-q/2,q/2]$. `rnd` is modular rounding $\lfloor v\rceil_2=\lfloor\tfrac2q v\rceil\bmod2$, `cross` is cross-rounding $\langle v\rangle_2=\lfloor\tfrac4q v\rfloor\bmod2$, both on the representative in $[0,q)$. `inE` is the error set $E=[-q/8,q/8)\cap\mathbb{Z}$, `inI b` the intervals $I_0=\{0,\dots,\lceil q/4\rceil-1\}$ and $I_1=\{-\lfloor q/4\rfloor,\dots,-1\}$, and `recon w b` is $0$ iff $w\in I_b+E \pmod q$. `dbl v c` $=2v-\bar e\in\mathbb{Z}_{2q}$ is the randomised doubling ($\bar e=0$ w.p. $1/2$, $\pm1$ w.p. $1/4$ each, from two coin bits) and `dbl0 w` $=2w$. A sampler `Samp q` is a map from a finite nonempty coin type to $\mathbb{Z}_q$; `Bdd B` bounds every sample by $B$ in absolute value; `mat` is a matrix of independent samples. `advMLWE σ χ D` is the matrix decision-LWE advantage $|\Pr[D(A,AS+E)=1]-\Pr[D(A,U)=1]|$ with uniform $A$, $S\gets\sigma$, $E\gets\chi$ entrywise, over arbitrary finite index types. The key exchange: Alice sends $B=AS+E$ (`aliceMsg`); Bob sends $B^\prime=S^\prime A+E^\prime$ (`bobMsg`) and the hint $C=\langle V\rangle_2$ (`hint`) for $V=S^\prime B+E^{\prime\prime}$ (`bobVal`), and outputs $\lfloor V\rceil_2$ (`bobKey`); Alice outputs $\mathrm{rec}(B^\prime S,C)$ (`aliceVal`, `aliceKey`); `kexRun` is an honest execution returning the transcript $(A,B,B^\prime,C)$ and Bob's key. `advKEX` is the key-indistinguishability advantage of a passive adversary `KEXAdv`, and `kexRed1`, `kexRed2` are the two fixed reductions to matrix LWE.
-- source:
--   C. Peikert, Lattice cryptography for the Internet, PQCrypto 2014, https://eprint.iacr.org/2014/070; J. Ding, X. Xie, X. Lin, A simple provably secure key exchange scheme based on the learning with errors problem, 2012, https://eprint.iacr.org/2012/688; J. Bos, C. Costello, L. Ducas, I. Mironov, M. Naehrig, V. Nikolaenko, A. Raghunathan, D. Stebila, Frodo: Take off the ring! Practical, quantum-secure key exchange from LWE, CCS 2016, https://eprint.iacr.org/2016/659 (cited by content; internal numbering not checked)

import Mathlib

/-!
# Key exchange from LWE with reconciliation

Fixed parameters `q n m nb mb : ℕ` with `[NeZero q]`; `ZMod q` is the ring of integers modulo
`q` (no primality assumption). All randomness is uniform over finite nonempty types; a
distribution on `ZMod q` is a sampler `Samp q` (a map from uniform finite coins). Adversaries
are arbitrary functions with a finite coin set; the security statement is a concrete
inequality between advantages, against reductions that are defined here.

* `prob`: uniform probability of an event on a finite type.
* `rnd`, `cross`, `recon`: modular rounding `⌊v⌉₂`, cross-rounding `⟨v⟩₂` and the
  reconciliation function `rec(w, b)` (cf. Peikert 2014).
* `dbl`: the randomised doubling `ℤ_q → ℤ_{2q}` used for odd `q`.
* `Samp q`, `Samp.Bdd`, `Samp.mat`: samplers, a bound on the support, a matrix of samples.
* `advMLWE σ χ D`: decision LWE in matrix form, `(A, A S + E)` against `(A, U)`.
* `aliceMsg`, `bobMsg`, `bobVal`, `aliceVal`, `hint`, `bobKey`, `aliceKey`: the key exchange.
* `advKEX`: key indistinguishability against a passive adversary; `kexRed1`, `kexRed2`: the
  two LWE reductions.
-/

namespace CityKEX

open Matrix

/-- Probability of an event under the uniform distribution on a finite type
(`0` if the type is empty). -/
noncomputable def prob {Ω : Type*} [Fintype Ω] (E : Ω → Prop) : ℝ := by
  classical
  exact ((Finset.univ.filter E).card : ℝ) / (Fintype.card Ω : ℝ)

variable {q : ℕ}

/-- Distance of `v ∈ ℤ_q` to `0`: the absolute value of its representative in `(-q/2, q/2]`. -/
def absZ (v : ZMod q) : ℕ := v.valMinAbs.natAbs

/-! ## Rounding, cross-rounding and reconciliation -/

/-- Modular rounding `⌊v⌉₂ = ⌊(2/q)·v⌉ mod 2`, computed on the representative `v.val ∈ [0, q)`
as `⌊(4·v + q) / (2q)⌋ mod 2`. -/
def rnd (v : ZMod q) : Bool := decide ((4 * v.val + q) / (2 * q) % 2 = 1)

/-- Cross-rounding `⟨v⟩₂ = ⌊(4/q)·v⌋ mod 2`, computed on the representative `v.val ∈ [0, q)`. -/
def cross (v : ZMod q) : Bool := decide (4 * v.val / q % 2 = 1)

/-- The error set `E = [-q/8, q/8) ∩ ℤ`, as a subset of `ℤ_q`. -/
def inE (e : ZMod q) : Prop := -(q : ℤ) ≤ 8 * e.valMinAbs ∧ 8 * e.valMinAbs < (q : ℤ)

instance (e : ZMod q) : Decidable (inE e) := by unfold inE; infer_instance

/-- The intervals `I₀ = {0, …, ⌈q/4⌉ - 1}` (for `b = false`) and `I₁ = {-⌊q/4⌋, …, -1}`
(for `b = true`), as subsets of `ℤ_q`. -/
def inI (b : Bool) (v : ZMod q) : Prop := if b then 3 * q ≤ 4 * v.val else 4 * v.val < q

instance (b : Bool) (v : ZMod q) : Decidable (inI b v) := by unfold inI; infer_instance

/-- Reconciliation: `rec(w, b) = 0` if `w ∈ I_b + E (mod q)`, and `1` otherwise. -/
def recon [NeZero q] (w : ZMod q) (b : Bool) : Bool := decide (¬ ∃ e : ZMod q, inE e ∧ inI b (w - e))

/-- The offset `ē ∈ {0, 1, -1}` of the randomised doubling, from two uniform bits: `0` with
probability `1/2`, and `1`, `-1` with probability `1/4` each. -/
def ebar (c : Bool × Bool) : ℤ := if c.1 then 0 else if c.2 then 1 else -1

/-- Randomised doubling `dbl(v) = 2v - ē ∈ ℤ_{2q}`. -/
def dbl (v : ZMod q) (c : Bool × Bool) : ZMod (2 * q) := 2 * (v.val : ZMod (2 * q)) - (ebar c : ZMod (2 * q))

/-- The deterministic doubling `w ↦ 2w ∈ ℤ_{2q}`. -/
def dbl0 (w : ZMod q) : ZMod (2 * q) := 2 * (w.val : ZMod (2 * q))

/-! ## Samplers -/

/-- A distribution on `ℤ_q`, given as a map from uniform coins in a finite nonempty type. -/
structure Samp (q : ℕ) where
  Ω : Type
  [fintypeΩ : Fintype Ω]
  [nonemptyΩ : Nonempty Ω]
  samp : Ω → ZMod q

attribute [instance] Samp.fintypeΩ Samp.nonemptyΩ

/-- Every sample has absolute value at most `B`. -/
def Samp.Bdd (χ : Samp q) (B : ℕ) : Prop := ∀ ω, absZ (χ.samp ω) ≤ B

/-- A matrix of independent samples. -/
def Samp.mat (χ : Samp q) {ι κ : Type} (ω : ι → κ → χ.Ω) : Matrix ι κ (ZMod q) :=
  Matrix.of fun i j => χ.samp (ω i j)

/-! ## Decision LWE in matrix form -/

/-- A distinguisher for matrix LWE: sees `(A, B)` with `A ∈ ℤ_q^{ι×κ}` and `B ∈ ℤ_q^{ι×ν}`.
`ι` indexes the samples, `κ` the coordinates of a secret, `ν` the secrets. -/
structure MLWEAdv (q : ℕ) (ι κ ν : Type) where
  Ω : Type
  [fintypeΩ : Fintype Ω]
  [nonemptyΩ : Nonempty Ω]
  run : Ω → Matrix ι κ (ZMod q) → Matrix ι ν (ZMod q) → Bool

attribute [instance] MLWEAdv.fintypeΩ MLWEAdv.nonemptyΩ

/-- Matrix decision-LWE advantage: `B = A S + E` with uniform `A ∈ ℤ_q^{ι×κ}`, `S ← σ^{κ×ν}`,
`E ← χ^{ι×ν}`, versus uniform `B`. With `σ = χ` this is the normal form. -/
noncomputable def advMLWE [NeZero q] {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν]
    [DecidableEq ι] [DecidableEq κ] [DecidableEq ν] (σ χ : Samp q) (D : MLWEAdv q ι κ ν) : ℝ :=
  |prob (fun w : D.Ω × Matrix ι κ (ZMod q) × (κ → ν → σ.Ω) × (ι → ν → χ.Ω) =>
      D.run w.1 w.2.1 (w.2.1 * σ.mat w.2.2.1 + χ.mat w.2.2.2) = true) -
    prob (fun w : D.Ω × Matrix ι κ (ZMod q) × Matrix ι ν (ZMod q) =>
      D.run w.1 w.2.1 w.2.2 = true)|

/-! ## The key exchange

Public matrix `A ∈ ℤ_q^{m×n}`. Alice has `S ∈ ℤ_q^{n×nb}`, `E ∈ ℤ_q^{m×nb}` and sends
`B = A S + E`. Bob has `S' ∈ ℤ_q^{mb×m}`, `E' ∈ ℤ_q^{mb×n}`, `E'' ∈ ℤ_q^{mb×nb}`, sends
`B' = S' A + E'` and the hint `C = ⟨V⟩₂` for `V = S' B + E''`, and outputs `⌊V⌉₂`.
Alice computes `W = B' S` and outputs `rec(W, C)`. Rounding is entrywise; the key has
`mb · nb` bits. -/

variable {n m nb mb : ℕ}

/-- Alice's message `B = A S + E`. -/
def aliceMsg (A : Matrix (Fin m) (Fin n) (ZMod q)) (S : Matrix (Fin n) (Fin nb) (ZMod q))
    (E : Matrix (Fin m) (Fin nb) (ZMod q)) : Matrix (Fin m) (Fin nb) (ZMod q) := A * S + E

/-- Bob's message `B' = S' A + E'`. -/
def bobMsg (A : Matrix (Fin m) (Fin n) (ZMod q)) (S' : Matrix (Fin mb) (Fin m) (ZMod q))
    (E' : Matrix (Fin mb) (Fin n) (ZMod q)) : Matrix (Fin mb) (Fin n) (ZMod q) := S' * A + E'

/-- Bob's approximate key `V = S' B + E''`. -/
def bobVal (B : Matrix (Fin m) (Fin nb) (ZMod q)) (S' : Matrix (Fin mb) (Fin m) (ZMod q))
    (E'' : Matrix (Fin mb) (Fin nb) (ZMod q)) : Matrix (Fin mb) (Fin nb) (ZMod q) := S' * B + E''

/-- Alice's approximate key `W = B' S`. -/
def aliceVal (B' : Matrix (Fin mb) (Fin n) (ZMod q)) (S : Matrix (Fin n) (Fin nb) (ZMod q)) :
    Matrix (Fin mb) (Fin nb) (ZMod q) := B' * S

/-- The reconciliation hint `C = ⟨V⟩₂`, entrywise. -/
def hint (V : Matrix (Fin mb) (Fin nb) (ZMod q)) : Matrix (Fin mb) (Fin nb) Bool :=
  Matrix.of fun i j => cross (V i j)

/-- Bob's key `⌊V⌉₂`, entrywise. -/
def bobKey (V : Matrix (Fin mb) (Fin nb) (ZMod q)) : Matrix (Fin mb) (Fin nb) Bool :=
  Matrix.of fun i j => rnd (V i j)

/-- Alice's key `rec(W, C)`, entrywise. -/
def aliceKey [NeZero q] (W : Matrix (Fin mb) (Fin nb) (ZMod q)) (C : Matrix (Fin mb) (Fin nb) Bool) :
    Matrix (Fin mb) (Fin nb) Bool :=
  Matrix.of fun i j => recon (W i j) (C i j)

/-- Transcripts `(A, B, B', C)`. -/
abbrev Trans (q n m nb mb : ℕ) :=
  Matrix (Fin m) (Fin n) (ZMod q) × Matrix (Fin m) (Fin nb) (ZMod q) ×
    Matrix (Fin mb) (Fin n) (ZMod q) × Matrix (Fin mb) (Fin nb) Bool

/-- Keys: `mb × nb` bits. -/
abbrev Key (nb mb : ℕ) := Matrix (Fin mb) (Fin nb) Bool

/-- Alice's coins: those of `S ← χ^{n×nb}` and `E ← χ^{m×nb}`. -/
abbrev AliceC (χ : Samp q) (n m nb : ℕ) := (Fin n → Fin nb → χ.Ω) × (Fin m → Fin nb → χ.Ω)

/-- Bob's coins: those of `S' ← χ^{mb×m}`, `E' ← χ^{mb×n}` and `E'' ← χ^{mb×nb}`. -/
abbrev BobC (χ : Samp q) (n m nb mb : ℕ) :=
  (Fin mb → Fin m → χ.Ω) × (Fin mb → Fin n → χ.Ω) × (Fin mb → Fin nb → χ.Ω)

/-- Bob's side of the protocol on `(A, B)` with coins `ρ`: the transcript `(A, B, B', C)` and
Bob's key. -/
def bobRun (χb : Samp q) (A : Matrix (Fin m) (Fin n) (ZMod q)) (B : Matrix (Fin m) (Fin nb) (ZMod q))
    (ρ : BobC χb n m nb mb) : Trans q n m nb mb × Key nb mb :=
  ((A, B, bobMsg A (χb.mat ρ.1) (χb.mat ρ.2.1), hint (bobVal B (χb.mat ρ.1) (χb.mat ρ.2.2))),
    bobKey (bobVal B (χb.mat ρ.1) (χb.mat ρ.2.2)))

/-- An honest execution with public matrix `A`, Alice's coins `α` (samples from `χa`) and
Bob's coins `ρ` (samples from `χb`): the transcript and Bob's key. -/
def kexRun (χa χb : Samp q) (A : Matrix (Fin m) (Fin n) (ZMod q)) (α : AliceC χa n m nb)
    (ρ : BobC χb n m nb mb) : Trans q n m nb mb × Key nb mb :=
  bobRun χb A (aliceMsg A (χa.mat α.1) (χa.mat α.2)) ρ

/-- A passive adversary: sees a transcript and a candidate key. -/
structure KEXAdv (q n m nb mb : ℕ) where
  Ω : Type
  [fintypeΩ : Fintype Ω]
  [nonemptyΩ : Nonempty Ω]
  run : Ω → Trans q n m nb mb → Key nb mb → Bool

attribute [instance] KEXAdv.fintypeΩ KEXAdv.nonemptyΩ

/-- Key-indistinguishability advantage: `|Pr[D(T, K) = 1] - Pr[D(T, U) = 1]|` for an honest
execution with uniform `A`, transcript `T`, Bob's key `K`, and an independent uniform `U`. -/
noncomputable def advKEX [NeZero q] (χa χb : Samp q) (D : KEXAdv q n m nb mb) : ℝ :=
  |prob (fun w : D.Ω × Matrix (Fin m) (Fin n) (ZMod q) × AliceC χa n m nb × BobC χb n m nb mb =>
      D.run w.1 (kexRun χa χb w.2.1 w.2.2.1 w.2.2.2).1 (kexRun χa χb w.2.1 w.2.2.1 w.2.2.2).2 = true) -
    prob (fun w : D.Ω × Matrix (Fin m) (Fin n) (ZMod q) × AliceC χa n m nb × BobC χb n m nb mb ×
        Key nb mb =>
      D.run w.1 (kexRun χa χb w.2.1 w.2.2.1 w.2.2.2.1).1 w.2.2.2.2 = true)|

/-- First LWE reduction (Alice's message), on `m` samples `(A, B)` in dimension `n` with `nb`
secrets: run Bob honestly on `(A, B)`, flip a bit `β`, give the adversary Bob's key if `β = 1`
and a uniform key otherwise, and output whether the adversary's answer equals `β`. -/
def kexRed1 (χb : Samp q) (D : KEXAdv q n m nb mb) : MLWEAdv q (Fin m) (Fin n) (Fin nb) where
  Ω := D.Ω × Bool × BobC χb n m nb mb × Key nb mb
  run w A B :=
    D.run w.1 (bobRun χb A B w.2.2.1).1 (if w.2.1 then (bobRun χb A B w.2.2.1).2 else w.2.2.2) == w.2.1

/-- Second LWE reduction (Bob's messages), on `n + nb` samples `(M, Y)` in dimension `m` with
`mb` secrets; the samples are indexed by `Fin n ⊕ Fin nb`. The first `n` rows of `M` are the
columns of `A`, the last `nb` rows are the columns of `B`; likewise `Y` holds the columns of
`B'` and of `V`. The adversary gets `(A, B, B', ⟨V⟩₂)` and, for a bit `β`, the key `⌊V⌉₂` if
`β = 1` and a uniform key otherwise; the output is whether its answer equals `β`. -/
def kexRed2 (D : KEXAdv q n m nb mb) : MLWEAdv q (Fin n ⊕ Fin nb) (Fin m) (Fin mb) where
  Ω := D.Ω × Bool × Key nb mb
  run w M Y :=
    D.run w.1
      (Matrix.of fun i j => M (Sum.inl j) i, Matrix.of fun i j => M (Sum.inr j) i,
        Matrix.of fun i j => Y (Sum.inl j) i, hint (Matrix.of fun i j => Y (Sum.inr j) i))
      (if w.2.1 then bobKey (Matrix.of fun i j => Y (Sum.inr j) i) else w.2.2) == w.2.1

end CityKEX


