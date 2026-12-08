-- Prove2me | Definitions.hex_39.hex_38.Def_CityRegev
-- name    : CityRegev
-- status  : Definition
-- author  : @axhoover
-- created : 2026-12-07T22:29:42.378796+00:00
-- url     : https://prove2.me/theorems/393828b8-e6f9-5990-aba6-e18c123776f0
-- title:
--   Public-key encryption from LWE: Regev, dual Regev and Lindner–Peikert (definitions)
-- statement:
--   The model shared by every statement of the mission, for an arbitrary modulus $q\ge1$.
--
--   - `prob`, `sd`: probability of an event under uniform coins from a finite type, and statistical distance $\tfrac12\sum_z|\Pr[X=z]-\Pr[Y=z]|$ of two finite random variables.
--   - `absZ`, `half`, `encBit`, `decode`, `bvec`: $|v|$ for $v\in\mathbb{Z}_q$ (representative in $(-q/2,q/2]$), $\lfloor q/2\rfloor$, the encoding $\mu\lfloor q/2\rfloor$ of a bit, its decoder, and the embedding of $\{0,1\}^m$ in $\mathbb{Z}_q^m$.
--   - `Samp q`, `Samp.unif`, `Samp.Bdd`, `Samp.vec`: a distribution on $\mathbb{Z}_q$ as a map from uniform coins in a finite nonempty type; the uniform sampler; $B$-boundedness of the support; a vector of independent samples.
--   - `LWEAdv`, `advLWE σ χ D`: decision-LWE distinguishers and advantage $|\Pr[D(A,As+e)=1]-\Pr[D(A,u)=1]|$ with $A\in\mathbb{Z}_q^{m\times n}$ uniform, $s\gets\sigma^n$, $e\gets\chi^m$.
--   - `PKE`, `PKE.Correct`, `CPAAdv`, `advCPA`: bit encryption with uniform finite coins, perfect correctness, and IND-CPA advantage $|\Pr[\mathcal{A}(pk,\mathrm{Enc}(pk,1))=1]-\Pr[\mathcal{A}(pk,\mathrm{Enc}(pk,0))=1]|$.
--   - `regev`, `dualRegev`, `lp`: Regev encryption, dual Regev encryption with uniform binary secret keys, and Lindner–Peikert encryption.
--   - `regevRed`, `dualRed`, `lpRed1`, `lpRed2`: the LWE distinguishers built from a CPA adversary; each runs the adversary once on a bit it samples and outputs whether the adversary guessed it.
-- source:
--   O. Regev, On lattices, learning with errors, random linear codes, and cryptography, STOC 2005 / J. ACM 2009, https://arxiv.org/abs/2401.03703; C. Gentry, C. Peikert, V. Vaikuntanathan, Trapdoors for hard lattices and new cryptographic constructions, STOC 2008, https://eprint.iacr.org/2007/432; R. Lindner, C. Peikert, Better key sizes (and attacks) for LWE-based encryption, CT-RSA 2011, https://eprint.iacr.org/2010/613 (cited by content; internal numbering not checked)

import Mathlib

/-!
# Public-key encryption from LWE: Regev, dual Regev and Lindner–Peikert

Fixed parameters `q n m : ℕ` with `[NeZero q]`; `ZMod q` is the ring of integers modulo `q`
(no primality assumption). All randomness is uniform over finite nonempty types; a
distribution on `ZMod q` is a sampler `Samp q` (a map from uniform finite coins). Adversaries
are arbitrary functions with a finite coin set; security statements are concrete inequalities
between advantages, against reductions that are defined here.

* `prob`, `sd`: uniform probability and statistical distance of two finite random variables.
* `Samp q`, `Samp.unif`, `Samp.Bdd`: samplers, the uniform sampler, a bound on the support.
* `advLWE σ χ D`: decision LWE with `m` samples in dimension `n`, secret coordinates from `σ`,
  errors from `χ`. `σ = Samp.unif q` is standard LWE; `σ = χ` is the normal form.
* `PKE`, `PKE.Correct`, `advCPA`: bit encryption, perfect correctness, IND-CPA advantage.
* `regev`, `dualRegev`, `lp`: the three schemes; `regevRed`, `dualRed`, `lpRed1`, `lpRed2`:
  their LWE reductions.
-/

namespace CityRegev

open Matrix

/-- Probability of an event under the uniform distribution on a finite type
(`0` if the type is empty). -/
noncomputable def prob {Ω : Type*} [Fintype Ω] (E : Ω → Prop) : ℝ := by
  classical
  exact ((Finset.univ.filter E).card : ℝ) / (Fintype.card Ω : ℝ)

/-- Statistical distance between the laws of `X` and `Y` under uniform coins:
`(1/2) · Σ_z |Pr[X = z] - Pr[Y = z]|`. -/
noncomputable def sd {Ω₁ Ω₂ Z : Type*} [Fintype Ω₁] [Fintype Ω₂] [Fintype Z]
    (X : Ω₁ → Z) (Y : Ω₂ → Z) : ℝ :=
  (1 / 2) * ∑ z, |prob (fun ω => X ω = z) - prob (fun ω => Y ω = z)|

variable {q : ℕ} [NeZero q]

/-- Distance of `v ∈ ℤ_q` to `0`: the absolute value of its representative in `(-q/2, q/2]`. -/
def absZ (v : ZMod q) : ℕ := v.valMinAbs.natAbs

/-- `⌊q/2⌋` as an element of `ℤ_q`. -/
def half (q : ℕ) : ZMod q := ((q / 2 : ℕ) : ZMod q)

/-- Encoding of a bit: `μ · ⌊q/2⌋`. -/
def encBit (q : ℕ) (μ : Bool) : ZMod q := if μ then half q else 0

/-- Decoding: `false` if `v` is at least as close to `0` as to `⌊q/2⌋` modulo `q`, else `true`. -/
def decode (v : ZMod q) : Bool := decide (absZ (v - half q) < absZ v)

/-- A `0/1` vector as a vector over `ℤ_q`. -/
def bvec {m : ℕ} (r : Fin m → Bool) : Fin m → ZMod q := fun i => if r i then 1 else 0

/-! ## Samplers -/

/-- A distribution on `ℤ_q`, given as a map from uniform coins in a finite nonempty type. -/
structure Samp (q : ℕ) where
  Ω : Type
  [fintypeΩ : Fintype Ω]
  [nonemptyΩ : Nonempty Ω]
  samp : Ω → ZMod q

attribute [instance] Samp.fintypeΩ Samp.nonemptyΩ

/-- The uniform distribution on `ℤ_q`. -/
def Samp.unif (q : ℕ) [NeZero q] : Samp q where
  Ω := ZMod q
  samp := id

/-- Every sample has absolute value at most `B`. -/
def Samp.Bdd (χ : Samp q) (B : ℕ) : Prop := ∀ ω, absZ (χ.samp ω) ≤ B

/-- A vector of independent samples. -/
def Samp.vec (χ : Samp q) {k : ℕ} (ω : Fin k → χ.Ω) : Fin k → ZMod q := fun i => χ.samp (ω i)

/-! ## Decision LWE -/

/-- A decision-LWE distinguisher for `m` samples in dimension `n`: sees `(A, b)` with
`A ∈ ℤ_q^{m×n}` and `b ∈ ℤ_q^m`. -/
structure LWEAdv (q n m : ℕ) where
  Ω : Type
  [fintypeΩ : Fintype Ω]
  [nonemptyΩ : Nonempty Ω]
  run : Ω → Matrix (Fin m) (Fin n) (ZMod q) → (Fin m → ZMod q) → Bool

attribute [instance] LWEAdv.fintypeΩ LWEAdv.nonemptyΩ

/-- Decision-LWE advantage: `b = A s + e` with uniform `A`, `s ← σⁿ`, `e ← χᵐ`, versus uniform
`b`. With `σ = Samp.unif q` this is LWE with uniform secret; with `σ = χ` the normal form. -/
noncomputable def advLWE (σ χ : Samp q) {n m : ℕ} (D : LWEAdv q n m) : ℝ :=
  |prob (fun w : D.Ω × Matrix (Fin m) (Fin n) (ZMod q) × (Fin n → σ.Ω) × (Fin m → χ.Ω) =>
      D.run w.1 w.2.1 (w.2.1 *ᵥ σ.vec w.2.2.1 + χ.vec w.2.2.2) = true) -
    prob (fun w : D.Ω × Matrix (Fin m) (Fin n) (ZMod q) × (Fin m → ZMod q) =>
      D.run w.1 w.2.1 w.2.2 = true)|

/-! ## Bit encryption -/

/-- A public-key encryption scheme for one bit; key generation and encryption take uniform
coins from finite nonempty types. -/
structure PKE where
  PK : Type
  SK : Type
  CT : Type
  KC : Type
  EC : Type
  [fintypeKC : Fintype KC]
  [nonemptyKC : Nonempty KC]
  [fintypeEC : Fintype EC]
  [nonemptyEC : Nonempty EC]
  keygen : KC → PK × SK
  enc : PK → Bool → EC → CT
  dec : SK → CT → Bool

attribute [instance] PKE.fintypeKC PKE.nonemptyKC PKE.fintypeEC PKE.nonemptyEC

/-- Perfect correctness: decryption recovers the bit for all coins. -/
def PKE.Correct (P : PKE) : Prop :=
  ∀ (k : P.KC) (r : P.EC) (μ : Bool), P.dec (P.keygen k).2 (P.enc (P.keygen k).1 μ r) = μ

/-- An IND-CPA adversary for bit encryption: sees the public key and a ciphertext. -/
structure CPAAdv (PK CT : Type) where
  Ω : Type
  [fintypeΩ : Fintype Ω]
  [nonemptyΩ : Nonempty Ω]
  run : Ω → PK → CT → Bool

attribute [instance] CPAAdv.fintypeΩ CPAAdv.nonemptyΩ

/-- IND-CPA advantage: `|Pr[A(pk, Enc(pk, 1)) = 1] - Pr[A(pk, Enc(pk, 0)) = 1]|`. -/
noncomputable def advCPA (P : PKE) (A : CPAAdv P.PK P.CT) : ℝ :=
  |prob (fun w : A.Ω × P.KC × P.EC =>
      A.run w.1 (P.keygen w.2.1).1 (P.enc (P.keygen w.2.1).1 true w.2.2) = true) -
    prob (fun w : A.Ω × P.KC × P.EC =>
      A.run w.1 (P.keygen w.2.1).1 (P.enc (P.keygen w.2.1).1 false w.2.2) = true)|

/-- Public keys `(A, b)` with `A ∈ ℤ_q^{m×n}`, `b ∈ ℤ_q^m` (Regev, Lindner–Peikert). -/
abbrev PKmn (q n m : ℕ) := Matrix (Fin m) (Fin n) (ZMod q) × (Fin m → ZMod q)

/-- Ciphertexts `(c₁, c₂) ∈ ℤ_q^k × ℤ_q`. -/
abbrev CTk (q k : ℕ) := (Fin k → ZMod q) × ZMod q

/-! ## Regev encryption -/

/-- Regev encryption: `(Σ_{i : rᵢ = 1} aᵢ, Σ_{i : rᵢ = 1} bᵢ + μ⌊q/2⌋)`. -/
def regevEnc {n m : ℕ} (pk : PKmn q n m) (μ : Bool) (r : Fin m → Bool) : CTk q n :=
  (bvec r ᵥ* pk.1, bvec r ⬝ᵥ pk.2 + encBit q μ)

/-- Decryption for a secret `s ∈ ℤ_q^k`: decode `c₂ - ⟨c₁, s⟩`. -/
def innerDec {k : ℕ} (s : Fin k → ZMod q) (c : CTk q k) : Bool := decode (c.2 - c.1 ⬝ᵥ s)

/-- Regev's cryptosystem: `pk = (A, A s + e)` with uniform `A`, `s` and `e ← χᵐ`; `sk = s`. -/
def regev (n m : ℕ) (χ : Samp q) : PKE where
  PK := PKmn q n m
  SK := Fin n → ZMod q
  CT := CTk q n
  KC := Matrix (Fin m) (Fin n) (ZMod q) × (Fin n → ZMod q) × (Fin m → χ.Ω)
  EC := Fin m → Bool
  keygen k := ((k.1, k.1 *ᵥ k.2.1 + χ.vec k.2.2), k.2.1)
  enc := regevEnc
  dec := innerDec

/-- LWE reduction for Regev encryption: use `(A, b)` as public key, encrypt a random bit `μ`,
output whether the adversary guesses `μ`. -/
def regevRed {n m : ℕ} (A : CPAAdv (PKmn q n m) (CTk q n)) : LWEAdv q n m where
  Ω := A.Ω × Bool × (Fin m → Bool)
  run w M b := A.run w.1 (M, b) (regevEnc (M, b) w.2.1 w.2.2) == w.2.1

/-! ## Dual Regev encryption -/

/-- Dual Regev public keys `(A, u)` with `u ∈ ℤ_q^n`. -/
abbrev DualPK (q n m : ℕ) := Matrix (Fin m) (Fin n) (ZMod q) × (Fin n → ZMod q)

/-- Dual Regev encryption: `(A s + x, ⟨u, s⟩ + x' + μ⌊q/2⌋)`. -/
def dualEnc {n m : ℕ} (pk : DualPK q n m) (μ : Bool)
    (s : Fin n → ZMod q) (x : Fin m → ZMod q) (x' : ZMod q) : CTk q m :=
  (pk.1 *ᵥ s + x, pk.2 ⬝ᵥ s + x' + encBit q μ)

/-- Dual Regev: `sk = e ∈ {0,1}ᵐ` uniform, `pk = (A, u = Σ_{i : eᵢ = 1} aᵢ)`; encryption uses a
uniform `s ∈ ℤ_q^n` and errors `x ← χᵐ`, `x' ← χ`; decryption decodes `c₂ - ⟨c₁, e⟩`. -/
def dualRegev (n m : ℕ) (χ : Samp q) : PKE where
  PK := DualPK q n m
  SK := Fin m → Bool
  CT := CTk q m
  KC := Matrix (Fin m) (Fin n) (ZMod q) × (Fin m → Bool)
  EC := (Fin n → ZMod q) × (Fin m → χ.Ω) × χ.Ω
  keygen k := ((k.1, bvec k.2 ᵥ* k.1), k.2)
  enc pk μ r := dualEnc pk μ r.1 (χ.vec r.2.1) (χ.samp r.2.2)
  dec e c := innerDec (bvec e) c

/-- LWE reduction for dual Regev, on `m + 1` samples `(M, b)`: the first `m` rows of `M` are
`A`, the last row is `u`; the ciphertext is `b` with `μ⌊q/2⌋` added to its last entry. -/
def dualRed {n m : ℕ} (A : CPAAdv (DualPK q n m) (CTk q m)) : LWEAdv q n (m + 1) where
  Ω := A.Ω × Bool
  run w M b :=
    A.run w.1 (Matrix.of fun i => M (Fin.castSucc i), M (Fin.last m))
      (fun i => b (Fin.castSucc i), b (Fin.last m) + encBit q w.2) == w.2

/-! ## Lindner–Peikert encryption -/

/-- Lindner–Peikert encryption: `(r A + e₁, ⟨r, b⟩ + e₂ + μ⌊q/2⌋)`. -/
def lpEnc {n m : ℕ} (pk : PKmn q n m) (μ : Bool)
    (r : Fin m → ZMod q) (e₁ : Fin n → ZMod q) (e₂ : ZMod q) : CTk q n :=
  (r ᵥ* pk.1 + e₁, r ⬝ᵥ pk.2 + e₂ + encBit q μ)

/-- The Lindner–Peikert cryptosystem: `pk = (A, A s + e)` with `s ← χkⁿ`, `e ← χkᵐ`; encryption
uses `r ← χeᵐ`, `e₁ ← χeⁿ`, `e₂ ← χe`; `sk = s`. -/
def lp (n m : ℕ) (χk χe : Samp q) : PKE where
  PK := PKmn q n m
  SK := Fin n → ZMod q
  CT := CTk q n
  KC := Matrix (Fin m) (Fin n) (ZMod q) × (Fin n → χk.Ω) × (Fin m → χk.Ω)
  EC := (Fin m → χe.Ω) × (Fin n → χe.Ω) × χe.Ω
  keygen k := ((k.1, k.1 *ᵥ χk.vec k.2.1 + χk.vec k.2.2), χk.vec k.2.1)
  enc pk μ r := lpEnc pk μ (χe.vec r.1) (χe.vec r.2.1) (χe.samp r.2.2)
  dec := innerDec

/-- First LWE reduction for Lindner–Peikert (key generation): use `(A, b)` as public key,
encrypt a random bit honestly, output whether the adversary guesses it. -/
def lpRed1 {n m : ℕ} (χe : Samp q) (A : CPAAdv (PKmn q n m) (CTk q n)) : LWEAdv q n m where
  Ω := A.Ω × Bool × (Fin m → χe.Ω) × (Fin n → χe.Ω) × χe.Ω
  run w M b :=
    A.run w.1 (M, b)
      (lpEnc (M, b) w.2.1 (χe.vec w.2.2.1) (χe.vec w.2.2.2.1) (χe.samp w.2.2.2.2)) == w.2.1

/-- Second LWE reduction for Lindner–Peikert (encryption), on `n + 1` samples `(M, c)` in
dimension `m`: the first `n` rows of `M` are the columns of `A`, the last row is `b`; the
ciphertext is `c` with `μ⌊q/2⌋` added to its last entry. -/
def lpRed2 {n m : ℕ} (A : CPAAdv (PKmn q n m) (CTk q n)) : LWEAdv q m (n + 1) where
  Ω := A.Ω × Bool
  run w M c :=
    A.run w.1 (Matrix.of fun i j => M (Fin.castSucc j) i, M (Fin.last n))
      (fun j => c (Fin.castSucc j), c (Fin.last n) + encBit q w.2) == w.2

end CityRegev


