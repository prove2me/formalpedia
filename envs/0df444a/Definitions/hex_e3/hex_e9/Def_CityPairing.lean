-- Prove2me | Definitions.hex_e3.hex_e9.Def_CityPairing
-- name    : CityPairing
-- status  : Definition
-- author  : @axhoover
-- created : 2026-12-07T22:40:48.615772+00:00
-- url     : https://prove2.me/theorems/e3e9e6f2-2494-594f-a1f7-b429ee706590
-- title:
--   Bilinear groups, BLS/BGLS signatures and Boneh–Franklin encryption in the random-oracle model
-- statement:
--   The model shared by every statement of the mission. `prob` is the uniform counting probability over a finite type. `OComp Q R α` is a query tree of adaptive oracle programs with `run` against a stateful oracle; `Adv`/`OAdv` are (oracle) adversaries with finite nonempty coins. A `BilinGroup p G GT` is a group $G$ with exactly $p$ elements (additive, a $\mathbb Z/p$-module), a generator $P$ and a bilinear map $e\colon G\times G\to G_T$ with $e(P,P)\ne0$; `BilinGroup.toy` is $G=G_T=\mathbb Z/p$, $e(a,b)=ab$. Problems: `advCDH`, `advDDH`, `advBDH`. Schemes and games: BLS signatures with the EUF-CMA game `advBLS` (random oracle $H\colon M\to G$ uniform, signing budget enforced by the oracle); BGLS aggregation with the aggregate chosen-key game `advAgg`; Boneh–Franklin `bfEnc`/`bfDec`, BasicPub with its IND-CPA game `advPub`, BasicIdent with its IND-ID-CPA game `advIBE`. Fixed reductions and explicit algorithms, defined before any adversary is quantified: `pairDDH`, `bdhOfCdh`, `blsRed`, `aggRed`, `rogueForger`, `pubRed`, `ibeRed`.
-- source:
--   D. Boneh, M. Franklin, Identity-Based Encryption from the Weil Pairing, CRYPTO 2001 / SIAM J. Comput. 32(3), 2003, https://eprint.iacr.org/2001/090; D. Boneh, B. Lynn, H. Shacham, Short Signatures from the Weil Pairing, ASIACRYPT 2001 / J. Cryptology 17(4), 2004, https://doi.org/10.1007/s00145-004-0314-9; D. Boneh, C. Gentry, B. Lynn, H. Shacham, Aggregate and Verifiably Encrypted Signatures from Bilinear Maps, EUROCRYPT 2003, https://eprint.iacr.org/2002/175; J.-S. Coron, On the Exact Security of Full Domain Hash, CRYPTO 2000, https://doi.org/10.1007/3-540-44598-6_14

import Mathlib

/-!
# Pairing-based cryptography in the random-oracle model: BLS signatures and Boneh–Franklin IBE

* **Bilinear groups.** A group `G` of prime order `p` is written additively, as a module over
  `ZMod p` with `Fintype.card G = p` (so `a • x` is scalar multiplication `aP`, written `x^a`
  in multiplicative notation). The target group `GT` is also written additively. A
  `BilinGroup p G GT` is a generator `P` and a `ZMod p`-bilinear map `e : G × G → GT` with
  `e P P ≠ 0` (non-degeneracy); bilinearity reads `e (a • x) (b • y) = (a * b) • e x y`.
  `BilinGroup.toy` is the instance `G = GT = ZMod p`, `e a b = a * b`.
* **Probabilities** are uniform averages over finite types (`prob`). Random oracles are
  uniformly random functions between finite types, sampled as part of the game's coins.
* **Adversaries** are computationally unbounded, with finite nonempty coin sets. Oracle
  adversaries are query trees (`OComp`) run against a stateful oracle (`OComp.run`); query
  budgets are enforced by the game oracles.
* **Problems.** CDH (`advCDH`), DDH (`advDDH`) in `G`, bilinear Diffie–Hellman (`advBDH`).
* **Schemes and games.** BLS signatures and their EUF-CMA game (`advBLS`); BGLS aggregation
  and the aggregate chosen-key game (`advAgg`); Boneh–Franklin `BasicPub` with its IND-CPA
  game (`advPub`) and `BasicIdent` with its IND-ID-CPA game (`advIBE`).
* **Fixed reductions**, defined here before any adversary is quantified: `bdhOfCdh`,
  `blsRed`, `aggRed`, `pubRed`, `ibeRed`; and the explicit algorithms `pairDDH` (a DDH
  distinguisher) and `rogueForger` (the rogue-key attack on aggregation of equal messages).
-/

namespace CityPairing

/-- Probability of an event under the uniform distribution on a finite type
(`0` if the type is empty). -/
noncomputable def prob {Ω : Type*} [Fintype Ω] (E : Ω → Prop) : ℝ := by
  classical
  exact ((Finset.univ.filter E).card : ℝ) / (Fintype.card Ω : ℝ)

/-! ## Oracle computations and adversaries -/

/-- A computation with adaptive access to an oracle with queries `Q` and answers `R`. -/
inductive OComp (Q R α : Type) : Type
  | ret : α → OComp Q R α
  | query : Q → (R → OComp Q R α) → OComp Q R α

/-- Run a computation against a stateful oracle `O`; returns the result and final state. -/
def OComp.run {Q R α S : Type} (O : S → Q → R × S) : OComp Q R α → S → α × S
  | .ret a, s => (a, s)
  | .query q k, s => OComp.run O (k (O s q).1) (O s q).2

/-- An oracle adversary with finite nonempty coins `Ω`, input `I`, queries `Q`, answers `R`
and output `α`. -/
structure OAdv (I Q R α : Type) where
  Ω : Type
  [fintypeΩ : Fintype Ω]
  [nonemptyΩ : Nonempty Ω]
  comp : Ω → I → OComp Q R α

attribute [instance] OAdv.fintypeΩ OAdv.nonemptyΩ

/-- An adversary without oracles: finite nonempty coins `Ω`, input `I`, output `α`. -/
structure Adv (I α : Type) where
  Ω : Type
  [fintypeΩ : Fintype Ω]
  [nonemptyΩ : Nonempty Ω]
  run : Ω → I → α

attribute [instance] Adv.fintypeΩ Adv.nonemptyΩ

/-! ## Bilinear groups -/

/-- A bilinear group of prime order `p`: `G` has exactly `p` elements, `P` is a generator
and `e` is a non-degenerate bilinear map into `GT`. Both groups are written additively. -/
structure BilinGroup (p : ℕ) [Fact p.Prime] (G GT : Type) [AddCommGroup G]
    [Module (ZMod p) G] [Fintype G] [AddCommGroup GT] [Module (ZMod p) GT] where
  /-- The generator. -/
  P : G
  /-- The pairing. -/
  e : G →ₗ[ZMod p] G →ₗ[ZMod p] GT
  card_eq : Fintype.card G = p
  nondeg : e P P ≠ 0

/-- The toy bilinear group `G = GT = ZMod p`, `P = 1`, `e a b = a * b`. -/
def BilinGroup.toy (p : ℕ) [Fact p.Prime] : BilinGroup p (ZMod p) (ZMod p) where
  P := 1
  e := LinearMap.mul (ZMod p) (ZMod p)
  card_eq := ZMod.card p
  nondeg := by simp

variable {p : ℕ} [Fact p.Prime] {G GT : Type} [AddCommGroup G] [Module (ZMod p) G]
  [Fintype G] [DecidableEq G] [AddCommGroup GT] [Module (ZMod p) GT]

/-! ## Diffie–Hellman problems -/

/-- CDH advantage in `G`: `Pr[A(aP, bP) = abP]` for uniform `a, b ∈ ZMod p`. -/
noncomputable def advCDH (B : BilinGroup p G GT) (A : Adv (G × G) G) : ℝ :=
  prob (fun w : A.Ω × ZMod p × ZMod p =>
    A.run w.1 (w.2.1 • B.P, w.2.2 • B.P) = (w.2.1 * w.2.2) • B.P)

/-- DDH advantage in `G`: `|Pr[D(aP, bP, abP) = 1] - Pr[D(aP, bP, cP) = 1]|` for uniform
`a, b, c ∈ ZMod p`. -/
noncomputable def advDDH (B : BilinGroup p G GT) (D : Adv (G × G × G) Bool) : ℝ :=
  |prob (fun w : D.Ω × ZMod p × ZMod p =>
      D.run w.1 (w.2.1 • B.P, w.2.2 • B.P, (w.2.1 * w.2.2) • B.P) = true) -
    prob (fun w : D.Ω × ZMod p × ZMod p × ZMod p =>
      D.run w.1 (w.2.1 • B.P, w.2.2.1 • B.P, w.2.2.2 • B.P) = true)|

/-- BDH advantage: `Pr[A(aP, bP, cP) = e(P, P)^{abc}]` for uniform `a, b, c ∈ ZMod p`
(in additive notation the target is `(a * b * c) • e P P`). -/
noncomputable def advBDH (B : BilinGroup p G GT) (A : Adv (G × G × G) GT) : ℝ :=
  prob (fun w : A.Ω × ZMod p × ZMod p × ZMod p =>
    A.run w.1 (w.2.1 • B.P, w.2.2.1 • B.P, w.2.2.2 • B.P) =
      (w.2.1 * w.2.2.1 * w.2.2.2) • B.e B.P B.P)

/-- **The pairing DDH distinguisher**: on `(X, Y, Z)` accept iff `e(X, Y) = e(P, Z)`. -/
def pairDDH [DecidableEq GT] (B : BilinGroup p G GT) : Adv (G × G × G) Bool where
  Ω := Unit
  run _ x := decide (B.e x.1 x.2.1 = B.e B.P x.2.2)

/-- **BDH from CDH**: on `(X, Y, Z)` run the CDH solver on `(X, Y)` and pair its answer
with `Z`. -/
def bdhOfCdh (B : BilinGroup p G GT) (A : Adv (G × G) G) : Adv (G × G × G) GT where
  Ω := A.Ω
  run ω x := B.e (A.run ω (x.1, x.2.1)) x.2.2

/-! ## BLS signatures

Secret key `x ∈ ZMod p`, public key `x • P`, signature `x • H(m)` for a random oracle
`H : M → G`. -/

/-- BLS verification of `σ` on the hash value `h` under public key `pk`:
`e(σ, P) = e(h, pk)`. -/
def blsVerify (B : BilinGroup p G GT) (pk h σ : G) : Prop := B.e σ B.P = B.e h pk

section BLS

variable {M : Type}

/-- Oracle of the EUF-CMA game for BLS with secret key `x` and random oracle `H`. State =
list of messages signed so far. A hash query `.inl m` returns `H m`; the first `qS`
signing queries `.inr m` return `x • H m`; later signing queries return `0` and are not
recorded. -/
def blsO (qS : ℕ) (x : ZMod p) (H : M → G) : List M → M ⊕ M → G × List M
  | L, .inl m => (H m, L)
  | L, .inr m => if L.length < qS then (x • H m, L ++ [m]) else (0, L)

/-- The forger (given the public key `x • P`) wins the EUF-CMA game on coins `(ω, x, H)`:
its output `(m*, σ*)` verifies and `m*` was not signed. -/
def blsWins [DecidableEq M] (B : BilinGroup p G GT) (qS : ℕ)
    (F : OAdv G (M ⊕ M) G (M × G)) (w : F.Ω × ZMod p × (M → G)) : Prop :=
  let out := (F.comp w.1 (w.2.1 • B.P)).run (blsO qS w.2.1 w.2.2) []
  blsVerify B (w.2.1 • B.P) (w.2.2 out.1.1) out.1.2 ∧ out.1.1 ∉ out.2

/-- EUF-CMA advantage against BLS with at most `qS` signing queries; the random oracle is
a uniformly random function `H : M → G` and the secret key is uniform in `ZMod p`. -/
noncomputable def advBLS [Fintype M] [DecidableEq M] (B : BilinGroup p G GT) (qS : ℕ)
    (F : OAdv G (M ⊕ M) G (M × G)) : ℝ :=
  prob (blsWins B qS F)

/-- Oracle simulated by the CDH reductions on instance `(X, Y) = (aP, bP)`: with coins
`c : M → Fin N` and `r : M → ZMod p`, `H(m) = Y + r(m) • P` if `c m = 0` and
`H(m) = r(m) • P` otherwise; a signing query on `m` with `c m ≠ 0` is answered `r(m) • X`,
one with `c m = 0` is answered `0`; the signing budget is enforced as in `blsO`. -/
def blsSimO (B : BilinGroup p G GT) {N : ℕ} (qS : ℕ) (X Y : G) (c : M → Fin N)
    (r : M → ZMod p) : List M → M ⊕ M → G × List M
  | L, .inl m => (if (c m).val = 0 then Y + r m • B.P else r m • B.P, L)
  | L, .inr m =>
    if L.length < qS then (if (c m).val = 0 then 0 else r m • X, L ++ [m]) else (0, L)

/-- **The BLS reduction** (Coron-style, bias `1 / N`). Coins: the forger's coins,
`c : M → Fin N` and `r : M → ZMod p`. On `(X, Y)` it runs the forger with public key `X`
against `blsSimO` and outputs `σ* - r(m*) • X`. -/
def blsRed [Fintype M] [DecidableEq M] (B : BilinGroup p G GT) (N : ℕ) [NeZero N] (qS : ℕ)
    (F : OAdv G (M ⊕ M) G (M × G)) : Adv (G × G) G where
  Ω := F.Ω × (M → Fin N) × (M → ZMod p)
  run w xy :=
    let out := (F.comp w.1 xy.1).run (blsSimO B qS xy.1 xy.2 w.2.1 w.2.2) []
    out.1.2 - w.2.2 out.1.1 • xy.1

/-! ## BGLS aggregate signatures -/

/-- Output of an aggregate forger: the message `m₁` for the challenge key, a list of
further (public key, message) pairs chosen by the forger, and an aggregate signature. -/
abbrev AggOut (G M : Type) := M × List (G × M) × G

/-- Aggregate verification: `e(σ, P) = e(H(m₁), pk₁) + ∑ᵢ e(H(mᵢ), pkᵢ)`. -/
def aggVerify (B : BilinGroup p G GT) (H : M → G) (pk : G) (m : M) (others : List (G × M))
    (σ : G) : Prop :=
  B.e σ B.P = B.e (H m) pk + (others.map (fun vm => B.e (H vm.2) vm.1)).sum

/-- The aggregate chosen-key game on coins `(ω, x, H)`: the forger gets the challenge key
`x • P`, hash and signing oracles (`blsO`), and outputs `(m₁, others, σ)`. It wins if the
aggregate verifies, `m₁` was not signed, there are at most `n` further signers, and (when
`distinct = true`, as BGLS aggregate verification requires) the messages are pairwise
distinct. -/
def aggWins [DecidableEq M] (B : BilinGroup p G GT) (distinct : Bool) (n qS : ℕ)
    (F : OAdv G (M ⊕ M) G (AggOut G M)) (w : F.Ω × ZMod p × (M → G)) : Prop :=
  let out := (F.comp w.1 (w.2.1 • B.P)).run (blsO qS w.2.1 w.2.2) []
  aggVerify B w.2.2 (w.2.1 • B.P) out.1.1 out.1.2.1 out.1.2.2 ∧ out.1.1 ∉ out.2 ∧
    out.1.2.1.length ≤ n ∧
    (distinct = true → (out.1.1 :: out.1.2.1.map Prod.snd).Nodup)

/-- Advantage in the aggregate chosen-key game (`n` further signers, `qS` signing
queries), for a uniform secret key and a uniformly random function `H : M → G`. -/
noncomputable def advAgg [Fintype M] [DecidableEq M] (B : BilinGroup p G GT)
    (distinct : Bool) (n qS : ℕ) (F : OAdv G (M ⊕ M) G (AggOut G M)) : ℝ :=
  prob (aggWins B distinct n qS F)

/-- **The BGLS reduction** (bias `1 / N`). On `(X, Y)` it runs the forger with challenge
key `X` against `blsSimO` and outputs `σ - r(m₁) • X - ∑ᵢ r(mᵢ) • pkᵢ`. -/
def aggRed [Fintype M] [DecidableEq M] (B : BilinGroup p G GT) (N : ℕ) [NeZero N] (qS : ℕ)
    (F : OAdv G (M ⊕ M) G (AggOut G M)) : Adv (G × G) G where
  Ω := F.Ω × (M → Fin N) × (M → ZMod p)
  run w xy :=
    let out := (F.comp w.1 xy.1).run (blsSimO B qS xy.1 xy.2 w.2.1 w.2.2) []
    out.1.2.2 - w.2.2 out.1.1 • xy.1 - (out.1.2.1.map (fun vm => w.2.2 vm.2 • vm.1)).sum

/-- **The rogue-key forger**: on challenge key `pk` it asks for `H(m)`, registers the
second key `P - pk` on the same message `m`, and outputs the aggregate `H(m)`. It makes no
signing query. -/
def rogueForger (B : BilinGroup p G GT) (m : M) : OAdv G (M ⊕ M) G (AggOut G M) where
  Ω := Unit
  comp _ pk := .query (.inl m) (fun h => .ret (m, [(B.P - pk, m)], h))

end BLS

/-! ## Boneh–Franklin encryption

Messages and hash values live in a finite abelian group `W` (for `W = (ZMod 2)^n`, `+` and
`-` are XOR). Master key `s ∈ ZMod p`, `Ppub = s • P`; the public key of identity `id` is
`Q = H₁(id) ∈ G` and its private key is `s • Q`; `H₂ : GT → W`. -/

section BF

variable {W : Type} [AddCommGroup W]

/-- Encryption of `m` to the public key `Q` under `Ppub` with coins `r`:
`(rP, m + H₂(e(Q, Ppub)^r))`. -/
def bfEnc (B : BilinGroup p G GT) (Ppub Q : G) (H2 : GT → W) (m : W) (r : ZMod p) : G × W :=
  (r • B.P, m + H2 (r • B.e Q Ppub))

/-- Decryption of `(U, V)` with private key `d`: `V - H₂(e(d, U))`. -/
def bfDec (B : BilinGroup p G GT) (H2 : GT → W) (d : G) (c : G × W) : W :=
  c.2 - H2 (B.e d c.1)

/-! ### BasicPub and its IND-CPA game -/

/-- Queries of a `BasicPub` adversary: a challenge pair `.inl (m₀, m₁)` or an `H₂`-query
`.inr x`. Answers have type `G × W` (a ciphertext, or `(0, H₂ x)`). -/
abbrev PubQ (GT W : Type) := (W × W) ⊕ GT

/-- The IND-CPA oracle of `BasicPub` with public key `(Ppub, Q)`, random oracle `H2`,
encryption coins `r` and bit `b`. State = (challenge issued, list of answered `H₂`-queries).
The first challenge query gets the encryption of `m_b`; later ones get `(0, 0)`. The first
`qH` hash queries are answered `(0, H2 x)` and logged; later ones get `(0, 0)`. -/
def pubO (B : BilinGroup p G GT) (qH : ℕ) (Ppub Q : G) (H2 : GT → W) (r : ZMod p)
    (b : Bool) : Bool × List GT → PubQ GT W → (G × W) × (Bool × List GT)
  | (false, L), .inl mm => (bfEnc B Ppub Q H2 (if b then mm.2 else mm.1) r, (true, L))
  | (true, L), .inl _ => ((0, 0), (true, L))
  | (s, L), .inr x => if L.length < qH then ((0, H2 x), (s, L ++ [x])) else ((0, 0), (s, L))

/-- Output of the `BasicPub` IND-CPA game with bit `b` on coins `(ω, s, Q, r, H₂)`: the
adversary gets `(s • P, Q)`. -/
def pubOut (B : BilinGroup p G GT) (qH : ℕ) (A : OAdv (G × G) (PubQ GT W) (G × W) Bool)
    (b : Bool) (w : A.Ω × ZMod p × G × ZMod p × (GT → W)) : Bool :=
  ((A.comp w.1 (w.2.1 • B.P, w.2.2.1)).run
    (pubO B qH (w.2.1 • B.P) w.2.2.1 w.2.2.2.2 w.2.2.2.1 b) (false, [])).1

/-- IND-CPA advantage against `BasicPub` in the ROM (`H₂ : GT → W` uniform, `Q ∈ G`
uniform, at most `qH` hash queries): `|Pr[A = 1 | b = 0] - Pr[A = 1 | b = 1]|`. -/
noncomputable def advPub [Fintype GT] [DecidableEq GT] [Fintype W] [DecidableEq W]
    (B : BilinGroup p G GT) (qH : ℕ) (A : OAdv (G × G) (PubQ GT W) (G × W) Bool) : ℝ :=
  |prob (fun w => pubOut B qH A false w = true) - prob (fun w => pubOut B qH A true w = true)|

/-- Oracle simulated by the BDH reduction for `BasicPub`: the challenge is `(Z, V)` for a
uniform `V`; hash queries are answered by `h` and logged (budget as in `pubO`). -/
def pubSimO (qH : ℕ) (Z : G) (V : W) (h : GT → W) :
    Bool × List GT → PubQ GT W → (G × W) × (Bool × List GT)
  | (false, L), .inl _ => ((Z, V), (true, L))
  | (true, L), .inl _ => ((0, 0), (true, L))
  | (s, L), .inr x => if L.length < qH then ((0, h x), (s, L ++ [x])) else ((0, 0), (s, L))

/-- **The BDH reduction for `BasicPub`** (BF Lemma 4.3). Coins `(ω, h, V, j)`. On
`(X, Y, Z) = (aP, bP, cP)` it runs `A` with public key `(X, Y)` against `pubSimO` and
outputs the `j`-th logged hash query (`0` if there is none). -/
def pubRed [Fintype GT] [DecidableEq GT] [Fintype W] [Nonempty W] (qH : ℕ) [NeZero qH]
    (A : OAdv (G × G) (PubQ GT W) (G × W) Bool) : Adv (G × G × G) GT where
  Ω := A.Ω × (GT → W) × W × Fin qH
  run w x :=
    (((A.comp w.1 (x.1, x.2.1)).run (pubSimO qH x.2.2 w.2.2.1 w.2.1) (false, [])).2.2[
      w.2.2.2.val]?).getD 0

/-! ### BasicIdent and its IND-ID-CPA game -/

/-- Queries of an IND-ID-CPA adversary: `H₁(id)`, `H₂(x)`, private-key extraction for
`id`, and the challenge `(id*, m₀, m₁)`. All answers have type `G × W`. -/
inductive IBEQ (ID GT W : Type) : Type
  | h1 (id : ID)
  | h2 (x : GT)
  | ext (id : ID)
  | chal (id : ID) (m0 m1 : W)

/-- State of the IND-ID-CPA game: the identities whose keys were extracted, the challenge
identity (if the challenge was issued), and the answered `H₂`-queries. -/
structure IBESt (ID GT : Type) where
  ext : List ID
  ch : Option ID
  log : List GT

variable {ID : Type} [DecidableEq ID]

/-- The IND-ID-CPA oracle of `BasicIdent` with master key `s`, random oracles `H1`, `H2`,
encryption coins `r` and bit `b`.
* `h1 id` returns `(H1 id, 0)`.
* `h2 x`: the first `qH` such queries return `(0, H2 x)` and are logged; later ones `(0, 0)`.
* `ext id` returns the private key `(s • H1 id, 0)` and records `id`, provided fewer than
  `qE` keys were extracted and `id` is not the challenge identity; otherwise `(0, 0)`.
* `chal id m₀ m₁` returns the encryption of `m_b` to `id` and records `id`, provided no
  challenge was issued before and the key of `id` was not extracted; otherwise `(0, 0)`. -/
def ibeO (B : BilinGroup p G GT) (qE qH : ℕ) (s : ZMod p) (H1 : ID → G) (H2 : GT → W)
    (r : ZMod p) (b : Bool) : IBESt ID GT → IBEQ ID GT W → (G × W) × IBESt ID GT
  | st, .h1 id => ((H1 id, 0), st)
  | st, .h2 x =>
    if st.log.length < qH then ((0, H2 x), { st with log := st.log ++ [x] }) else ((0, 0), st)
  | st, .ext id =>
    if st.ext.length < qE ∧ st.ch ≠ some id then
      ((s • H1 id, 0), { st with ext := st.ext ++ [id] })
    else ((0, 0), st)
  | st, .chal id m0 m1 =>
    if st.ch = none ∧ id ∉ st.ext then
      (bfEnc B (s • B.P) (H1 id) H2 (if b then m1 else m0) r, { st with ch := some id })
    else ((0, 0), st)

/-- Output of the IND-ID-CPA game with bit `b` on coins `(ω, s, r, H₁, H₂)`: the adversary
gets `Ppub = s • P`. -/
def ibeOut (B : BilinGroup p G GT) (qE qH : ℕ) (A : OAdv G (IBEQ ID GT W) (G × W) Bool)
    (b : Bool) (w : A.Ω × ZMod p × ZMod p × (ID → G) × (GT → W)) : Bool :=
  ((A.comp w.1 (w.2.1 • B.P)).run (ibeO B qE qH w.2.1 w.2.2.2.1 w.2.2.2.2 w.2.2.1 b)
    ⟨[], none, []⟩).1

/-- IND-ID-CPA advantage against `BasicIdent` in the ROM (`H₁ : ID → G` and `H₂ : GT → W`
uniform; at most `qE` extraction and `qH` `H₂`-queries; `H₁`-queries are unlimited):
`|Pr[A = 1 | b = 0] - Pr[A = 1 | b = 1]|`. -/
noncomputable def advIBE [Fintype ID] [Fintype GT] [DecidableEq GT] [Fintype W]
    [DecidableEq W] (B : BilinGroup p G GT) (qE qH : ℕ)
    (A : OAdv G (IBEQ ID GT W) (G × W) Bool) : ℝ :=
  |prob (fun w => ibeOut B qE qH A false w = true) -
    prob (fun w => ibeOut B qE qH A true w = true)|

/-- Oracle simulated by the BDH reduction for `BasicIdent` on instance
`(X, Y, Z) = (aP, bP, cP)` with coins `c : ID → Fin N`, `ρ : ID → ZMod p`, `h : GT → W`,
`V : W`: `H₁(id) = Y + ρ(id) • P` if `c id = 0` and `ρ(id) • P` otherwise; an extraction
query on `id` with `c id ≠ 0` is answered `ρ(id) • X` (with `c id = 0`: `0`); the challenge
ciphertext is `(Z, V)`; `H₂` is `h`. Budgets and bookkeeping are those of `ibeO`. -/
def ibeSimO (B : BilinGroup p G GT) {N : ℕ} (qE qH : ℕ) (X Y Z : G) (c : ID → Fin N)
    (ρ : ID → ZMod p) (h : GT → W) (V : W) :
    IBESt ID GT → IBEQ ID GT W → (G × W) × IBESt ID GT
  | st, .h1 id => ((if (c id).val = 0 then Y + ρ id • B.P else ρ id • B.P, 0), st)
  | st, .h2 x =>
    if st.log.length < qH then ((0, h x), { st with log := st.log ++ [x] }) else ((0, 0), st)
  | st, .ext id =>
    if st.ext.length < qE ∧ st.ch ≠ some id then
      ((if (c id).val = 0 then 0 else ρ id • X, 0), { st with ext := st.ext ++ [id] })
    else ((0, 0), st)
  | st, .chal id _ _ =>
    if st.ch = none ∧ id ∉ st.ext then ((Z, V), { st with ch := some id }) else ((0, 0), st)

/-- **The BDH reduction for `BasicIdent`** (BF Theorem 4.1; bias `1 / N`). Coins
`(ω, c, ρ, h, V, j)`. On `(X, Y, Z) = (aP, bP, cP)` it runs `A` with `Ppub = X` against
`ibeSimO`. If a challenge on `id*` was issued it outputs `x_j - ρ(id*) • e(X, Z)`, where
`x_j` is the `j`-th logged `H₂`-query (`0` if there is none); otherwise it outputs `0`. -/
def ibeRed [Fintype ID] [Fintype GT] [DecidableEq GT] [Fintype W] [Nonempty W]
    (B : BilinGroup p G GT) (N : ℕ) [NeZero N] (qE qH : ℕ) [NeZero qH]
    (A : OAdv G (IBEQ ID GT W) (G × W) Bool) : Adv (G × G × G) GT where
  Ω := A.Ω × (ID → Fin N) × (ID → ZMod p) × (GT → W) × W × Fin qH
  run w x :=
    let out := (A.comp w.1 x.1).run
      (ibeSimO B qE qH x.1 x.2.1 x.2.2 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2.1) ⟨[], none, []⟩
    match out.2.ch with
    | some id => (out.2.log[w.2.2.2.2.2.val]?).getD 0 - w.2.2.1 id • B.e x.1 x.2.2
    | none => 0

end BF

end CityPairing


