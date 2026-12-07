-- Prove2me | Definitions.hex_9c.hex_9a.Def_CityElGamal
-- name    : CityElGamal
-- status  : Definition
-- author  : @axhoover
-- created : 2026-12-06T16:40:42.174405+00:00
-- url     : https://prove2.me/theorems/9c9a5c1a-d1f2-5180-850e-eaeaa7488a37
-- title:
--   ElGamal, hashed ElGamal and KEM/DEM hybrid encryption
-- statement:
--   Shared model for the ElGamal / hybrid encryption bundle (namespace `CityElGamal`).
--
--   * **Groups.** $G$ is a finite commutative group with a fixed element $g$; exponents live in $\mathbb{Z}_q = \mathbb{Z}/|G|$, and $x^a := x^{a.\mathrm{val}}$. Probabilities are uniform over finite coin types (`prob`, which is $0$ on an empty type).
--   * **Problems.** DDH (`advDDH`: $(g^x,g^y,g^{xy})$ vs $(g^x,g^y,g^t)$), CDH (`advCDH`), ElGamal one-wayness (`advOW`: recover a uniform $m\in G$ from $(g^x,(g^r, g^{xr}m))$), and the DDH rerandomization map `ddhRerand` $(X,Y,Z;u,v,w)\mapsto(X^wg^u,\;Yg^v,\;Z^wX^{wv}Y^ug^{uv})$.
--   * **PKE.** A scheme `PKE` (key coins, encryption coins, decryption returning `Option`), the two-stage IND-CPA game (`advCPA` $=|\Pr[A\to1\mid b=0]-\Pr[A\to1\mid b=1]|$) and the IND-CCA2 game (`advCCA`, adaptive oracle adversary, one challenge, at most $q_D$ decryption queries, the challenge itself is refused).
--   * **ElGamal** `EG g`: $sk=x$, $pk=g^x$, $\mathrm{Enc}(pk,m;r)=(g^r, pk^r m)$, $\mathrm{Dec}(x,(c_1,c_2))=c_2 c_1^{-x}$.
--   * **Hashed ElGamal in the ROM**: messages in a finite additive group $M$, random oracle $h:G\to M$ a uniform function, challenge $(g^r, h(pk^r)+m_b)$, at most $q_H$ answered hash queries (`advHEG`).
--   * **KEM/DEM**: a KEM with IND-CCA game (`advKEM`: real vs. uniform key, decapsulation oracle refusing $c_0^*$, at most $q_D$ queries), a deterministic DEM with one-time IND-CCA game (`advDEM`; decryption queries allowed before and after the single challenge, the challenge refused), and the hybrid PKE `hyb E D`.
--   * **Fixed reductions**, defined before any adversary is quantified: `egDDH`, `ddhCPA`, `cdhOfOW`, `owOfCDH`, `hegRed` (runs the adversary with a simulated random oracle and outputs a uniformly chosen logged hash query), `kemRed` (one per hybrid challenge bit) and `demRed`, both built from the handler-based simulator `OComp.sim`.
-- source:
--   T. ElGamal, A public key cryptosystem and a signature scheme based on discrete logarithms, IEEE Trans. Inf. Theory 31(4), 1985, https://doi.org/10.1109/TIT.1985.1057074; R. Cramer and V. Shoup, Design and analysis of practical public-key encryption schemes secure against adaptive chosen ciphertext attack, SIAM J. Comput. 33(1), 2003, §7 (hybrid encryption, KEM/DEM composition), https://eprint.iacr.org/2001/108

import Mathlib

/-!
# ElGamal, hashed ElGamal and KEM/DEM hybrid encryption

* A finite commutative group `G` with a fixed element `g`; exponents live in
  `Zq G = ZMod (Fintype.card G)` and `pw x a = x ^ a.val`.
* The DDH, CDH and ElGamal one-wayness (OW) games, all with respect to `g`.
* Public-key encryption (PKE) with the IND-CPA game (two-stage adversary) and the
  IND-CCA2 game (adaptive oracle adversary with at most `qD` decryption queries).
* ElGamal `EG g`, and the fixed reductions `egDDH` (CPA ⇒ DDH), `ddhCPA` (DDH ⇒ CPA),
  `cdhOfOW`, `owOfCDH`.
* The DDH rerandomization map `ddhRerand` (random self-reducibility).
* Hashed ElGamal in the random-oracle model, its IND-CPA game with at most `qH` hash
  queries, and the fixed CDH reduction `hegRed`.
* Key-encapsulation mechanisms (KEM) with IND-CCA security, data-encapsulation mechanisms
  (DEM) with one-time IND-CCA security, the hybrid PKE `hyb`, and the fixed reductions
  `kemRed`, `demRed`.

All randomness is uniform over finite types; adversaries have finite coin sets and are
quantified after the fixed reductions are defined.
-/

namespace CityElGamal

/-- Probability of an event under the uniform distribution on a finite type
(`0` if the type is empty). -/
noncomputable def prob {Ω : Type*} [Fintype Ω] (E : Ω → Prop) : ℝ := by
  classical
  exact ((Finset.univ.filter E).card : ℝ) / (Fintype.card Ω : ℝ)

/-! ## Oracle computations -/

/-- A computation with adaptive access to an oracle with queries `Q` and answers `R`. -/
inductive OComp (Q R α : Type) : Type
  | ret : α → OComp Q R α
  | query : Q → (R → OComp Q R α) → OComp Q R α

/-- Sequential composition. -/
def OComp.bind {Q R α β : Type} : OComp Q R α → (α → OComp Q R β) → OComp Q R β
  | .ret a, f => f a
  | .query q k, f => .query q (fun r => (k r).bind f)

/-- Run a computation against a stateful oracle `O`; returns the result and final state. -/
def OComp.run {Q R α S : Type} (O : S → Q → R × S) : OComp Q R α → S → α × S
  | .ret a, s => (a, s)
  | .query q k, s => OComp.run O (k (O s q).1) (O s q).2

/-- Simulate the oracle of a computation by a stateful handler that may itself query an
outer oracle (used by reductions). -/
def OComp.sim {Q R Q' R' α S : Type} (h : S → Q → OComp Q' R' (R × S)) :
    OComp Q R α → S → OComp Q' R' (α × S)
  | .ret a, s => .ret (a, s)
  | .query q k, s => (h s q).bind (fun rs => OComp.sim h (k rs.1) rs.2)

/-- An oracle adversary with finite coins `Ω` that first receives an input of type `I`. -/
structure OAdv (I Q R α : Type) where
  Ω : Type
  [fintypeΩ : Fintype Ω]
  comp : Ω → I → OComp Q R α

attribute [instance] OAdv.fintypeΩ

/-! ## Groups and exponents -/

instance instNeZeroCard (G : Type) [Fintype G] [Nonempty G] : NeZero (Fintype.card G) :=
  ⟨Fintype.card_ne_zero⟩

/-- Exponents modulo the group order. -/
abbrev Zq (G : Type) [Fintype G] := ZMod (Fintype.card G)

variable {G : Type} [CommGroup G] [Fintype G] [DecidableEq G]

/-- Exponentiation by an element of `Zq G`. -/
def pw (x : G) (a : Zq G) : G := x ^ a.val

/-! ## Diffie–Hellman problems -/

/-- A DDH distinguisher: on `(g^x, g^y, Z)` it outputs a bit. -/
structure DDHAdv (G : Type) where
  Ω : Type
  [fintypeΩ : Fintype Ω]
  run : Ω → G → G → G → Bool

attribute [instance] DDHAdv.fintypeΩ

/-- DDH advantage with respect to `g`: `Z = g^(x y)` versus `Z = g^t`, with `x, y, t`
uniform in `Zq G`. -/
noncomputable def advDDH (g : G) (B : DDHAdv G) : ℝ :=
  |prob (fun p : B.Ω × Zq G × Zq G × Zq G =>
      B.run p.1 (pw g p.2.1) (pw g p.2.2.1) (pw g (p.2.1 * p.2.2.1)) = true) -
    prob (fun p : B.Ω × Zq G × Zq G × Zq G =>
      B.run p.1 (pw g p.2.1) (pw g p.2.2.1) (pw g p.2.2.2) = true)|

/-- A CDH adversary: on `(g^x, g^y)` it outputs a group element. -/
structure CDHAdv (G : Type) where
  Ω : Type
  [fintypeΩ : Fintype Ω]
  run : Ω → G → G → G

attribute [instance] CDHAdv.fintypeΩ

/-- CDH advantage: `Pr[C(g^x, g^y) = g^(x y)]` with `x, y` uniform in `Zq G`. -/
noncomputable def advCDH (g : G) (C : CDHAdv G) : ℝ :=
  prob (fun p : C.Ω × Zq G × Zq G =>
    C.run p.1 (pw g p.2.1) (pw g p.2.2) = pw g (p.2.1 * p.2.2))

/-- The DDH rerandomization map: on `(X, Y, Z)` and coins `(u, v, w)` it outputs
`(X^w g^u, Y g^v, Z^w X^(w v) Y^u g^(u v))`. -/
def ddhRerand (g X Y Z : G) (u v w : Zq G) : G × G × G :=
  (pw X w * pw g u, Y * pw g v, pw Z w * pw X (w * v) * pw Y u * pw g (u * v))

/-! ## Public-key encryption -/

/-- A public-key encryption scheme with key-generation coins `KC` and encryption coins
`RC`. Decryption returns `none` on rejection. -/
structure PKE where
  PK : Type
  SK : Type
  KC : Type
  RC : Type
  M : Type
  CT : Type
  [fintypeKC : Fintype KC]
  [fintypeRC : Fintype RC]
  [decEqCT : DecidableEq CT]
  keygen : KC → PK × SK
  enc : PK → M → RC → CT
  dec : SK → CT → Option M

attribute [instance] PKE.fintypeKC PKE.fintypeRC PKE.decEqCT

/-- A two-stage IND-CPA adversary: from its coins and the public key it chooses two
messages, then guesses a bit from the challenge ciphertext (same coins, so it keeps
state). -/
structure CPAAdv (PK M CT : Type) where
  Ω : Type
  [fintypeΩ : Fintype Ω]
  choose : Ω → PK → M × M
  guess : Ω → PK → CT → Bool

attribute [instance] CPAAdv.fintypeΩ

/-- Output of the IND-CPA game with challenge bit `b` on coins `(ω, key coins, enc coins)`. -/
def cpaOut (E : PKE) (A : CPAAdv E.PK E.M E.CT) (b : Bool) (w : A.Ω × E.KC × E.RC) :
    Bool :=
  A.guess w.1 (E.keygen w.2.1).1
    (E.enc (E.keygen w.2.1).1
      (if b then (A.choose w.1 (E.keygen w.2.1).1).2 else (A.choose w.1 (E.keygen w.2.1).1).1)
      w.2.2)

/-- IND-CPA advantage: `|Pr[A → 1 | b = 0] - Pr[A → 1 | b = 1]|`. -/
noncomputable def advCPA (E : PKE) (A : CPAAdv E.PK E.M E.CT) : ℝ :=
  |prob (fun w => cpaOut E A false w = true) - prob (fun w => cpaOut E A true w = true)|

/-- IND-CCA2 oracle with challenge bit `b`. State = (challenge ciphertext, number of
decryption queries). The first left-or-right query is answered with the challenge
`enc pk m_b r`; later ones with `none`. At most `qD` decryption queries are answered;
decrypting the challenge returns `none`. -/
def ccaO (E : PKE) (qD : ℕ) (pk : E.PK) (sk : E.SK) (r : E.RC) (b : Bool) :
    Option E.CT × ℕ → (E.M × E.M) ⊕ E.CT → (Option E.CT ⊕ Option E.M) × (Option E.CT × ℕ)
  | (none, v), .inl mm =>
    (.inl (some (E.enc pk (if b then mm.2 else mm.1) r)),
      (some (E.enc pk (if b then mm.2 else mm.1) r), v))
  | (some c, v), .inl _ => (.inl none, (some c, v))
  | (ch, v), .inr c =>
    if v < qD then (.inr (if ch = some c then none else E.dec sk c), (ch, v + 1))
    else (.inr none, (ch, v))

/-- Output of the IND-CCA2 game with challenge bit `b`. -/
def ccaOut (E : PKE) (qD : ℕ)
    (A : OAdv E.PK ((E.M × E.M) ⊕ E.CT) (Option E.CT ⊕ Option E.M) Bool)
    (b : Bool) (w : A.Ω × E.KC × E.RC) : Bool :=
  ((A.comp w.1 (E.keygen w.2.1).1).run
    (ccaO E qD (E.keygen w.2.1).1 (E.keygen w.2.1).2 w.2.2 b) (none, 0)).1

/-- IND-CCA2 advantage: `|Pr[A → 1 | b = 0] - Pr[A → 1 | b = 1]|`. -/
noncomputable def advCCA (E : PKE) (qD : ℕ)
    (A : OAdv E.PK ((E.M × E.M) ⊕ E.CT) (Option E.CT ⊕ Option E.M) Bool) : ℝ :=
  |prob (fun w => ccaOut E qD A false w = true) - prob (fun w => ccaOut E qD A true w = true)|

/-! ## ElGamal -/

/-- ElGamal with generator `g`: `sk = x`, `pk = g^x`, `enc pk m r = (g^r, pk^r · m)`,
`dec x (c₁, c₂) = c₂ · (c₁^x)⁻¹`. -/
abbrev EG (g : G) : PKE where
  PK := G
  SK := Zq G
  KC := Zq G
  RC := Zq G
  M := G
  CT := G × G
  keygen x := (pw g x, x)
  enc pk m r := (pw g r, pw pk r * m)
  dec x c := some (c.2 * (pw c.1 x)⁻¹)

/-- **DDH reduction from an ElGamal IND-CPA adversary.** Coins `(b, ω)`. On `(X, Y, Z)`
it gives `A` the public key `X` and the challenge `(Y, Z · m_b)`, and outputs `1` iff
`A` guesses `b`. -/
def egDDH (A : CPAAdv G G (G × G)) : DDHAdv G where
  Ω := Bool × A.Ω
  run p X Y Z :=
    decide (A.guess p.2 X
      (Y, Z * (if p.1 then (A.choose p.2 X).2 else (A.choose p.2 X).1)) = p.1)

/-- **ElGamal IND-CPA adversary from a DDH distinguisher.** Coins `(ω, s)`. It submits
`m₀ = 1`, `m₁ = g^s`, and on the challenge `(c₁, c₂)` outputs `D(pk, c₁, c₂)`. -/
def ddhCPA (g : G) (D : DDHAdv G) : CPAAdv G G (G × G) where
  Ω := D.Ω × Zq G
  choose p _ := (1, pw g p.2)
  guess p X c := D.run p.1 X c.1 c.2

/-- An ElGamal one-wayness adversary: on a public key and a ciphertext it outputs a
message. -/
structure OWAdv (G : Type) where
  Ω : Type
  [fintypeΩ : Fintype Ω]
  run : Ω → G → G × G → G

attribute [instance] OWAdv.fintypeΩ

/-- ElGamal OW advantage: `Pr[I(g^x, (g^r, (g^x)^r · m)) = m]` with `x, r` uniform in
`Zq G` and `m` uniform in `G`. -/
noncomputable def advOW (g : G) (I : OWAdv G) : ℝ :=
  prob (fun p : I.Ω × Zq G × G × Zq G =>
    I.run p.1 (pw g p.2.1) ((EG g).enc (pw g p.2.1) p.2.2.1 p.2.2.2) = p.2.2.1)

/-- **CDH adversary from an ElGamal inverter.** Coins `(ω, s)`. On `(X, Y)` it asks `I`
to decrypt `(Y, g^s)` and outputs `g^s · m⁻¹`. -/
def cdhOfOW (g : G) (I : OWAdv G) : CDHAdv G where
  Ω := I.Ω × Zq G
  run p X Y := pw g p.2 * (I.run p.1 X (Y, pw g p.2))⁻¹

/-- **ElGamal inverter from a CDH adversary.** On `(X, (c₁, c₂))` it outputs
`c₂ · C(X, c₁)⁻¹`. -/
def owOfCDH (C : CDHAdv G) : OWAdv G where
  Ω := C.Ω
  run ω X c := c.2 * (C.run ω X c.1)⁻¹

/-! ## Hashed ElGamal in the random-oracle model -/

section Hashed

variable (M : Type) [AddCommGroup M] [Fintype M] [DecidableEq M]

/-- Queries of a hashed-ElGamal CPA adversary: a challenge pair or a hash query. -/
abbrev HQ (G M : Type) := (M × M) ⊕ G
/-- Answers: the challenge ciphertext (`none` after the first) or a hash value. -/
abbrev HR (G M : Type) := Option (G × M) ⊕ M

/-- The hashed-ElGamal CPA oracle with random oracle `h : G → M`, public key `pk`,
encryption exponent `r` and bit `b`. State = (challenge issued, number of hash queries).
The first challenge query gets `(g^r, h(pk^r) + m_b)`; later ones get `none`. At most
`qH` hash queries are answered with `h`; later ones get `0`. -/
def hegO (g : G) (h : G → M) (qH : ℕ) (pk : G) (r : Zq G) (b : Bool) :
    Bool × ℕ → HQ G M → HR G M × (Bool × ℕ)
  | (false, v), .inl mm =>
    (.inl (some (pw g r, h (pw pk r) + (if b then mm.2 else mm.1))), (true, v))
  | (true, v), .inl _ => (.inl none, (true, v))
  | (s, v), .inr X => if v < qH then (.inr (h X), (s, v + 1)) else (.inr 0, (s, v))

/-- Output of the hashed-ElGamal IND-CPA game with bit `b` on coins
`(ω, x, r, h)`: the random oracle `h` is a uniform function `G → M`. -/
def hegOut (g : G) (qH : ℕ) (A : OAdv G (HQ G M) (HR G M) Bool) (b : Bool)
    (w : A.Ω × Zq G × Zq G × (G → M)) : Bool :=
  ((A.comp w.1 (pw g w.2.1)).run (hegO M g w.2.2.2 qH (pw g w.2.1) w.2.2.1 b) (false, 0)).1

/-- Hashed-ElGamal IND-CPA advantage in the ROM. -/
noncomputable def advHEG (g : G) (qH : ℕ) (A : OAdv G (HQ G M) (HR G M) Bool) : ℝ :=
  |prob (fun w => hegOut M g qH A false w = true) - prob (fun w => hegOut M g qH A true w = true)|

/-- The oracle simulated by the CDH reduction: the challenge is `(Y, c)` for a uniform
`c`, hash queries are answered by `h` (at most `qH`, then `0`) and logged. -/
def hegSimO (h : G → M) (qH : ℕ) (Y : G) (c : M) :
    (Bool × ℕ) × List G → HQ G M → HR G M × ((Bool × ℕ) × List G)
  | ((false, v), L), .inl _ => (.inl (some (Y, c)), ((true, v), L))
  | ((true, v), L), .inl _ => (.inl none, ((true, v), L))
  | ((s, v), L), .inr X =>
    if v < qH then (.inr (h X), ((s, v + 1), L ++ [X])) else (.inr 0, ((s, v), L))

/-- **CDH reduction for hashed ElGamal.** Coins `(ω, h, c, i)`. On `(X, Y)` it runs `A`
with public key `X` against `hegSimO`, and outputs the `i`-th logged hash query (or `1`
if there is none). -/
def hegRed (qH : ℕ) (A : OAdv G (HQ G M) (HR G M) Bool) : CDHAdv G where
  Ω := A.Ω × (G → M) × M × Fin qH
  run p X Y :=
    (((A.comp p.1 X).run (hegSimO M p.2.1 qH Y p.2.2.1) ((false, 0), [])).2.2[p.2.2.2.val]?).getD 1

end Hashed

/-! ## KEM/DEM hybrid encryption -/

/-- A key-encapsulation mechanism. `encap pk r = (c₀, k)`; `decap` returns `none` on
rejection. -/
structure KEM where
  PK : Type
  SK : Type
  KC : Type
  RC : Type
  K : Type
  C0 : Type
  [fintypeKC : Fintype KC]
  [fintypeRC : Fintype RC]
  [fintypeK : Fintype K]
  [decEqC0 : DecidableEq C0]
  keygen : KC → PK × SK
  encap : PK → RC → C0 × K
  decap : SK → C0 → Option K

attribute [instance] KEM.fintypeKC KEM.fintypeRC KEM.fintypeK KEM.decEqC0

/-- Perfect correctness of a KEM. -/
def KEM.Correct (E : KEM) : Prop :=
  ∀ kc rc, E.decap (E.keygen kc).2 (E.encap (E.keygen kc).1 rc).1 =
    some (E.encap (E.keygen kc).1 rc).2

/-- KEM decapsulation oracle: at most `qD` queries are answered; the challenge
encapsulation `c₀*` is answered with `none`. State = number of queries. -/
def kemO (E : KEM) (qD : ℕ) (sk : E.SK) (c0s : E.C0) : ℕ → E.C0 → Option E.K × ℕ
  | v, c => if v < qD then (if c = c0s then none else E.decap sk c, v + 1) else (none, v)

/-- Output of the KEM IND-CCA game with bit `b` on coins `(ω, key coins, encap coins,
random key)`: `A` receives `(pk, c₀*, k)` with `k` the encapsulated key (`b = 0`) or the
independent uniform key (`b = 1`), and has the oracle `kemO`. -/
def kemOut (E : KEM) (qD : ℕ) (A : OAdv (E.PK × E.C0 × E.K) E.C0 (Option E.K) Bool)
    (b : Bool) (w : A.Ω × E.KC × E.RC × E.K) : Bool :=
  ((A.comp w.1 ((E.keygen w.2.1).1, (E.encap (E.keygen w.2.1).1 w.2.2.1).1,
      if b then w.2.2.2 else (E.encap (E.keygen w.2.1).1 w.2.2.1).2)).run
    (kemO E qD (E.keygen w.2.1).2 (E.encap (E.keygen w.2.1).1 w.2.2.1).1) 0).1

/-- KEM IND-CCA advantage. -/
noncomputable def advKEM (E : KEM) (qD : ℕ)
    (A : OAdv (E.PK × E.C0 × E.K) E.C0 (Option E.K) Bool) : ℝ :=
  |prob (fun w => kemOut E qD A false w = true) - prob (fun w => kemOut E qD A true w = true)|

/-- A deterministic data-encapsulation mechanism with key space `K`. -/
structure DEM (K : Type) where
  M : Type
  C1 : Type
  [decEqC1 : DecidableEq C1]
  enc : K → M → C1
  dec : K → C1 → Option M

attribute [instance] DEM.decEqC1

/-- One-time IND-CCA oracle of a DEM with key `k` and bit `b`. State = (challenge, number
of decryption queries). The first left-or-right query gets `enc k m_b`, later ones `none`;
at most `qD` decryption queries are answered (before or after the challenge); decrypting
the challenge gives `none`. -/
def demO {K : Type} (D : DEM K) (qD : ℕ) (k : K) (b : Bool) :
    Option D.C1 × ℕ → (D.M × D.M) ⊕ D.C1 → (Option D.C1 ⊕ Option D.M) × (Option D.C1 × ℕ)
  | (none, v), .inl mm =>
    (.inl (some (D.enc k (if b then mm.2 else mm.1))), (some (D.enc k (if b then mm.2 else mm.1)), v))
  | (some c, v), .inl _ => (.inl none, (some c, v))
  | (ch, v), .inr c =>
    if v < qD then (.inr (if ch = some c then none else D.dec k c), (ch, v + 1))
    else (.inr none, (ch, v))

/-- Output of the DEM one-time IND-CCA game with bit `b` on coins `(ω, k)`, `k` uniform. -/
def demOut {K : Type} (D : DEM K) (qD : ℕ)
    (A : OAdv Unit ((D.M × D.M) ⊕ D.C1) (Option D.C1 ⊕ Option D.M) Bool) (b : Bool)
    (w : A.Ω × K) : Bool :=
  ((A.comp w.1 ()).run (demO D qD w.2 b) (none, 0)).1

/-- DEM one-time IND-CCA advantage. -/
noncomputable def advDEM {K : Type} [Fintype K] (D : DEM K) (qD : ℕ)
    (A : OAdv Unit ((D.M × D.M) ⊕ D.C1) (Option D.C1 ⊕ Option D.M) Bool) : ℝ :=
  |prob (fun w => demOut D qD A false w = true) - prob (fun w => demOut D qD A true w = true)|

/-- The hybrid PKE: `enc pk m r = (c₀, enc_DEM k m)` where `(c₀, k) = encap pk r`;
`dec sk (c₀, c₁) = decap sk c₀ >>= fun k => dec_DEM k c₁`. -/
abbrev hyb (E : KEM) (D : DEM E.K) : PKE where
  PK := E.PK
  SK := E.SK
  KC := E.KC
  RC := E.RC
  M := D.M
  CT := E.C0 × D.C1
  keygen := E.keygen
  enc pk m r := ((E.encap pk r).1, D.enc (E.encap pk r).2 m)
  dec sk c := (E.decap sk c.1).bind (fun k => D.dec k c.2)

/-- Query and answer types of a hybrid-PKE CCA adversary. -/
abbrev HybQ (E : KEM) (D : DEM E.K) := (D.M × D.M) ⊕ (E.C0 × D.C1)
abbrev HybR (E : KEM) (D : DEM E.K) := Option (E.C0 × D.C1) ⊕ Option D.M

/-- Handler of the KEM reduction with challenge encapsulation `c₀*`, key `k` and bit `b`:
the challenge is `(c₀*, enc_DEM k m_b)`; a decryption query `(c₀, c₁)` (other than the
challenge, at most `qD` of them) is answered with `dec_DEM k c₁` if `c₀ = c₀*` and
otherwise by querying the decapsulation oracle on `c₀`. -/
def kemH (E : KEM) (D : DEM E.K) (qD : ℕ) (c0s : E.C0) (k : E.K) (b : Bool) :
    Option (E.C0 × D.C1) × ℕ → HybQ E D →
      OComp E.C0 (Option E.K) (HybR E D × (Option (E.C0 × D.C1) × ℕ))
  | (none, v), .inl mm =>
    .ret (.inl (some (c0s, D.enc k (if b then mm.2 else mm.1))),
      (some (c0s, D.enc k (if b then mm.2 else mm.1)), v))
  | (some c, v), .inl _ => .ret (.inl none, (some c, v))
  | (ch, v), .inr c =>
    if v < qD then
      if ch = some c then .ret (.inr none, (ch, v + 1))
      else if c.1 = c0s then .ret (.inr (D.dec k c.2), (ch, v + 1))
      else .query c.1 (fun ko => .ret (.inr (ko.bind (fun k' => D.dec k' c.2)), (ch, v + 1)))
    else .ret (.inr none, (ch, v))

/-- **KEM reduction** (for a fixed hybrid challenge bit `b`). On `(pk, c₀*, k)` it runs
`A pk`, answering its queries with `kemH`, and outputs `A`'s bit. -/
def kemRed (E : KEM) (D : DEM E.K) (qD : ℕ)
    (A : OAdv E.PK (HybQ E D) (HybR E D) Bool) (b : Bool) :
    OAdv (E.PK × E.C0 × E.K) E.C0 (Option E.K) Bool where
  Ω := A.Ω
  comp ω i :=
    (OComp.sim (kemH E D qD i.2.1 i.2.2 b) (A.comp ω i.1) (none, 0)).bind (fun p => .ret p.1)

/-- Handler of the DEM reduction with secret key `sk` and challenge encapsulation `c₀*`:
the challenge query is forwarded to the DEM oracle and answered with `(c₀*, c₁*)`; a
decryption query `(c₀, c₁)` (other than the challenge, at most `qD` of them) is forwarded
to the DEM oracle if `c₀ = c₀*` and otherwise answered with `sk`. -/
def demH (E : KEM) (D : DEM E.K) (qD : ℕ) (sk : E.SK) (c0s : E.C0) :
    Option (E.C0 × D.C1) × ℕ → HybQ E D →
      OComp ((D.M × D.M) ⊕ D.C1) (Option D.C1 ⊕ Option D.M)
        (HybR E D × (Option (E.C0 × D.C1) × ℕ))
  | (none, v), .inl mm =>
    .query (.inl mm) (fun a =>
      match a with
      | .inl (some c1) => .ret (.inl (some (c0s, c1)), (some (c0s, c1), v))
      | _ => .ret (.inl none, (none, v)))
  | (some c, v), .inl _ => .ret (.inl none, (some c, v))
  | (ch, v), .inr c =>
    if v < qD then
      if ch = some c then .ret (.inr none, (ch, v + 1))
      else if c.1 = c0s then
        .query (.inr c.2) (fun a =>
          .ret (.inr (match a with
            | .inr mo => mo
            | .inl _ => none), (ch, v + 1)))
      else .ret (.inr ((E.decap sk c.1).bind (fun k => D.dec k c.2)), (ch, v + 1))
    else .ret (.inr none, (ch, v))

/-- **DEM reduction.** Coins `(ω, key coins, encap coins)`. It generates `(pk, sk)` and
`c₀*` itself, runs `A pk` answering its queries with `demH`, and outputs `A`'s bit. -/
def demRed (E : KEM) (D : DEM E.K) (qD : ℕ) (A : OAdv E.PK (HybQ E D) (HybR E D) Bool) :
    OAdv Unit ((D.M × D.M) ⊕ D.C1) (Option D.C1 ⊕ Option D.M) Bool where
  Ω := A.Ω × E.KC × E.RC
  comp p _ :=
    (OComp.sim (demH E D qD (E.keygen p.2.1).2 (E.encap (E.keygen p.2.1).1 p.2.2).1)
      (A.comp p.1 (E.keygen p.2.1).1) (none, 0)).bind (fun q => .ret q.1)

end CityElGamal


