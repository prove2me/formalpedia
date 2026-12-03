-- Prove2me | Definitions.hex_a2.hex_e4.Def_CityCS
-- name    : CityCS
-- status  : Definition
-- author  : @axhoover
-- created : 2026-12-02T20:30:07.277268+00:00
-- url     : https://prove2.me/theorems/a2e4130e-e627-5fa7-befb-37790a5bc618
-- title:
--   Cramer–Shoup: DDH, TCR and IND-CCA2
-- statement:
--   Uniform probability on finite types; adaptive oracle computations `OComp`; exponents `Zq G = ZMod |G|` with `pw x a = x^a.val`; DDH advantage with respect to `g`; target collision resistance of a keyed hash; public-key encryption with an IND-CCA2 game (single left-or-right challenge, challenger-enforced decryption budget, challenge decryption refused); the Cramer–Shoup scheme `CS g HK H`; and the fixed reductions `csDDH` and `csTCR`.
-- source:
--   Cramer, Shoup, A Practical Public Key Cryptosystem Provably Secure against Adaptive Chosen Ciphertext Attack, CRYPTO 1998, https://eprint.iacr.org/1998/006

import Mathlib

/-!
# The Cramer–Shoup cryptosystem (Cramer–Shoup 1998)

* A finite commutative group `G` with a fixed element `g`; exponents live in
  `Zq G = ZMod (Fintype.card G)` and `pw x a = x ^ a.val`. The security theorem assumes that
  `|G|` is prime and `g ≠ 1`.
* DDH with respect to `g`, target collision resistance (TCR) of a keyed hash
  `H : HK → G × G × G → Zq G`, public-key encryption and its IND-CCA2 game.
* The Cramer–Shoup scheme `CS g HK H` and two fixed reductions `csDDH`, `csTCR`, defined
  before any adversary.

All randomness is uniform over finite types; adversaries are adaptive oracle computations
with finite coin sets.
-/

namespace CityCS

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

/-- Run a computation against a stateful oracle `O`; returns the result and final state. -/
def OComp.run {Q R α S : Type} (O : S → Q → R × S) : OComp Q R α → S → α × S
  | .ret a, s => (a, s)
  | .query q k, s => OComp.run O (k (O s q).1) (O s q).2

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

/-! ## Decisional Diffie–Hellman -/

/-- A DDH distinguisher: on `(g^w, g^r, Z)` it outputs a bit. -/
structure DDHAdv (G : Type) where
  Ω : Type
  [fintypeΩ : Fintype Ω]
  run : Ω → G → G → G → Bool

attribute [instance] DDHAdv.fintypeΩ

/-- DDH advantage with respect to `g`: `Z = g^(w r)` versus `Z = g^t`, with `w, r, t`
uniform in `Zq G`. -/
noncomputable def advDDH (g : G) (B : DDHAdv G) : ℝ :=
  |prob (fun p : B.Ω × Zq G × Zq G × Zq G =>
      B.run p.1 (pw g p.2.1) (pw g p.2.2.1) (pw g (p.2.1 * p.2.2.1)) = true) -
    prob (fun p : B.Ω × Zq G × Zq G × Zq G =>
      B.run p.1 (pw g p.2.1) (pw g p.2.2.1) (pw g p.2.2.2) = true)|

/-! ## Target collision resistance -/

/-- A TCR adversary commits to a target from its coins, then receives the hash key and
outputs a candidate collision (or nothing). -/
structure TCRAdv (D HK : Type) where
  Ω : Type
  [fintypeΩ : Fintype Ω]
  target : Ω → D
  find : Ω → HK → Option D

attribute [instance] TCRAdv.fintypeΩ

/-- The TCR adversary finds `x ≠ target` with `H k x = H k target`. -/
def tcrWins {D HK R : Type} [DecidableEq D] (H : HK → D → R) (T : TCRAdv D HK)
    (p : T.Ω × HK) : Prop :=
  match T.find p.1 p.2 with
  | none => False
  | some x => x ≠ T.target p.1 ∧ H p.2 x = H p.2 (T.target p.1)

/-- TCR advantage over a uniform hash key. -/
noncomputable def advTCR {D HK R : Type} [DecidableEq D] [Fintype HK] (H : HK → D → R)
    (T : TCRAdv D HK) : ℝ :=
  prob (tcrWins H T)

/-! ## Public-key encryption and IND-CCA2 -/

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
def ccaOut (E : PKE) (qD : ℕ) (A : OAdv E.PK ((E.M × E.M) ⊕ E.CT) (Option E.CT ⊕ Option E.M) Bool)
    (b : Bool) (w : A.Ω × E.KC × E.RC) : Bool :=
  ((A.comp w.1 (E.keygen w.2.1).1).run
    (ccaO E qD (E.keygen w.2.1).1 (E.keygen w.2.1).2 w.2.2 b) (none, 0)).1

/-- IND-CCA2 advantage: `|Pr[A → 1 | b = 0] - Pr[A → 1 | b = 1]|`. -/
noncomputable def advCCA (E : PKE) (qD : ℕ)
    (A : OAdv E.PK ((E.M × E.M) ⊕ E.CT) (Option E.CT ⊕ Option E.M) Bool) : ℝ :=
  |prob (fun w => ccaOut E qD A false w = true) - prob (fun w => ccaOut E qD A true w = true)|

/-! ## The Cramer–Shoup scheme -/

/-- The Cramer–Shoup check value `u₁^(x₁ + y₁ α) · u₂^(x₂ + y₂ α)`. -/
def csCheck (x1 x2 y1 y2 : Zq G) (α : Zq G) (u1 u2 : G) : G :=
  pw u1 (x1 + y1 * α) * pw u2 (x2 + y2 * α)

/-- Cramer–Shoup with generator `g` and keyed hash `H`. Key coins `(w, (x₁,x₂,y₁,y₂,z), k)`
give `g₂ = g^w`, `pk = (g₂, c, d, h, k)` with `c = g^x₁ g₂^x₂`, `d = g^y₁ g₂^y₂`, `h = g^z`.
A ciphertext is `(u₁, u₂, e, v) = (g^r, g₂^r, h^r m, c^r d^(r α))` with
`α = H k (u₁, u₂, e)`. -/
abbrev CS (g : G) (HK : Type) [Fintype HK] (H : HK → G × G × G → Zq G) : PKE where
  PK := G × G × G × G × HK
  SK := (Zq G × Zq G × Zq G × Zq G × Zq G) × HK
  KC := Zq G × (Zq G × Zq G × Zq G × Zq G × Zq G) × HK
  RC := Zq G
  M := G
  CT := G × G × G × G
  keygen κ :=
    ((pw g κ.1, pw g κ.2.1.1 * pw (pw g κ.1) κ.2.1.2.1,
        pw g κ.2.1.2.2.1 * pw (pw g κ.1) κ.2.1.2.2.2.1, pw g κ.2.1.2.2.2.2, κ.2.2),
      (κ.2.1, κ.2.2))
  enc pk m r :=
    (pw g r, pw pk.1 r, pw pk.2.2.2.1 r * m,
      pw pk.2.1 r * pw pk.2.2.1 (r * H pk.2.2.2.2 (pw g r, pw pk.1 r, pw pk.2.2.2.1 r * m)))
  dec sk ct :=
    if csCheck sk.1.1 sk.1.2.1 sk.1.2.2.1 sk.1.2.2.2.1 (H sk.2 (ct.1, ct.2.1, ct.2.2.1))
        ct.1 ct.2.1 = ct.2.2.2
    then some (ct.2.2.1 * (pw ct.1 sk.1.2.2.2.2)⁻¹) else none

/-! ## Reductions -/

/-- Shorthand for the CCA query and answer types of `CS`. -/
abbrev CSQ (G : Type) := (G × G) ⊕ (G × G × G × G)
abbrev CSR (G : Type) := Option (G × G × G × G) ⊕ Option G

/-- The oracle simulated by the DDH reduction on input `(g₂, u₁, u₂)`. Secret exponents
`x = (x₁,x₂,y₁,y₂)`, `z₁, z₂`; the challenge is `(u₁, u₂, u₁^z₁ u₂^z₂ m_b, csCheck … u₁ u₂)`
and decryption uses `e · (a₁^z₁ a₂^z₂)⁻¹`. -/
def ddhO (HK : Type) (H : HK → G × G × G → Zq G) (qD : ℕ) (k : HK)
    (x : Zq G × Zq G × Zq G × Zq G) (z1 z2 : Zq G) (u1 u2 : G) (b : Bool) :
    Option (G × G × G × G) × ℕ → CSQ G → CSR G × (Option (G × G × G × G) × ℕ)
  | (none, v), .inl mm =>
    let e := pw u1 z1 * pw u2 z2 * (if b then mm.2 else mm.1)
    let ct := (u1, u2, e, csCheck x.1 x.2.1 x.2.2.1 x.2.2.2 (H k (u1, u2, e)) u1 u2)
    (.inl (some ct), (some ct, v))
  | (some c, v), .inl _ => (.inl none, (some c, v))
  | (ch, v), .inr c =>
    if v < qD then
      (.inr (if ch = some c then none else
        if csCheck x.1 x.2.1 x.2.2.1 x.2.2.2 (H k (c.1, c.2.1, c.2.2.1)) c.1 c.2.1 = c.2.2.2
        then some (c.2.2.1 * (pw c.1 z1 * pw c.2.1 z2)⁻¹) else none), (ch, v + 1))
    else (.inr none, (ch, v))

/-- Output of `A` in the DDH reduction's simulation, with coins `ρ = (ω, x, z₁, z₂, k)`,
bit `b` and input `(g₂, u₁, u₂)`: `A` gets
`pk = (g₂, g^x₁ g₂^x₂, g^y₁ g₂^y₂, g^z₁ g₂^z₂, k)` and the oracle `ddhO`. -/
def ddhSimOut (g : G) (HK : Type) [Fintype HK] (H : HK → G × G × G → Zq G) (qD : ℕ)
    (A : OAdv (CS g HK H).PK (CSQ G) (CSR G) Bool)
    (ρ : A.Ω × (Zq G × Zq G × Zq G × Zq G) × Zq G × Zq G × HK) (b : Bool) (g2 u1 u2 : G) :
    Bool :=
  ((A.comp ρ.1 (g2, pw g ρ.2.1.1 * pw g2 ρ.2.1.2.1, pw g ρ.2.1.2.2.1 * pw g2 ρ.2.1.2.2.2,
      pw g ρ.2.2.1 * pw g2 ρ.2.2.2.1, ρ.2.2.2.2)).run
    (ddhO HK H qD ρ.2.2.2.2 ρ.2.1 ρ.2.2.1 ρ.2.2.2.1 u1 u2 b) (none, 0)).1

/-- **DDH reduction.** Coins `(b, ρ)`. On `(g₂, u₁, u₂)` it runs the simulation
`ddhSimOut` with bit `b` and outputs `1` iff `A` guesses `b`. -/
def csDDH (g : G) (HK : Type) [Fintype HK] (H : HK → G × G × G → Zq G) (qD : ℕ)
    (A : OAdv (CS g HK H).PK (CSQ G) (CSR G) Bool) : DDHAdv G where
  Ω := Bool × (A.Ω × (Zq G × Zq G × Zq G × Zq G) × Zq G × Zq G × HK)
  run p g2 u1 u2 := decide (ddhSimOut g HK H qD A p.2 p.1 g2 u1 u2 = p.1)

/-- The oracle simulated by the TCR reduction. It knows `w` (so it can test
`a₂ = a₁^w`), answers only such ciphertexts (decrypting with `h = g^θ`), uses the
challenge `(u₁*, u₂*, e*)` fixed in advance, and records the first decryption query whose
triple differs from the target but has the same hash. -/
def tcrO (HK : Type) (H : HK → G × G × G → Zq G) (qD : ℕ) (k : HK) (w : Zq G)
    (x : Zq G × Zq G × Zq G × Zq G) (θ : Zq G) (tg : G × G × G) :
    (Option (G × G × G × G) × ℕ) × Option (G × G × G) → CSQ G →
      CSR G × ((Option (G × G × G × G) × ℕ) × Option (G × G × G))
  | ((none, v), f), .inl _ =>
    let ct := (tg.1, tg.2.1, tg.2.2,
      csCheck x.1 x.2.1 x.2.2.1 x.2.2.2 (H k tg) tg.1 tg.2.1)
    (.inl (some ct), ((some ct, v), f))
  | ((some c, v), f), .inl _ => (.inl none, ((some c, v), f))
  | ((ch, v), f), .inr c =>
    if v < qD then
      if ch = some c then (.inr none, ((ch, v + 1), f)) else
        (.inr (if c.2.1 = pw c.1 w ∧
              csCheck x.1 x.2.1 x.2.2.1 x.2.2.2 (H k (c.1, c.2.1, c.2.2.1)) c.1 c.2.1 = c.2.2.2
            then some (c.2.2.1 * (pw c.1 θ)⁻¹) else none),
          ((ch, v + 1),
            f.orElse (fun _ => if (c.1, c.2.1, c.2.2.1) ≠ tg ∧
              H k (c.1, c.2.1, c.2.2.1) = H k tg then some (c.1, c.2.1, c.2.2.1) else none)))
    else (.inr none, ((ch, v), f))

/-- **TCR reduction.** Coins `(ω, w, x, r, t, θ, ε)`; target `(g^r, g^t, g^ε)`. Given the
hash key `k` it publishes `pk = (g^w, g^x₁ (g^w)^x₂, g^y₁ (g^w)^y₂, g^θ, k)`, runs `A`
against `tcrO`, and outputs the recorded collision. -/
def csTCR (g : G) (HK : Type) [Fintype HK] (H : HK → G × G × G → Zq G) (qD : ℕ)
    (A : OAdv (CS g HK H).PK (CSQ G) (CSR G) Bool) : TCRAdv (G × G × G) HK where
  Ω := A.Ω × Zq G × (Zq G × Zq G × Zq G × Zq G) × Zq G × Zq G × Zq G × Zq G
  target p := (pw g p.2.2.2.1, pw g p.2.2.2.2.1, pw g p.2.2.2.2.2.2)
  find p k :=
    let w := p.2.1
    let x := p.2.2.1
    let θ := p.2.2.2.2.2.1
    let pk : (CS g HK H).PK :=
      (pw g w, pw g x.1 * pw (pw g w) x.2.1, pw g x.2.2.1 * pw (pw g w) x.2.2.2, pw g θ, k)
    ((A.comp p.1 pk).run
      (tcrO HK H qD k w x θ (pw g p.2.2.2.1, pw g p.2.2.2.2.1, pw g p.2.2.2.2.2.2))
      ((none, 0), none)).2.2

end CityCS


