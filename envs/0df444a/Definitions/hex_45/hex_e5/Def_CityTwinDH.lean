-- Prove2me | Definitions.hex_45.hex_e5.Def_CityTwinDH
-- name    : CityTwinDH
-- status  : Definition
-- author  : @axhoover
-- created : 2026-12-07T22:40:46.852749+00:00
-- url     : https://prove2.me/theorems/45e5aaba-dd75-54f9-a8e0-5bc4fce86d75
-- title:
--   Twin Diffie–Hellman, the trapdoor test and hashed ElGamal KEM/PKE in the random-oracle model
-- statement:
--   The model shared by every statement of the mission. `prob` is the uniform counting probability over a finite type ($0$ on an empty type). `OComp Q R α` is a free monad of adaptive oracle programs with `run` (against a stateful oracle) and `sim` (a handler that may query an outer oracle); `OAdv` is an oracle adversary with a finite coin type. $G$ is a finite commutative group with a fixed $g$; exponents are `Zq G` $=\mathbb Z/|G|$ and `pw x a` $=x^{a.\mathrm{val}}$. `advCDH` is $\Pr[C(g^x,g^y)=g^{xy}]$. `tdX2`, `tdTest`, `twinP` are the second key, the test and the twin predicate of the trapdoor test (CKS Theorem 2). A DH family `Fam G` has secret keys, a public-key map and a shared-secret map `sh`; `hegFam` ($\mathrm{sh}(x,Y)=Y^x$) and `twinFam` ($\mathrm{sh}((x_1,x_2),Y)=(Y^{x_1},Y^{x_2})$). `advStrong g F qd A` is the probability of computing $\mathrm{sh}(sk,g^y)$ from $(pk,g^y)$ with a decision oracle $(\hat Y,\hat Z)\mapsto[\hat Z=\mathrm{sh}(sk,\hat Y)]$ that answers at most $q_d$ queries. `advKEM` is the IND-CCA advantage of the hashed KEM with key $H(Y,\mathrm{sh}(sk,Y))$, $H$ a uniform function $G\times Z\to K$, with at most $q_h$ hash and $q_d$ decapsulation queries. `SE K` is a deterministic symmetric cipher, `advSE` its one-time IND-CCA advantage; `advPKE` is the IND-CCA advantage of the hybrid scheme $(Y,E_{H(Y,\mathrm{sh}(sk,Y))}(m))$ with one left-or-right challenge. Fixed reductions: `twinRed` (strong twin DH to CDH by the trapdoor test), `cdhOfTwin`, `twinOfCDH`, `kemRed` and `pkeRed` (CCA to the strong problem by oracle patching), `seRed` (CCA to the symmetric cipher).
-- source:
--   D. Cash, E. Kiltz, V. Shoup, The Twin Diffie-Hellman Problem and Applications, EUROCRYPT 2008 / J. Cryptology 2009, https://eprint.iacr.org/2008/067; M. Abdalla, M. Bellare, P. Rogaway, The Oracle Diffie-Hellman Assumptions and an Analysis of DHIES, CT-RSA 2001 (full version: https://cseweb.ucsd.edu/~mihir/papers/dhies.pdf); R. Cramer, V. Shoup, Design and Analysis of Practical Public-Key Encryption Schemes Secure against Adaptive Chosen Ciphertext Attack, SIAM J. Comput. 33(1), 2003, https://eprint.iacr.org/2001/108

import Mathlib

/-!
# The twin Diffie–Hellman problem and CCA-secure hashed ElGamal in the random-oracle model

Source: D. Cash, E. Kiltz, V. Shoup, *The Twin Diffie-Hellman Problem and Applications*
(EUROCRYPT 2008 / J. Cryptology 2009, ePrint 2008/067).

* A finite commutative group `G` with a fixed element `g`; exponents live in
  `Zq G = ZMod (Fintype.card G)` and `pw x a = x ^ a.val`. Theorems that need it assume
  that `Fintype.card G` is prime (and `g ≠ 1`, so `g` generates `G`).
* The CDH game with respect to `g`.
* The trapdoor test of CKS Theorem 2: `tdX2`, `tdTest`, and the twin DH predicate `twinP`.
* *DH families* `Fam G`: a secret-key type `S`, a public-key map `pk`, and a shared-secret
  map `sh : S → G → Z`. `hegFam g` (`sh x Y = Y^x`) gives the strong DH problem and
  hashed ElGamal; `twinFam g` (`sh (x₁, x₂) Y = (Y^x₁, Y^x₂)`) gives the strong twin DH
  problem and twin ElGamal.
* The strong problem of a family: compute `sh sk Y` from `(pk sk, Y)` with a counted
  decision oracle `(Ŷ, Ẑ) ↦ [Ẑ = sh sk Ŷ]`.
* The hashed KEM of a family in the random-oracle model (key `H(Y, sh sk Y)`) with its
  IND-CCA game, and the hybrid PKE obtained with a symmetric cipher, with its IND-CCA
  game. The random oracle is a uniform function `G × Z → K`; hash and
  decapsulation/decryption queries are counted by the game oracle.
* The fixed reductions `twinRed` (strong twin DH ⇒ CDH), `cdhOfTwin`, `twinOfCDH`,
  `kemRed`, `pkeRed` (CCA ⇒ strong problem) and `seRed` (CCA ⇒ symmetric cipher).

All randomness is uniform over finite types; adversaries are oracle programs with finite
coin sets and are quantified after the fixed reductions are defined.
-/

namespace CityTwinDH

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

/-! ## The trapdoor test (CKS Theorem 2) -/

/-- The second public key of the trapdoor test: `X₂ = g^s / X₁^r`. -/
def tdX2 (g X1 : G) (r s : Zq G) : G := pw g s * (pw X1 r)⁻¹

/-- The trapdoor test with trapdoor `(r, s)`: `Ẑ₁^r · Ẑ₂ = Ŷ^s` (CKS equation (2)). -/
def tdTest (r s : Zq G) (Y Z1 Z2 : G) : Bool := decide (pw Z1 r * Z2 = pw Y s)

/-- The twin DH predicate for secret exponents `(x₁, x₂)`: `Ẑ₁ = Ŷ^x₁ ∧ Ẑ₂ = Ŷ^x₂`
(CKS equation (3)). -/
def twinP (x1 x2 : Zq G) (Y Z1 Z2 : G) : Bool := decide (Z1 = pw Y x1 ∧ Z2 = pw Y x2)

/-! ## DH families and their strong problems -/

/-- A DH family: secret keys `S`, public keys `P`, shared secrets `Z` (with a default
element `z0`), the public-key map and the shared-secret map `sh sk Y`. -/
structure Fam (G : Type) where
  S : Type
  P : Type
  Z : Type
  [fintypeS : Fintype S]
  [fintypeZ : Fintype Z]
  [decEqZ : DecidableEq Z]
  z0 : Z
  pk : S → P
  sh : S → G → Z

attribute [instance] Fam.fintypeS Fam.fintypeZ Fam.decEqZ

/-- The (single) DH family: `sk = x`, `pk = g^x`, `sh x Y = Y^x = dh(X, Y)`. -/
abbrev hegFam (g : G) : Fam G where
  S := Zq G
  P := G
  Z := G
  z0 := 1
  pk x := pw g x
  sh x Y := pw Y x

/-- The twin DH family: `sk = (x₁, x₂)`, `pk = (g^x₁, g^x₂)`,
`sh (x₁, x₂) Y = (Y^x₁, Y^x₂) = 2dh(X₁, X₂, Y)`. -/
abbrev twinFam (g : G) : Fam G where
  S := Zq G × Zq G
  P := G × G
  Z := G × G
  z0 := (1, 1)
  pk x := (pw g x.1, pw g x.2)
  sh x Y := (pw Y x.1, pw Y x.2)

/-- An adversary for the strong problem of `F`: on `(pk, Y)`, with a decision oracle
taking `(Ŷ, Ẑ)`, it outputs a shared secret. -/
abbrev StAdv (F : Fam G) := OAdv (F.P × G) (G × F.Z) Bool F.Z

/-- The decision oracle of the strong problem: `(Ŷ, Ẑ) ↦ [Ẑ = sh sk Ŷ]`. At most `qd`
queries are answered; later ones get `false`. State = number of queries. -/
def stO (F : Fam G) (qd : ℕ) (sk : F.S) : ℕ → G × F.Z → Bool × ℕ
  | v, q => if v < qd then (decide (q.2 = F.sh sk q.1), v + 1) else (false, v)

/-- Advantage in the strong problem of `F` with at most `qd` decision queries:
`Pr[A^{O}(pk sk, g^y) = sh sk (g^y)]`, `sk` uniform in `F.S`, `y` uniform in `Zq G`.
For `hegFam g` this is the strong DH advantage, for `twinFam g` the strong twin DH
advantage `Adv2DH` of CKS. -/
noncomputable def advStrong (g : G) (F : Fam G) (qd : ℕ) (A : StAdv F) : ℝ :=
  prob (fun w : A.Ω × F.S × Zq G =>
    ((A.comp w.1 (F.pk w.2.1, pw g w.2.2)).run (stO F qd w.2.1) 0).1 = F.sh w.2.1 (pw g w.2.2))

/-! ## Strong twin DH versus CDH (CKS Theorems 1 and 3) -/

/-- The decision oracle simulated with the trapdoor `(r, s)`: `(Ŷ, (Ẑ₁, Ẑ₂))` is answered
with the trapdoor test (at most `qd` queries, then `false`). -/
def tdO (qd : ℕ) (r s : Zq G) : ℕ → G × (G × G) → Bool × ℕ
  | v, q => if v < qd then (tdTest r s q.1 q.2.1 q.2.2, v + 1) else (false, v)

/-- **The CDH reduction of CKS Theorem 3.** Coins `(ω, r, s)`. On `(X, Y)` it sets
`X₁ = X`, `X₂ = g^s / X^r`, runs `A` on `(X₁, X₂, Y)` answering decision queries with the
trapdoor test, and when `A` outputs `(Z₁, Z₂)` it outputs `Z₁` if `(Y, Z₁, Z₂)` passes the
trapdoor test and `1` ("failure") otherwise. -/
def twinRed (g : G) (qd : ℕ) (A : StAdv (twinFam g)) : CDHAdv G where
  Ω := A.Ω × Zq G × Zq G
  run p X Y :=
    if tdTest p.2.1 p.2.2 Y
        ((A.comp p.1 ((X, tdX2 g X p.2.1 p.2.2), Y)).run (tdO qd p.2.1 p.2.2) 0).1.1
        ((A.comp p.1 ((X, tdX2 g X p.2.1 p.2.2), Y)).run (tdO qd p.2.1 p.2.2) 0).1.2
    then ((A.comp p.1 ((X, tdX2 g X p.2.1 p.2.2), Y)).run (tdO qd p.2.1 p.2.2) 0).1.1
    else 1

/-- **CDH adversary from a twin DH adversary without decision queries.** Coins `(ω, x₂)`.
On `(X, Y)` it runs `A` on `(X, g^x₂, Y)`, answering every decision query with `false`
(as the strong game with `qd = 0` does), and outputs the first component. -/
def cdhOfTwin (g : G) (A : StAdv (twinFam g)) : CDHAdv G where
  Ω := A.Ω × Zq G
  run p X Y :=
    ((A.comp p.1 ((X, pw g p.2), Y)).run (fun (v : ℕ) (_ : G × (G × G)) => (false, v)) 0).1.1

/-- **Strong twin DH adversary from a CDH adversary.** Coins `(ω₁, ω₂)`. On `(X₁, X₂, Y)`
it outputs `(C_{ω₁}(X₁, Y), C_{ω₂}(X₂, Y))` without querying its oracle. -/
def twinOfCDH (g : G) (C : CDHAdv G) : StAdv (twinFam g) where
  Ω := C.Ω × C.Ω
  comp p i := .ret (C.run p.1 i.1.1 i.2, C.run p.2 i.1.2 i.2)

/-! ## The hashed KEM of a family in the random-oracle model -/

section KEM

variable (F : Fam G) (K : Type) [Fintype K]

/-- Queries of a KEM adversary: a hash query `(Ŷ, Ẑ)` or a decapsulation query `Ŷ`. -/
abbrev KQ (F : Fam G) := (G × F.Z) ⊕ G

/-- The KEM oracle with random oracle `H`, secret key `sk` and challenge encapsulation
`Y`. State = (number of hash queries, number of decapsulation queries). At most `qh` hash
queries are answered with `H`; at most `qd` decapsulation queries `Ŷ` are answered, with
`H(Ŷ, sh sk Ŷ)` if `Ŷ ≠ Y` and with `none` if `Ŷ = Y`; all other queries get `none`. -/
def kemO (H : G × F.Z → K) (qh qd : ℕ) (sk : F.S) (Y : G) :
    ℕ × ℕ → KQ F → Option K × (ℕ × ℕ)
  | (u, v), .inl q => if u < qh then (some (H q), (u + 1, v)) else (none, (u, v))
  | (u, v), .inr Yh =>
    if v < qd then (if Yh = Y then none else some (H (Yh, F.sh sk Yh)), (u, v + 1))
    else (none, (u, v))

/-- Output of the KEM IND-CCA game with bit `b` on coins `(ω, sk, y, H, k)`: the random
oracle `H` is a uniform function `G × Z → K`; `A` receives `(pk, Y, k*)` with `Y = g^y` and
`k* = H(Y, sh sk Y)` (`b = 0`) or `k* = k` independent and uniform (`b = 1`). -/
def kemOut (g : G) (qh qd : ℕ) (A : OAdv (F.P × G × K) (KQ F) (Option K) Bool) (b : Bool)
    (w : A.Ω × F.S × Zq G × (G × F.Z → K) × K) : Bool :=
  ((A.comp w.1 (F.pk w.2.1, pw g w.2.2.1,
      if b then w.2.2.2.2 else w.2.2.2.1 (pw g w.2.2.1, F.sh w.2.1 (pw g w.2.2.1)))).run
    (kemO F K w.2.2.2.1 qh qd w.2.1 (pw g w.2.2.1)) (0, 0)).1

/-- KEM IND-CCA advantage in the ROM: `|Pr[A → 1 | b = 0] - Pr[A → 1 | b = 1]|`. -/
noncomputable def advKEM (g : G) (qh qd : ℕ)
    (A : OAdv (F.P × G × K) (KQ F) (Option K) Bool) : ℝ :=
  |prob (fun w => kemOut F K g qh qd A false w = true) -
    prob (fun w => kemOut F K g qh qd A true w = true)|

/-- Handler of the KEM reduction with coins `h : G × Z → K`, `h' : G → K` and challenge
encapsulation `Y`. State = ((hash count, decap count), found secret). A hash query
`(Ŷ, Ẑ)` (at most `qh`) is sent to the decision oracle; if it is good the answer is
`h' Ŷ`, otherwise `h (Ŷ, Ẑ)`; a good query with `Ŷ = Y` is recorded. A decapsulation query
`Ŷ ≠ Y` (at most `qd`) is answered with `h' Ŷ`. -/
def kemH (qh qd : ℕ) (h : G × F.Z → K) (h' : G → K) (Y : G) :
    (ℕ × ℕ) × Option F.Z → KQ F →
      OComp (G × F.Z) Bool (Option K × ((ℕ × ℕ) × Option F.Z))
  | ((u, v), f), .inl q =>
    if u < qh then
      .query q (fun good =>
        .ret (some (if good then h' q.1 else h q),
          ((u + 1, v), if good && decide (q.1 = Y) then some q.2 else f)))
    else .ret (none, ((u, v), f))
  | ((u, v), f), .inr Yh =>
    if v < qd then .ret (if Yh = Y then none else some (h' Yh), ((u, v + 1), f))
    else .ret (none, ((u, v), f))

/-- **Strong-problem reduction for the hashed KEM** (oracle patching). Coins
`(ω, h, h', k)`. On `(pk, Y)` it runs `A` on `(pk, Y, k)`, answering its queries with
`kemH`, and outputs the last recorded good `Ẑ` with `Ŷ = Y` (or `z0`). It makes at most
`qh` decision queries. -/
def kemRed (qh qd : ℕ) (A : OAdv (F.P × G × K) (KQ F) (Option K) Bool) : StAdv F where
  Ω := A.Ω × (G × F.Z → K) × (G → K) × K
  comp p i :=
    (OComp.sim (kemH F K qh qd p.2.1 p.2.2.1 i.2) (A.comp p.1 (i.1, i.2, p.2.2.2))
      ((0, 0), none)).bind (fun r => .ret (r.2.2.getD F.z0))

end KEM

/-! ## Symmetric encryption and the hybrid PKE -/

/-- A deterministic symmetric cipher with key space `K`; `dec` returns `none` on
rejection. -/
structure SE (K : Type) where
  M : Type
  C : Type
  [decEqC : DecidableEq C]
  enc : K → M → C
  dec : K → C → Option M

attribute [instance] SE.decEqC

/-- One-time IND-CCA oracle of a symmetric cipher with key `k` and bit `b`. State =
(challenge, number of decryption queries). The first left-or-right query gets
`enc k m_b`, later ones `none`; at most `qd` decryption queries are answered (before or
after the challenge); decrypting the challenge gives `none`. -/
def seO {K : Type} (D : SE K) (qd : ℕ) (k : K) (b : Bool) :
    Option D.C × ℕ → (D.M × D.M) ⊕ D.C → (Option D.C ⊕ Option D.M) × (Option D.C × ℕ)
  | (none, v), .inl mm =>
    (.inl (some (D.enc k (if b then mm.2 else mm.1))),
      (some (D.enc k (if b then mm.2 else mm.1)), v))
  | (some c, v), .inl _ => (.inl none, (some c, v))
  | (ch, v), .inr c =>
    if v < qd then (.inr (if ch = some c then none else D.dec k c), (ch, v + 1))
    else (.inr none, (ch, v))

/-- A CCA adversary against a symmetric cipher. -/
abbrev SEAdv {K : Type} (D : SE K) :=
  OAdv Unit ((D.M × D.M) ⊕ D.C) (Option D.C ⊕ Option D.M) Bool

/-- Output of the one-time IND-CCA game with bit `b` on coins `(ω, k)`, `k` uniform. -/
def seOut {K : Type} (D : SE K) (qd : ℕ) (A : SEAdv D) (b : Bool) (w : A.Ω × K) : Bool :=
  ((A.comp w.1 ()).run (seO D qd w.2 b) (none, 0)).1

/-- One-time IND-CCA advantage of a symmetric cipher. -/
noncomputable def advSE {K : Type} [Fintype K] (D : SE K) (qd : ℕ) (A : SEAdv D) : ℝ :=
  |prob (fun w => seOut D qd A false w = true) - prob (fun w => seOut D qd A true w = true)|

section PKE

variable (F : Fam G) {K : Type} [Fintype K] (D : SE K)

/-- Queries of a CCA adversary against the hybrid PKE: a challenge pair `(m₀, m₁)`, a hash
query `(Ŷ, Ẑ)`, or a decryption query `(Ŷ, ĉ)`. -/
abbrev PQ (F : Fam G) {K : Type} (D : SE K) := (D.M × D.M) ⊕ (G × F.Z) ⊕ (G × D.C)
/-- Answers: the challenge ciphertext, a hash value, or a plaintext (`none` = refused). -/
abbrev PR (G : Type) {K : Type} (D : SE K) := Option (G × D.C) ⊕ Option K ⊕ Option D.M

/-- The IND-CCA oracle of the hybrid PKE `enc pk m = (Y, E_k(m))`, `Y = g^y`,
`k = H(Y, sh sk Y)`, with random oracle `H`, secret key `sk`, challenge randomness `Y` and
bit `b`. State = (challenge symmetric ciphertext, hash count, decryption count). The first
challenge query gets `(Y, E_{H(Y, sh sk Y)}(m_b))`, later ones `none`. At most `qh` hash
queries are answered. At most `qd` decryption queries `(Ŷ, ĉ)` are answered, with
`D_{H(Ŷ, sh sk Ŷ)}(ĉ)`, except that the challenge ciphertext itself gets `none`. -/
def pkeO (H : G × F.Z → K) (qh qd : ℕ) (sk : F.S) (Y : G) (b : Bool) :
    Option D.C × ℕ × ℕ → PQ F D → PR G D × (Option D.C × ℕ × ℕ)
  | (none, u, v), .inl mm =>
    (.inl (some (Y, D.enc (H (Y, F.sh sk Y)) (if b then mm.2 else mm.1))),
      (some (D.enc (H (Y, F.sh sk Y)) (if b then mm.2 else mm.1)), u, v))
  | (some c, u, v), .inl _ => (.inl none, (some c, u, v))
  | (ch, u, v), .inr (.inl q) =>
    if u < qh then (.inr (.inl (some (H q))), (ch, u + 1, v))
    else (.inr (.inl none), (ch, u, v))
  | (ch, u, v), .inr (.inr c) =>
    if v < qd then
      (.inr (.inr (if ch = some c.2 ∧ c.1 = Y then none
        else D.dec (H (c.1, F.sh sk c.1)) c.2)), (ch, u, v + 1))
    else (.inr (.inr none), (ch, u, v))

/-- Output of the PKE IND-CCA game with bit `b` on coins `(ω, sk, y, H)`; `A` receives
the public key. -/
def pkeOut (g : G) (qh qd : ℕ) (A : OAdv F.P (PQ F D) (PR G D) Bool) (b : Bool)
    (w : A.Ω × F.S × Zq G × (G × F.Z → K)) : Bool :=
  ((A.comp w.1 (F.pk w.2.1)).run
    (pkeO F D w.2.2.2 qh qd w.2.1 (pw g w.2.2.1) b) (none, 0, 0)).1

/-- PKE IND-CCA advantage in the ROM: `|Pr[A → 1 | b = 0] - Pr[A → 1 | b = 1]|` (twice
the advantage `|Pr[b̂ = b] - 1/2|` used by CKS). -/
noncomputable def advPKE (g : G) (qh qd : ℕ) (A : OAdv F.P (PQ F D) (PR G D) Bool) : ℝ :=
  |prob (fun w => pkeOut F D g qh qd A false w = true) -
    prob (fun w => pkeOut F D g qh qd A true w = true)|

/-- Handler of the strong-problem reduction for the PKE, with coins `b`, `h`, `h'`, `k`
and challenge randomness `Y`. State = ((challenge, hash count, decryption count), found
secret). The challenge is `(Y, E_k(m_b))`. Hash queries are handled as in `kemH`. A
decryption query `(Ŷ, ĉ)` other than the challenge is answered with `D_k(ĉ)` if `Ŷ = Y`
and with `D_{h' Ŷ}(ĉ)` otherwise. -/
def pkeH (qh qd : ℕ) (b : Bool) (h : G × F.Z → K) (h' : G → K) (k : K) (Y : G) :
    (Option D.C × ℕ × ℕ) × Option F.Z → PQ F D →
      OComp (G × F.Z) Bool (PR G D × ((Option D.C × ℕ × ℕ) × Option F.Z))
  | ((none, u, v), f), .inl mm =>
    .ret (.inl (some (Y, D.enc k (if b then mm.2 else mm.1))),
      ((some (D.enc k (if b then mm.2 else mm.1)), u, v), f))
  | ((some c, u, v), f), .inl _ => .ret (.inl none, ((some c, u, v), f))
  | ((ch, u, v), f), .inr (.inl q) =>
    if u < qh then
      .query q (fun good =>
        .ret (.inr (.inl (some (if good then h' q.1 else h q))),
          ((ch, u + 1, v), if good && decide (q.1 = Y) then some q.2 else f)))
    else .ret (.inr (.inl none), ((ch, u, v), f))
  | ((ch, u, v), f), .inr (.inr c) =>
    if v < qd then
      .ret (.inr (.inr (if ch = some c.2 ∧ c.1 = Y then none
        else D.dec (if c.1 = Y then k else h' c.1) c.2)), ((ch, u, v + 1), f))
    else .ret (.inr (.inr none), ((ch, u, v), f))

/-- **Strong-problem reduction for the hybrid PKE.** Coins `(ω, b, h, h', k)`. On
`(pk, Y)` it runs `A pk`, answering its queries with `pkeH`, and outputs the last recorded
good `Ẑ` with `Ŷ = Y` (or `z0`). It makes at most `qh` decision queries. -/
def pkeRed (qh qd : ℕ) (A : OAdv F.P (PQ F D) (PR G D) Bool) : StAdv F where
  Ω := A.Ω × Bool × (G × F.Z → K) × (G → K) × K
  comp p i :=
    (OComp.sim (pkeH F D qh qd p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 i.2) (A.comp p.1 i.1)
      ((none, 0, 0), none)).bind (fun r => .ret (r.2.2.getD F.z0))

/-- Handler of the symmetric-cipher reduction with secret key `sk`, random oracle `H` and
challenge randomness `Y`. The challenge query is forwarded to the cipher's oracle and
answered with `(Y, c*)`. Hash queries are answered with `H`. A decryption query `(Ŷ, ĉ)`
other than the challenge is forwarded to the cipher's decryption oracle if `Ŷ = Y` and
answered with `D_{H(Ŷ, sh sk Ŷ)}(ĉ)` otherwise. -/
def seH (qh qd : ℕ) (sk : F.S) (H : G × F.Z → K) (Y : G) :
    Option D.C × ℕ × ℕ → PQ F D →
      OComp ((D.M × D.M) ⊕ D.C) (Option D.C ⊕ Option D.M) (PR G D × (Option D.C × ℕ × ℕ))
  | (none, u, v), .inl mm =>
    .query (.inl mm) (fun a =>
      match a with
      | .inl (some c) => .ret (.inl (some (Y, c)), (some c, u, v))
      | _ => .ret (.inl none, (none, u, v)))
  | (some c, u, v), .inl _ => .ret (.inl none, (some c, u, v))
  | (ch, u, v), .inr (.inl q) =>
    if u < qh then .ret (.inr (.inl (some (H q))), (ch, u + 1, v))
    else .ret (.inr (.inl none), (ch, u, v))
  | (ch, u, v), .inr (.inr c) =>
    if v < qd then
      if ch = some c.2 ∧ c.1 = Y then .ret (.inr (.inr none), (ch, u, v + 1))
      else if c.1 = Y then
        .query (.inr c.2) (fun a =>
          .ret (.inr (.inr (match a with
            | .inr mo => mo
            | .inl _ => none)), (ch, u, v + 1)))
      else .ret (.inr (.inr (D.dec (H (c.1, F.sh sk c.1)) c.2)), (ch, u, v + 1))
    else .ret (.inr (.inr none), (ch, u, v))

/-- **Symmetric-cipher reduction for the hybrid PKE.** Coins `(ω, sk, y, H)`. It generates
the key pair, `Y = g^y` and the random oracle itself, runs `A pk` answering its queries
with `seH`, and outputs `A`'s bit. It makes at most `qd` decryption queries. -/
def seRed (g : G) (qh qd : ℕ) (A : OAdv F.P (PQ F D) (PR G D) Bool) : SEAdv D where
  Ω := A.Ω × F.S × Zq G × (G × F.Z → K)
  comp p _ :=
    (OComp.sim (seH F D qh qd p.2.1 p.2.2.2 (pw g p.2.2.1)) (A.comp p.1 (F.pk p.2.1))
      (none, 0, 0)).bind (fun r => .ret r.1)

end PKE

end CityTwinDH


