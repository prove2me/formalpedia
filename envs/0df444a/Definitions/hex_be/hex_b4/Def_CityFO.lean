-- Prove2me | Definitions.hex_be.hex_b4.Def_CityFO
-- name    : CityFO
-- status  : Definition
-- author  : @axhoover
-- created : 2026-12-07T21:52:57.016983+00:00
-- url     : https://prove2.me/theorems/beb4ea78-c349-57bf-8522-1b07093fdb1d
-- title:
--   Fujisaki–Okamoto transforms and REACT in the random-oracle model: PKE, KEMs, OW-PCVA, IND-CCA games and fixed reductions
-- statement:
--   The model shared by every statement of the mission. `prob` is the uniform probability over a finite type ($0$ on an empty type). Adversaries are adaptive oracle algorithms (`OComp`, a query tree) with finite nonempty coins; `OComp.Bounded p c n` bounds the number of queries satisfying `p` on every path. `PKE` is public-key encryption over finite types with correctness error `corrErr` (HHK17's δ) and spreadness `Spread s` ($s=2^{-\gamma}$); `advOWCPA` is OW-CPA. Scheme families `F : (X → Y) → PKE` use an auxiliary random oracle; `advOW` is OW-PCVA (oracles g, PCO, CVO), `failAvg` the average decryption failure. `T` is the derandomize-and-re-encrypt transform with fixed reduction `redT`. `KEM`, its IND-CCA game `advCCA` (advantage $|\Pr_0-\Pr_1|$), the transforms `Uperp` (explicit rejection) and `Unp` (implicit rejection), the fixed reduction `redU`, and `foRed = redT ∘ redU`. REACT (`reactEnc`/`reactDec`), its IND-CCA game `advREACT`, one-time security `advOT` of a deterministic symmetric scheme, and the fixed reductions `redOW` (to OW-PCA) and `redSE` (to one-time security).
-- source:
--   D. Hofheinz, K. Hövelmanns, E. Kiltz, A modular analysis of the Fujisaki–Okamoto transformation, TCC 2017, https://eprint.iacr.org/2017/604; T. Okamoto, D. Pointcheval, REACT, CT-RSA 2001, https://doi.org/10.1007/3-540-45353-9_13

import Mathlib

/-!
# Fujisaki–Okamoto transforms in the random-oracle model: T, U^⊥, U^⊥̸ (HHK17) and REACT (OP01)

* Probabilities are uniform averages over finite types (`prob`). Random oracles are uniformly
  random functions between finite types, sampled as part of the game's coins (eager sampling).
* Oracle algorithms are query trees (`OComp`); `OComp.eval` runs one against a function
  oracle, `OComp.run` against a stateful oracle, `OComp.sim` simulates its oracle by a handler
  that may itself query an outer oracle (used by reductions). `OComp.Bounded p c n` says that
  on every path of `c` at most `n` queries satisfy `p`, so query budgets are enforced for
  every (adaptive) behaviour of the oracle.
* Public-key encryption `PKE` over finite types, the HHK correctness error `corrErr`
  (expectation over keys of the maximum over messages of the decryption-failure probability),
  `Spread` (γ-spreadness, with `s = 2^{-γ}`), and the OW-CPA game.
* A scheme *family* `F : (X → Y) → PKE …` is a scheme that may use an auxiliary random oracle
  `g : X → Y`; the OW-PCVA game `advOW` gives the adversary `g`, the plaintext-checking oracle
  PCO and the ciphertext-validity oracle CVO. OW-PCA is OW-PCVA with no CVO queries.
* Transform `T` (derandomize + re-encryption check), its fixed reduction `redT`.
* KEMs in the ROM, their IND-CCA game `advCCA`, the transforms `Uperp` (explicit rejection)
  and `Unp` (implicit rejection), and the fixed reduction `redU` (one program for both).
* REACT (Okamoto–Pointcheval, CT-RSA 2001), its IND-CCA game `advREACT`, the one-time
  security of a deterministic symmetric scheme `advOT`, and the fixed reductions `redOW`
  (to OW-PCA of the asymmetric scheme) and `redSE` (to one-time security of the symmetric one).

Adversaries are computationally unbounded with finite nonempty coin sets; every reduction is
defined here, before any scheme or adversary is quantified.
-/

namespace CityFO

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

namespace OComp

variable {Q R α β : Type}

/-- Sequential composition. -/
def bind : OComp Q R α → (α → OComp Q R β) → OComp Q R β
  | .ret a, f => f a
  | .query q k, f => .query q (fun r => (k r).bind f)

/-- Run against a function oracle `O`. -/
def eval (O : Q → R) : OComp Q R α → α
  | .ret a => a
  | .query q k => eval O (k (O q))

/-- The queries made when run against the function oracle `O`, in order. -/
def queries (O : Q → R) : OComp Q R α → List Q
  | .ret _ => []
  | .query q k => q :: queries O (k (O q))

/-- Run against a stateful oracle `O`; returns the result and the final state. -/
def run {S : Type} (O : S → Q → R × S) : OComp Q R α → S → α × S
  | .ret a, s => (a, s)
  | .query q k, s => run O (k (O s q).1) (O s q).2

/-- Simulate the oracle of a computation by a stateful handler that may itself query an
outer oracle. -/
def sim {Q' R' S : Type} (h : S → Q → OComp Q' R' (R × S)) :
    OComp Q R α → S → OComp Q' R' (α × S)
  | .ret a, s => .ret (a, s)
  | .query q k, s => (h s q).bind (fun rs => sim h (k rs.1) rs.2)

/-- On every path, at most `n` of the queries satisfy `p`. -/
def Bounded (p : Q → Bool) : OComp Q R α → ℕ → Prop
  | .ret _, _ => True
  | .query q k, n =>
    if p q = true then 0 < n ∧ ∀ r, Bounded p (k r) (n - 1) else ∀ r, Bounded p (k r) n

end OComp

/-- An oracle adversary with finite nonempty coins `Ω`, input `I`, queries `Q`, answers `R`
and output `α`. -/
structure OAdv (I Q R α : Type) where
  Ω : Type
  [fintypeΩ : Fintype Ω]
  [nonemptyΩ : Nonempty Ω]
  comp : Ω → I → OComp Q R α

attribute [instance] OAdv.fintypeΩ OAdv.nonemptyΩ

/-- For all coins and inputs, at most `n` queries satisfying `p` on every path. -/
def OAdv.Bounded {I Q R α : Type} (A : OAdv I Q R α) (p : Q → Bool) (n : ℕ) : Prop :=
  ∀ ω i, (A.comp ω i).Bounded p n

/-- An adversary without oracles. -/
structure Adv (I α : Type) where
  Ω : Type
  [fintypeΩ : Fintype Ω]
  [nonemptyΩ : Nonempty Ω]
  run : Ω → I → α

attribute [instance] Adv.fintypeΩ Adv.nonemptyΩ

/-- The Boolean carried by an answer `inr b` (`false` for `inl`). -/
def bitOf {Y : Type} : Y ⊕ Bool → Bool
  | .inr b => b
  | .inl _ => false

/-! ## Public-key encryption -/

/-- A public-key encryption scheme with key-generation coins `KC`, encryption coins `RC`,
messages `M` and ciphertexts `CT`. Decryption returns `none` on rejection. -/
structure PKE (KC RC PK SK M CT : Type) where
  keygen : KC → PK × SK
  enc : PK → M → RC → CT
  dec : SK → CT → Option M

section PKE

variable {KC RC PK SK M CT : Type}

/-- Number of encryption coins on which `m` fails to decrypt under the key from `kc`. -/
def failCnt [Fintype RC] [DecidableEq M] (E : PKE KC RC PK SK M CT) (kc : KC) (m : M) : ℕ :=
  (Finset.univ.filter fun r : RC =>
    E.dec (E.keygen kc).2 (E.enc (E.keygen kc).1 m r) ≠ some m).card

/-- **Correctness error** δ (HHK17): `E_{kc}[max_m Pr_r[Dec(sk, Enc(pk, m; r)) ≠ m]]`. -/
noncomputable def corrErr [Fintype KC] [Fintype RC] [Fintype M] [DecidableEq M]
    (E : PKE KC RC PK SK M CT) : ℝ :=
  ((∑ kc : KC, Finset.univ.sup (failCnt E kc) : ℕ) : ℝ) /
    ((Fintype.card KC : ℝ) * (Fintype.card RC : ℝ))

/-- **Spreadness** with `s = 2^{-γ}`: for every key, message and ciphertext,
`Pr_r[Enc(pk, m; r) = c] ≤ s`. -/
def PKE.Spread [Fintype RC] (E : PKE KC RC PK SK M CT) (s : ℝ) : Prop :=
  ∀ kc m c, prob (fun r : RC => E.enc (E.keygen kc).1 m r = c) ≤ s

/-- OW-CPA advantage: `Pr[A(pk, Enc(pk, m; r)) = m]` for uniform key coins, `m` and `r`. -/
noncomputable def advOWCPA [Fintype KC] [Fintype RC] [Fintype M]
    (E : PKE KC RC PK SK M CT) (A : Adv (PK × CT) M) : ℝ :=
  prob (fun w : A.Ω × KC × M × RC =>
    A.run w.1 ((E.keygen w.2.1).1, E.enc (E.keygen w.2.1).1 w.2.2.1 w.2.2.2) = w.2.2.1)

/-! ### Scheme families with an auxiliary random oracle; OW-PCVA -/

variable {X Y : Type}

/-- Queries of an OW-PCVA adversary: `inl x` (random oracle `g`), `inr (inl (m, c))`
(plaintext checking: is `Dec(sk, c) = m`?), `inr (inr c)` (ciphertext validity). -/
abbrev OWQ (X M CT : Type) := X ⊕ (M × CT) ⊕ CT
/-- Answers: `inl y` for random-oracle queries, `inr b` for the two checking oracles. -/
abbrev OWR (Y : Type) := Y ⊕ Bool

/-- The query is a random-oracle query. -/
def owIsG : OWQ X M CT → Bool
  | .inl _ => true
  | _ => false

/-- The query is a plaintext-checking query. -/
def owIsP : OWQ X M CT → Bool
  | .inr (.inl _) => true
  | _ => false

/-- The query is a ciphertext-validity query. -/
def owIsV : OWQ X M CT → Bool
  | .inr (.inr _) => true
  | _ => false

/-- The OW-PCVA oracles for the scheme `F g`, secret key `sk` and challenge `cs`:
`g`, `PCO(m, c) = [Dec(sk, c) = m]` and `CVO(c) = [c ≠ cs ∧ Dec(sk, c) ≠ ⊥]`. -/
def owO [DecidableEq M] [DecidableEq CT] (F : (X → Y) → PKE KC RC PK SK M CT) (g : X → Y)
    (sk : SK) (cs : CT) : OWQ X M CT → OWR Y
  | .inl x => .inl (g x)
  | .inr (.inl mc) => .inr (decide ((F g).dec sk mc.2 = some mc.1))
  | .inr (.inr c) => .inr (decide (c ≠ cs ∧ ((F g).dec sk c).isSome = true))

/-- Output of the OW-PCVA game on coins `(ω, g, key coins, m*, r)`: `A` receives
`(pk, c* = Enc(pk, m*; r))` and the oracles `owO`. -/
def owOut [DecidableEq M] [DecidableEq CT] (F : (X → Y) → PKE KC RC PK SK M CT)
    (A : OAdv (PK × CT) (OWQ X M CT) (OWR Y) M) (w : A.Ω × (X → Y) × KC × M × RC) : M :=
  (A.comp w.1 (((F w.2.1).keygen w.2.2.1).1,
      (F w.2.1).enc ((F w.2.1).keygen w.2.2.1).1 w.2.2.2.1 w.2.2.2.2)).eval
    (owO F w.2.1 ((F w.2.1).keygen w.2.2.1).2
      ((F w.2.1).enc ((F w.2.1).keygen w.2.2.1).1 w.2.2.2.1 w.2.2.2.2))

/-- **OW-PCVA advantage** in the ROM: `Pr[A = m*]`, with `g : X → Y` a uniformly random
function. (OW-PCA: the adversary makes no `owIsV` queries.) -/
noncomputable def advOW [DecidableEq X] [Fintype X] [Fintype Y] [Fintype KC] [Fintype RC]
    [Fintype M] [DecidableEq M] [DecidableEq CT] (F : (X → Y) → PKE KC RC PK SK M CT)
    (A : OAdv (PK × CT) (OWQ X M CT) (OWR Y) M) : ℝ :=
  prob (fun w => owOut F A w = w.2.2.2.1)

/-- Average decryption failure of a family: `Pr_{g, kc, m, r}[Dec(sk, Enc(pk, m; r)) ≠ m]`. -/
noncomputable def failAvg [DecidableEq X] [Fintype X] [Fintype Y] [Fintype KC] [Fintype RC]
    [Fintype M] (F : (X → Y) → PKE KC RC PK SK M CT) : ℝ :=
  prob (fun w : (X → Y) × KC × M × RC =>
    (F w.1).dec ((F w.1).keygen w.2.1).2 ((F w.1).enc ((F w.1).keygen w.2.1).1 w.2.2.1 w.2.2.2)
      ≠ some w.2.2.1)

/-- A scheme without an auxiliary oracle, as a (constant) family. -/
abbrev const0 (E : PKE KC RC PK SK M CT) : (PEmpty → Unit) → PKE KC RC PK SK M CT :=
  fun _ => E

/-! ## Transform T -/

/-- **T[E, G]**: `Enc₁(pk, m) = Enc(pk, m; G(m))`; `Dec₁((pk, sk), c)` returns `m = Dec(sk, c)`
if `Enc(pk, m; G(m)) = c`, and `⊥` otherwise. The secret key contains `pk`. -/
def T [DecidableEq CT] (E : PKE KC RC PK SK M CT) (G : M → RC) :
    PKE KC Unit PK (PK × SK) M CT where
  keygen kc := ((E.keygen kc).1, E.keygen kc)
  enc pk m _ := E.enc pk m (G m)
  dec sk c := (E.dec sk.2 c).bind (fun m => if E.enc sk.1 m (G m) = c then some m else none)

/-- T as a family in the random oracle `G : M → RC`. -/
abbrev TF [DecidableEq CT] (E : PKE KC RC PK SK M CT) : (M → RC) → PKE KC Unit PK (PK × SK) M CT :=
  fun G => T E G

/-- The oracles simulated by `redT` with its own random function `g`, public key `pk` and
challenge `cs`. State = list of messages queried to `G` or `PCO`. `G(m) = g m`;
`PCO(m, c) = [Enc(pk, m; g m) = c]`; `CVO(c) = [c ≠ cs ∧ ∃ m ∈ list, Enc(pk, m; g m) = c]`. -/
def tSimO [DecidableEq CT] (E : PKE KC RC PK SK M CT) (g : M → RC) (pk : PK) (cs : CT) :
    List M → OWQ M M CT → OWR RC × List M
  | L, .inl m => (.inl (g m), L ++ [m])
  | L, .inr (.inl mc) => (.inr (decide (E.enc pk mc.1 (g mc.1) = mc.2)), L ++ [mc.1])
  | L, .inr (.inr c) =>
    (.inr (decide (c ≠ cs) && L.any (fun m => decide (E.enc pk m (g m) = c))), L)

/-- **Reduction for T** (OW-PCVA of `T[E, G]` ⇒ OW-CPA of `E`). Coins `(ω, g, i)` with
`g : M → RC` uniform and `i ∈ {0, …, n}`. It runs `A(pk, c*)` against `tSimO`, and outputs
entry `i` of the list (messages queried to `G` or `PCO`) ++ [A's output]. -/
def redT [DecidableEq M] [Fintype M] [Fintype RC] [Nonempty RC] [DecidableEq CT]
    (E : PKE KC RC PK SK M CT) (n : ℕ) (A : OAdv (PK × CT) (OWQ M M CT) (OWR RC) M) :
    Adv (PK × CT) M where
  Ω := A.Ω × (M → RC) × Fin (n + 1)
  run w i :=
    ((((A.comp w.1 i).run (tSimO E w.2.1 i.1 i.2) []).2 ++
        [((A.comp w.1 i).run (tSimO E w.2.1 i.1 i.2) []).1])[w.2.2.val]?).getD
      ((A.comp w.1 i).run (tSimO E w.2.1 i.1 i.2) []).1

end PKE

/-! ## KEMs in the random-oracle model; transforms U^⊥ and U^⊥̸ -/

/-- A key-encapsulation mechanism. `encap pk r = (c, k)`; `decap` returns `none` on
rejection. -/
structure KEM (KC RC PK SK K C : Type) where
  keygen : KC → PK × SK
  encap : PK → RC → C × K
  decap : SK → C → Option K

section KEM

variable {KC RC PK SK K C X Y Z : Type}

/-- Queries of a KEM IND-CCA adversary: `inl x` (oracle `g`), `inr (inl z)` (oracle `h`),
`inr (inr c)` (decapsulation). -/
abbrev KQ (X Z C : Type) := X ⊕ Z ⊕ C
/-- Answers: `inl y`, `inr (inl k)`, `inr (inr ko)`. -/
abbrev KR (Y K : Type) := Y ⊕ K ⊕ Option K

/-- The query is a `g`-query. -/
def kIsG : KQ X Z C → Bool
  | .inl _ => true
  | _ => false

/-- The query is an `h`-query. -/
def kIsH : KQ X Z C → Bool
  | .inr (.inl _) => true
  | _ => false

/-- The query is a decapsulation query. -/
def kIsD : KQ X Z C → Bool
  | .inr (.inr _) => true
  | _ => false

/-- The IND-CCA oracles: `g`, `h`, and decapsulation (`none` on the challenge `cs`). -/
def kemO [DecidableEq C] (Kf : (X → Y) → (Z → K) → KEM KC RC PK SK K C) (g : X → Y)
    (h : Z → K) (sk : SK) (cs : C) : KQ X Z C → KR Y K
  | .inl x => .inl (g x)
  | .inr (.inl z) => .inr (.inl (h z))
  | .inr (.inr c) => .inr (.inr (if c = cs then none else (Kf g h).decap sk c))

/-- Output of the KEM IND-CCA game with bit `b` on coins `(ω, g, h, key coins, encap coins,
random key)`: `B` receives `(pk, c*, k)` with `k` the encapsulated key (`b = false`) or the
uniform key (`b = true`). -/
def kemOut [DecidableEq C] (Kf : (X → Y) → (Z → K) → KEM KC RC PK SK K C)
    (B : OAdv (PK × C × K) (KQ X Z C) (KR Y K) Bool) (b : Bool)
    (w : B.Ω × (X → Y) × (Z → K) × KC × RC × K) : Bool :=
  (B.comp w.1 (((Kf w.2.1 w.2.2.1).keygen w.2.2.2.1).1,
      ((Kf w.2.1 w.2.2.1).encap ((Kf w.2.1 w.2.2.1).keygen w.2.2.2.1).1 w.2.2.2.2.1).1,
      if b then w.2.2.2.2.2
      else ((Kf w.2.1 w.2.2.1).encap ((Kf w.2.1 w.2.2.1).keygen w.2.2.2.1).1 w.2.2.2.2.1).2)).eval
    (kemO Kf w.2.1 w.2.2.1 ((Kf w.2.1 w.2.2.1).keygen w.2.2.2.1).2
      ((Kf w.2.1 w.2.2.1).encap ((Kf w.2.1 w.2.2.1).keygen w.2.2.2.1).1 w.2.2.2.2.1).1)

/-- **KEM IND-CCA advantage** in the ROM, with `g : X → Y` and `h : Z → K` uniformly random
functions. -/
noncomputable def advCCA [DecidableEq X] [Fintype X] [Fintype Y] [DecidableEq Z] [Fintype Z]
    [Fintype K] [Fintype KC] [Fintype RC] [DecidableEq C]
    (Kf : (X → Y) → (Z → K) → KEM KC RC PK SK K C)
    (B : OAdv (PK × C × K) (KQ X Z C) (KR Y K) Bool) : ℝ :=
  |prob (fun w => kemOut Kf B false w = true) - prob (fun w => kemOut Kf B true w = true)|

variable {M CT : Type}

/-- **U^⊥[F, H]** (explicit rejection): encapsulation coins `(m, r)`, `c = Enc(pk, m; r)`,
`K = H(m, c)`; decapsulation returns `H(m', c)` for `m' = Dec(sk, c)` and `⊥` if `m' = ⊥`. -/
def Uperp (F : (X → Y) → PKE KC RC PK SK M CT) :
    (X → Y) → (M × CT → K) → KEM KC (M × RC) PK SK K CT :=
  fun g h =>
    { keygen := (F g).keygen
      encap := fun pk mr => ((F g).enc pk mr.1 mr.2, h (mr.1, (F g).enc pk mr.1 mr.2))
      decap := fun sk c => ((F g).dec sk c).map (fun m => h (m, c)) }

/-- **U^⊥̸[F, H]** (implicit rejection): the secret key also holds a uniform `s ∈ M`;
decapsulation returns `H(m', c)` for `m' = Dec(sk, c)` and `H(s, c)` if `m' = ⊥`. -/
def Unp (F : (X → Y) → PKE KC RC PK SK M CT) :
    (X → Y) → (M × CT → K) → KEM (KC × M) (M × RC) PK (SK × M) K CT :=
  fun g h =>
    { keygen := fun ks => (((F g).keygen ks.1).1, (((F g).keygen ks.1).2, ks.2))
      encap := fun pk mr => ((F g).enc pk mr.1 mr.2, h (mr.1, (F g).enc pk mr.1 mr.2))
      decap := fun sk c => some (match (F g).dec sk.1 c with
        | some m => h (m, c)
        | none => h (sk.2, c)) }

/-- Handler of `redU` with its own random functions `h : M × CT → K`, `d : CT → K` and the
challenge `cs`. State = the message found so far. `g`-queries are forwarded. An `H`-query
`(m, c)` asks `PCO(m, c)` and is answered `d c` if it holds and `h (m, c)` otherwise; the
first `(m, cs)` with `PCO(m, cs)` true is recorded. A decapsulation query `c ≠ cs` is answered
`d c` (implicit rejection) or, if `explicit`, `d c` / `⊥` according to `CVO(c)`. -/
def uH [DecidableEq CT] (explicit : Bool) (h : M × CT → K) (d : CT → K) (cs : CT) :
    Option M → KQ X (M × CT) CT → OComp (OWQ X M CT) (OWR Y) (KR Y K × Option M)
  | st, .inl x =>
    .query (.inl x) (fun a =>
      match a with
      | .inl y => .ret (.inl y, st)
      | .inr _ => .ret (.inr (.inr none), st))
  | st, .inr (.inl mc) =>
    .query (.inr (.inl mc)) (fun a =>
      .ret (.inr (.inl (if bitOf a then d mc.2 else h mc)),
        match st with
        | some m => some m
        | none => if bitOf a && decide (mc.2 = cs) then some mc.1 else none))
  | st, .inr (.inr c) =>
    if explicit then
      .query (.inr (.inr c)) (fun a =>
        .ret (.inr (.inr (if c = cs then none else if bitOf a then some (d c) else none)), st))
    else .ret (.inr (.inr (if c = cs then none else some (d c))), st)

/-- **Reduction for U^⊥ / U^⊥̸** (IND-CCA of the KEM ⇒ OW-PCVA / OW-PCA of the PKE).
Coins `(ω, h, d, k, m₀)`. On `(pk, c*)` it runs `B(pk, c*, k)` with the oracles of `uH`, and
outputs the recorded message (or `m₀` if none). -/
def redU [DecidableEq M] [Fintype M] [Nonempty M] [DecidableEq CT] [Fintype CT] [Fintype K]
    [Nonempty K] (explicit : Bool) (B : OAdv (PK × CT × K) (KQ X (M × CT) CT) (KR Y K) Bool) :
    OAdv (PK × CT) (OWQ X M CT) (OWR Y) M where
  Ω := B.Ω × (M × CT → K) × (CT → K) × K × M
  comp w i :=
    (OComp.sim (uH explicit w.2.1 w.2.2.1 i.2) (B.comp w.1 (i.1, i.2, w.2.2.2.1)) none).bind
      (fun p => .ret (p.2.getD w.2.2.2.2))

/-- The composite reduction for **FO^⊥̸ = U^⊥̸ ∘ T** (and, with `explicit = true`,
FO^⊥ = U^⊥ ∘ T): `redT` applied to `redU`. -/
def foRed {KC RC PK SK M CT K : Type} [DecidableEq M] [Fintype M] [Nonempty M] [Fintype RC]
    [Nonempty RC] [DecidableEq CT] [Fintype CT] [Fintype K] [Nonempty K]
    (E : PKE KC RC PK SK M CT) (explicit : Bool) (n : ℕ)
    (B : OAdv (PK × CT × K) (KQ M (M × CT) CT) (KR RC K) Bool) : Adv (PK × CT) M :=
  redT E n (redU explicit B)

end KEM

/-! ## REACT (Okamoto–Pointcheval 2001) -/

/-- A deterministic symmetric encryption scheme with keys `Ks`. -/
structure SE (Ks M C2 : Type) where
  enc : Ks → M → C2
  dec : Ks → C2 → Option M

/-- A one-time (passive) adversary against a symmetric scheme: it chooses two messages, then
guesses from the ciphertext (with the same coins). -/
structure SEAdv (M C2 : Type) where
  Ω : Type
  [fintypeΩ : Fintype Ω]
  [nonemptyΩ : Nonempty Ω]
  choose : Ω → M × M
  guess : Ω → C2 → Bool

attribute [instance] SEAdv.fintypeΩ SEAdv.nonemptyΩ

/-- One-time indistinguishability advantage, for a uniform key. -/
noncomputable def advOT {Ks M C2 : Type} [Fintype Ks] (S : SE Ks M C2) (A : SEAdv M C2) : ℝ :=
  |prob (fun w : A.Ω × Ks => A.guess w.1 (S.enc w.2 (A.choose w.1).1) = true) -
    prob (fun w : A.Ω × Ks => A.guess w.1 (S.enc w.2 (A.choose w.1).2) = true)|

section REACT

variable {KC RC PK SK Rs C1 Ks M C2 Tg : Type}

/-- Inputs of the REACT hash `H`: `(R, m, c₁, c₂)`. -/
abbrev RHD (Rs M C1 C2 : Type) := Rs × M × C1 × C2
/-- REACT ciphertexts `(c₁, c₂, c₃)`. -/
abbrev RCT (C1 C2 Tg : Type) := C1 × C2 × Tg

/-- REACT encryption with coins `(R, r)`: `c₁ = Enc(pk, R; r)`, `c₂ = E_{G(R)}(m)`,
`c₃ = H(R, m, c₁, c₂)`. -/
def reactEnc (E : PKE KC RC PK SK Rs C1) (S : SE Ks M C2) (G : Rs → Ks)
    (H : RHD Rs M C1 C2 → Tg) (pk : PK) (m : M) (rr : Rs × RC) : RCT C1 C2 Tg :=
  (E.enc pk rr.1 rr.2, S.enc (G rr.1) m,
    H (rr.1, m, E.enc pk rr.1 rr.2, S.enc (G rr.1) m))

/-- REACT decryption: `R = Dec(sk, c₁)`, `m = D_{G(R)}(c₂)`, accept iff `H(R, m, c₁, c₂) = c₃`. -/
def reactDec [DecidableEq Tg] (E : PKE KC RC PK SK Rs C1) (S : SE Ks M C2) (G : Rs → Ks)
    (H : RHD Rs M C1 C2 → Tg) (sk : SK) (c : RCT C1 C2 Tg) : Option M :=
  (E.dec sk c.1).bind fun R =>
    (S.dec (G R) c.2.1).bind fun m => if H (R, m, c.1, c.2.1) = c.2.2 then some m else none

/-- Queries of a REACT IND-CCA adversary: `G`, `H`, the challenge `(m₀, m₁)`, decryption. -/
abbrev RQ (Rs M C1 C2 Tg : Type) := Rs ⊕ RHD Rs M C1 C2 ⊕ (M × M) ⊕ RCT C1 C2 Tg
/-- Answers: `G`-value, `H`-value, challenge ciphertext (`none` after the first), plaintext. -/
abbrev RR (Ks M C1 C2 Tg : Type) := Ks ⊕ Tg ⊕ Option (RCT C1 C2 Tg) ⊕ Option M

/-- The query is a `G`-query. -/
def rIsG : RQ Rs M C1 C2 Tg → Bool
  | .inl _ => true
  | _ => false

/-- The query is an `H`-query. -/
def rIsH : RQ Rs M C1 C2 Tg → Bool
  | .inr (.inl _) => true
  | _ => false

/-- The query is a decryption query. -/
def rIsD : RQ Rs M C1 C2 Tg → Bool
  | .inr (.inr (.inr _)) => true
  | _ => false

/-- The REACT IND-CCA oracle with bit `b` and challenge coins `rr`. State = the challenge
ciphertext. The first challenge query gets `Enc(pk, m_b; rr)`, later ones `none`; decrypting
the challenge gives `none`. -/
def reactO [DecidableEq C1] [DecidableEq C2] [DecidableEq Tg] (E : PKE KC RC PK SK Rs C1)
    (S : SE Ks M C2) (G : Rs → Ks) (H : RHD Rs M C1 C2 → Tg) (pk : PK) (sk : SK)
    (rr : Rs × RC) (b : Bool) :
    Option (RCT C1 C2 Tg) → RQ Rs M C1 C2 Tg → RR Ks M C1 C2 Tg × Option (RCT C1 C2 Tg)
  | st, .inl R => (.inl (G R), st)
  | st, .inr (.inl z) => (.inr (.inl (H z)), st)
  | none, .inr (.inr (.inl mm)) =>
    (.inr (.inr (.inl (some (reactEnc E S G H pk (if b then mm.2 else mm.1) rr)))),
      some (reactEnc E S G H pk (if b then mm.2 else mm.1) rr))
  | some c, .inr (.inr (.inl _)) => (.inr (.inr (.inl none)), some c)
  | st, .inr (.inr (.inr c)) =>
    (.inr (.inr (.inr (if st = some c then none else reactDec E S G H sk c))), st)

/-- Output of the REACT IND-CCA game with bit `b` on coins `(ω, key coins, R*, r*, G, H)`. -/
def reactOut [DecidableEq C1] [DecidableEq C2] [DecidableEq Tg] (E : PKE KC RC PK SK Rs C1)
    (S : SE Ks M C2) (A : OAdv PK (RQ Rs M C1 C2 Tg) (RR Ks M C1 C2 Tg) Bool) (b : Bool)
    (w : A.Ω × KC × Rs × RC × (Rs → Ks) × (RHD Rs M C1 C2 → Tg)) : Bool :=
  ((A.comp w.1 (E.keygen w.2.1).1).run
    (reactO E S w.2.2.2.2.1 w.2.2.2.2.2 (E.keygen w.2.1).1 (E.keygen w.2.1).2
      (w.2.2.1, w.2.2.2.1) b) none).1

/-- **REACT IND-CCA advantage** in the ROM, with `G : Rs → Ks` and
`H : Rs × M × C₁ × C₂ → Tg` uniformly random functions. -/
noncomputable def advREACT [Fintype KC] [Fintype RC] [Fintype Rs] [DecidableEq Rs]
    [Fintype Ks] [Fintype M] [DecidableEq M] [Fintype C1] [DecidableEq C1] [Fintype C2]
    [DecidableEq C2] [Fintype Tg] [DecidableEq Tg] (E : PKE KC RC PK SK Rs C1) (S : SE Ks M C2)
    (A : OAdv PK (RQ Rs M C1 C2 Tg) (RR Ks M C1 C2 Tg) Bool) : ℝ :=
  |prob (fun w => reactOut E S A false w = true) - prob (fun w => reactOut E S A true w = true)|

/-- Decryption from the log of `H`-queries: entries `((R, m, c₁, c₂), H-value, ok)` where `ok`
says `Dec(sk, c₁) = R`. A ciphertext `(c₁, c₂, c₃)` decrypts to `m` iff some entry with
`ok`, the same `(c₁, c₂)`, `H`-value `c₃` and `D_{g(R)}(c₂) = m` exists. -/
def logDec [DecidableEq M] [DecidableEq C1] [DecidableEq C2] [DecidableEq Tg] (S : SE Ks M C2)
    (g : Rs → Ks) (L : List (RHD Rs M C1 C2 × Tg × Bool)) (c : RCT C1 C2 Tg) : Option M :=
  (L.find? (fun e => e.2.2 && decide (e.1.2.2 = (c.1, c.2.1)) && decide (e.2.1 = c.2.2) &&
    decide (S.dec (g e.1.1) c.2.1 = some e.1.2.1))).map (fun e => e.1.2.1)

/-- Record `R` as found if nothing was found yet and `ok` holds. -/
def upd {Rs : Type} (f : Option Rs) (R : Rs) (ok : Bool) : Option Rs :=
  match f with
  | some x => some x
  | none => if ok then some R else none

/-- Handler of `redOW` with its own `g`, `h`, symmetric key `ks`, tag `ts` and bit `b`, on the
challenge `c₁*`. State = (challenge, `H`-log, found seed). A `G`-query `R` asks
`PCO(R, c₁*)`; an `H`-query `(R, m, c₁, c₂)` asks `PCO(R, c₁)` (logged) and `PCO(R, c₁*)`; the
first `R` with `PCO(R, c₁*)` true is recorded. The challenge is `(c₁*, E_{ks}(m_b), ts)`;
decryption queries are answered by `logDec`. -/
def owH [DecidableEq M] [DecidableEq C1] [DecidableEq C2] [DecidableEq Tg] (S : SE Ks M C2)
    (g : Rs → Ks) (h : RHD Rs M C1 C2 → Tg) (c1s : C1) (ks : Ks) (ts : Tg) (b : Bool) :
    Option (RCT C1 C2 Tg) × List (RHD Rs M C1 C2 × Tg × Bool) × Option Rs →
      RQ Rs M C1 C2 Tg →
      OComp (OWQ PEmpty Rs C1) (OWR Unit)
        (RR Ks M C1 C2 Tg × (Option (RCT C1 C2 Tg) × List (RHD Rs M C1 C2 × Tg × Bool) × Option Rs))
  | (st, L, f), .inl R =>
    .query (.inr (.inl (R, c1s))) (fun a => .ret (.inl (g R), (st, L, upd f R (bitOf a))))
  | (st, L, f), .inr (.inl z) =>
    .query (.inr (.inl (z.1, z.2.2.1))) (fun a1 =>
      .query (.inr (.inl (z.1, c1s))) (fun a2 =>
        .ret (.inr (.inl (h z)), (st, L ++ [(z, h z, bitOf a1)], upd f z.1 (bitOf a2)))))
  | (none, L, f), .inr (.inr (.inl mm)) =>
    .ret (.inr (.inr (.inl (some (c1s, S.enc ks (if b then mm.2 else mm.1), ts)))),
      (some (c1s, S.enc ks (if b then mm.2 else mm.1), ts), L, f))
  | (some c, L, f), .inr (.inr (.inl _)) => .ret (.inr (.inr (.inl none)), (some c, L, f))
  | (st, L, f), .inr (.inr (.inr c)) =>
    .ret (.inr (.inr (.inr (if st = some c then none else logDec S g L c))), (st, L, f))

/-- **REACT reduction to OW-PCA** of the asymmetric scheme. Coins `(ω, g, h, ks, ts, b, R₀)`.
On `(pk, c₁*)` it runs `A(pk)` with the oracles of `owH` and outputs the recorded seed (or
`R₀`). -/
def redOW [Fintype Rs] [DecidableEq Rs] [Nonempty Rs] [Fintype Ks] [Nonempty Ks] [Fintype M]
    [DecidableEq M] [Fintype C1] [DecidableEq C1] [Fintype C2] [DecidableEq C2] [Fintype Tg]
    [DecidableEq Tg] [Nonempty Tg] (S : SE Ks M C2)
    (A : OAdv PK (RQ Rs M C1 C2 Tg) (RR Ks M C1 C2 Tg) Bool) :
    OAdv (PK × C1) (OWQ PEmpty Rs C1) (OWR Unit) Rs where
  Ω := A.Ω × (Rs → Ks) × (RHD Rs M C1 C2 → Tg) × Ks × Tg × Bool × Rs
  comp w i :=
    (OComp.sim (owH S w.2.1 w.2.2.1 i.2 w.2.2.2.1 w.2.2.2.2.1 w.2.2.2.2.2.1)
        (A.comp w.1 i.1) (none, [], none)).bind
      (fun p => .ret (p.2.2.2.getD w.2.2.2.2.2.2))

/-- The world simulated by `redSE` (it knows `sk` and `R*`), with challenge symmetric part
`chal (m₀, m₁)`. State = (challenge, `H`-log, abort flag, challenge pair). `G` and `H` are
`g` and `h`; a `G`- or `H`-query on `R*` sets the abort flag; the challenge is
`(c₁*, chal (m₀, m₁), ts)`; decryption queries are answered by `logDec` with
`ok = [Dec(sk, c₁) = R]`. -/
def seO [DecidableEq Rs] [DecidableEq M] [DecidableEq C1] [DecidableEq C2] [DecidableEq Tg]
    (E : PKE KC RC PK SK Rs C1) (S : SE Ks M C2) (g : Rs → Ks) (h : RHD Rs M C1 C2 → Tg)
    (sk : SK) (Rst : Rs) (c1s : C1) (ts : Tg) (chal : M × M → C2) :
    Option (RCT C1 C2 Tg) × List (RHD Rs M C1 C2 × Tg × Bool) × Bool × Option (M × M) →
      RQ Rs M C1 C2 Tg →
      RR Ks M C1 C2 Tg ×
        (Option (RCT C1 C2 Tg) × List (RHD Rs M C1 C2 × Tg × Bool) × Bool × Option (M × M))
  | (st, L, ab, pr), .inl R => (.inl (g R), (st, L, ab || decide (R = Rst), pr))
  | (st, L, ab, pr), .inr (.inl z) =>
    (.inr (.inl (h z)),
      (st, L ++ [(z, h z, decide (E.dec sk z.2.2.1 = some z.1))], ab || decide (z.1 = Rst), pr))
  | (none, L, ab, _), .inr (.inr (.inl mm)) =>
    (.inr (.inr (.inl (some (c1s, chal mm, ts)))), (some (c1s, chal mm, ts), L, ab, some mm))
  | (some c, L, ab, pr), .inr (.inr (.inl _)) => (.inr (.inr (.inl none)), (some c, L, ab, pr))
  | (st, L, ab, pr), .inr (.inr (.inr c)) =>
    (.inr (.inr (.inr (if st = some c then none else logDec S g L c))), (st, L, ab, pr))

/-- **REACT reduction to one-time security** of the symmetric scheme. Coins
`(ω, key coins, R*, r*, g, h, ts, m₀)`. `choose` runs `A` (challenge part `E_{g R*}(m₀)`,
irrelevant to the run up to the challenge) and outputs the challenge pair (or `(m₀, m₀)`);
`guess c₂` reruns `A` with challenge `(Enc(pk, R*; r*), c₂, ts)` and outputs `A`'s bit, or
`false` if `A` queried `G` or `H` on `R*`. -/
def redSE [Fintype KC] [Nonempty KC] [Fintype RC] [Nonempty RC] [Fintype Rs] [DecidableEq Rs]
    [Nonempty Rs] [Fintype Ks] [Nonempty Ks] [Fintype M] [DecidableEq M] [Nonempty M]
    [Fintype C1] [DecidableEq C1] [Fintype C2] [DecidableEq C2] [Fintype Tg] [DecidableEq Tg]
    [Nonempty Tg] (E : PKE KC RC PK SK Rs C1) (S : SE Ks M C2)
    (A : OAdv PK (RQ Rs M C1 C2 Tg) (RR Ks M C1 C2 Tg) Bool) : SEAdv M C2 where
  Ω := A.Ω × KC × Rs × RC × (Rs → Ks) × (RHD Rs M C1 C2 → Tg) × Tg × M
  choose w :=
    (((A.comp w.1 (E.keygen w.2.1).1).run
      (seO E S w.2.2.2.2.1 w.2.2.2.2.2.1 (E.keygen w.2.1).2 w.2.2.1
        (E.enc (E.keygen w.2.1).1 w.2.2.1 w.2.2.2.1) w.2.2.2.2.2.2.1
        (fun mm => S.enc (w.2.2.2.2.1 w.2.2.1) mm.1))
      (none, [], false, none)).2.2.2.2).getD (w.2.2.2.2.2.2.2, w.2.2.2.2.2.2.2)
  guess w c2 :=
    !((A.comp w.1 (E.keygen w.2.1).1).run
        (seO E S w.2.2.2.2.1 w.2.2.2.2.2.1 (E.keygen w.2.1).2 w.2.2.1
          (E.enc (E.keygen w.2.1).1 w.2.2.1 w.2.2.2.1) w.2.2.2.2.2.2.1 (fun _ => c2))
        (none, [], false, none)).2.2.2.1 &&
      ((A.comp w.1 (E.keygen w.2.1).1).run
        (seO E S w.2.2.2.2.1 w.2.2.2.2.2.1 (E.keygen w.2.1).2 w.2.2.1
          (E.enc (E.keygen w.2.1).1 w.2.2.1 w.2.2.2.1) w.2.2.2.2.2.2.1 (fun _ => c2))
        (none, [], false, none)).1

end REACT

end CityFO


