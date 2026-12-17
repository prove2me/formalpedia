-- Prove2me | Definitions.hex_c2.hex_d7.Def_JoyOfCryptography
-- name    : JoyOfCryptography
-- status  : Definition
-- author  : @Brian Carpenter
-- created : 2026-12-17T00:52:27.079435+00:00
-- url     : https://prove2.me/theorems/c2d7d680-f9a3-5259-b994-ef2de3312fc4
-- title:
--   PRF-MAC security with adaptive verification and guessing libraries
-- statement:
--   Definitions for the adaptive-verification MAC game of Rosulek, *The Joy of Cryptography*, chapter 10, Definition 10.2, together with the guessing libraries of Claim 10.3 and the two fixed PRF reductions used in Claim 10.4.
--
--   **Queries and replies.** For finite message type $D$ and tag type $R$, a query is either $\mathrm{gettag}(m)$ (coded `inl m`) or $\mathrm{checktag}(m,t)$ (coded `inr (m,t)`); a reply is either a tag (coded `inl t`) or a Boolean verification bit (coded `inr b`). This lets one adaptive oracle computation mix both query kinds.
--
--   **MAC libraries (`macRealOracle`, `macFakeOracle`).** The real oracle takes a sampled key $k$ and answers `gettag` by the deterministic tag $\mathrm{tag}_k(m)$ and `checktag` by testing whether $t=\mathrm{tag}_k(m)$ (recomputation). The fake oracle answers `gettag` with the real tag and records the pair $(m,t)$ in a finite set of tagged pairs; it answers `checktag` by membership of $(m,t)$ in that recorded set. `macRealOut` and `macFakeOut` run a finite-coin oracle adversary from `CityEtM.OAdv` against the respective library; `advMAC` is the absolute difference of the probabilities that the two outputs equal `true`, over uniform adversary coins and uniform MAC key.
--
--   **Query bound (`maxGuessCount`, `GuessBounded`).** `maxGuessCount` is the worst-case number of `inr` (verification/guess) query nodes along any branch of a finite oracle computation tree. `GuessBounded A q` says every coin value of adversary $A$ has `maxGuessCount` at most $q$.
--
--   **Guessing libraries (`guessLOracle`, `guessROracle`, `hybOracle`).** Given a function $U : D \to R$ and a finite set $T \subseteq D$ of already revealed/guessed messages: both libraries answer `reveal` (`inl m`) with $U(m)$ and insert $m$ into $T$. In `guessLOracle` (left library), a guess `inr (m,t)` compares $t$ with $U(m)$ and inserts $m$ into $T$ even when $m$ was fresh. In `guessROracle` (right library), a guess on $m \notin T$ returns `false` and leaves $T$ unchanged; a guess on $m \in T$ compares $t$ with $U(m)$. `guessLOut`, `guessROut` run an adversary against these libraries with initial $T=\emptyset$; `advGuess` is the absolute difference of their acceptance probabilities over uniform $U : D \to R$ and uniform adversary coins. `hybOracle h` is the threshold hybrid used only for statements/proofs: guesses whose running count is at most $h$ behave as the right library (no sampling on an undefined entry), and guesses after $h$ behave as the left library; it is included as a definition, with no unproved theorem attached in this definition file.
--
--   **Fixed PRF reductions (`simReal`, `macPRFRedReal`, `simFake`, `macPRFRedFake`).** `simReal` sends both tagging and verification queries of an adversary to one PRF oracle on the message, comparing the returned tag with the claimed tag for verification; `macPRFRedReal A` is that PRF distinguisher. `simFake` sends `gettag` to the PRF oracle and answers `checktag` by membership in the set of pairs recorded so far, without an oracle query; `macPRFRedFake A` is that distinguisher. Both reductions are functions of the adversary defined before any PRF family is quantified. All probability and oracle-computation primitives come from the public `CityEtM` and `CitySE` definitions imported at the top of the file.
-- source:
--   Mike Rosulek, The Joy of Cryptography, 3 January 2021 draft, chapter 10, section 10.2, Definitions 10.1-10.2, Claim 10.3 and Claim 10.4; https://joyofcryptography.com/pdf/chap10.pdf (consulted copy SHA-256 834479d32b400bdd0f4e835f0b1dc025e7aa1f46f9e7f9549473944a57d5177a). Built on public platform definitions CityEtM and CitySE.

import Mathlib
import Definitions.hex_67.hex_7a.Def_CityEtM
import Definitions.hex_dc.hex_5e.Def_CitySE

/-!
# Adaptive-verification MAC game and the guessing lemma libraries

Definitions for Rosulek, *The Joy of Cryptography*, chapter 10 §10.2: the MAC security
library pair (Definition 10.2), the concrete distinguishing advantage, the guess/reveal
libraries of Claim 10.3 (with a worst-case query-count bound), and the two fixed PRF
reductions used in Claim 10.4. Everything is finite, concrete, and built on the public
`CityEtM` oracle/probability layer and `CitySE` PRF layer.

Queries are disjoint sums `.inl m` (gettag/reveal) and `.inr (m,t)` (checktag/guess).
Replies are `.inl t` (tag) and `.inr b` (bit). The real library recomputes the tag for
verification; the fake library records tagged pairs and verifies by membership.
-/

namespace JoyOfCryptography

open CityEtM CitySE

/-- Queries to the MAC security library: `.inl m` = gettag(m), `.inr (m,t)` = checktag(m,t). -/
abbrev Query (D R : Type) := D ⊕ (D × R)

/-- Replies from the MAC security library: `.inl t` = a tag, `.inr b` = a verification bit. -/
abbrev Reply (R : Type) := R ⊕ Bool

/-- Real MAC library oracle: sample `k` outside; `gettag` returns `tag k m`;
`checktag` recomputes the tag and compares (Rosulek Definition 10.2). -/
def macRealOracle {D : Type} (Mac : MAC D) (k : Mac.Kt) :
    Unit → Query D Mac.T → Reply Mac.T × Unit := fun _ q =>
  match q with
  | .inl m => (.inl (Mac.tag k m), ())
  | .inr (m, t) => (.inr (decide (t = Mac.tag k m)), ())

/-- Fake MAC library oracle: `gettag` returns the real tag and records the pair;
`checktag` returns whether the pair was recorded. -/
def macFakeOracle {D : Type} [DecidableEq D] (Mac : MAC D) (k : Mac.Kt) :
    Finset (D × Mac.T) → Query D Mac.T → Reply Mac.T × Finset (D × Mac.T) :=
  fun T q =>
    match q with
    | .inl m =>
      let t := Mac.tag k m
      (.inl t, insert (m, t) T)
    | .inr (m, t) => (.inr (decide ((m, t) ∈ T)), T)

/-- Output of the real MAC library experiment on adversary coins `ω` and key `k`. -/
def macRealOut {D : Type} [DecidableEq D] (Mac : MAC D)
    (A : OAdv (Query D Mac.T) (Reply Mac.T) Bool) (w : A.Ω × Mac.Kt) : Bool :=
  ((A.comp w.1).run (macRealOracle Mac w.2) ()).1

/-- Output of the fake MAC library experiment on adversary coins `ω` and key `k`. -/
def macFakeOut {D : Type} [DecidableEq D] (Mac : MAC D)
    (A : OAdv (Query D Mac.T) (Reply Mac.T) Bool) (w : A.Ω × Mac.Kt) : Bool :=
  ((A.comp w.1).run (macFakeOracle Mac w.2) ∅).1

/-- MAC security advantage of Rosulek Definition 10.2: distinguishing advantage between
the real and fake libraries, with uniform key and uniform adversary coins. -/
noncomputable def advMAC {D : Type} [DecidableEq D] (Mac : MAC D)
    (A : OAdv (Query D Mac.T) (Reply Mac.T) Bool) : ℝ :=
  |prob (fun w : A.Ω × Mac.Kt => macRealOut Mac A w = true) -
    prob (fun w : A.Ω × Mac.Kt => macFakeOut Mac A w = true)|

/-- Worst-case number of verification/guess queries (`.inr` nodes) along a computation
tree. Branching over all possible replies makes this an upper bound for any oracle. -/
noncomputable def maxGuessCount {D R α : Type} [Fintype R] :
    OComp (Query D R) (Reply R) α → ℕ
  | .ret _ => 0
  | .query q k =>
    match q with
    | .inl _ => (Finset.univ : Finset (Reply R)).sup (fun r => maxGuessCount (k r))
    | .inr _ => 1 + (Finset.univ : Finset (Reply R)).sup (fun r => maxGuessCount (k r))

/-- Adversary `A` makes at most `q` verification/guess queries on every coin and branch. -/
def GuessBounded {D R : Type} [Fintype R]
    (A : OAdv (Query D R) (Reply R) Bool) (q : ℕ) : Prop :=
  ∀ ω, maxGuessCount (A.comp ω) ≤ q

/-! ## The guessing libraries of Rosulek Claim 10.3 -/

/-- Left guessing library oracle with an explicit uniform function `U : D → R` and a set
`T` of revealed/guessed messages. In the left library a guess on a new message compares
with `U(m)` and marks `m` as defined. -/
def guessLOracle {D R : Type} [DecidableEq D] [DecidableEq R] (U : D → R) :
    Finset D → Query D R → Reply R × Finset D :=
  fun T q =>
    match q with
    | .inl m => (.inl (U m), insert m T)
    | .inr (m, t) => (.inr (decide (t = U m)), insert m T)

/-- Right guessing library oracle: a guess on a message not yet revealed returns false;
reveal marks the message as defined. -/
def guessROracle {D R : Type} [DecidableEq D] [DecidableEq R] (U : D → R) :
    Finset D → Query D R → Reply R × Finset D :=
  fun T q =>
    match q with
    | .inl m => (.inl (U m), insert m T)
    | .inr (m, t) =>
      if m ∈ T then (.inr (decide (t = U m)), T) else (.inr false, T)

/-- Hybrid library `hyb h`: the counter records the number of guess queries seen. A
guess whose resulting count is at most `h` behaves as in the right library (returns false
on an undefined entry without sampling); later guesses behave as in the left library. -/
def hybOracle {D R : Type} [DecidableEq D] [DecidableEq R] (h : ℕ) (U : D → R) :
    (ℕ × Finset D) → Query D R → Reply R × (ℕ × Finset D) :=
  fun st q =>
    match q with
    | .inl m => (.inl (U m), (st.1, insert m st.2))
    | .inr (m, t) =>
      let c := st.1 + 1
      if m ∈ st.2 then (.inr (decide (t = U m)), (c, st.2))
      else if c > h then
        (.inr (decide (t = U m)), (c, insert m st.2))
      else (.inr false, (c, st.2))

/-- Output of the left guessing library. -/
def guessLOut {D R : Type} [Fintype D] [DecidableEq D] [Fintype R] [DecidableEq R]
    (A : OAdv (Query D R) (Reply R) Bool) (w : A.Ω × (D → R)) : Bool :=
  ((A.comp w.1).run (guessLOracle w.2) ∅).1

/-- Output of the right guessing library. -/
def guessROut {D R : Type} [Fintype D] [DecidableEq D] [Fintype R] [DecidableEq R]
    (A : OAdv (Query D R) (Reply R) Bool) (w : A.Ω × (D → R)) : Bool :=
  ((A.comp w.1).run (guessROracle w.2) ∅).1

/-- Output of hybrid `h`. -/
def hybOut {D R : Type} [Fintype D] [DecidableEq D] [Fintype R] [DecidableEq R]
    (h : ℕ) (A : OAdv (Query D R) (Reply R) Bool) (w : A.Ω × (D → R)) : Bool :=
  ((A.comp w.1).run (hybOracle h w.2) (0, ∅)).1

/-- Guessing advantage between the left and right libraries. -/
noncomputable def advGuess {D R : Type} [Fintype D] [DecidableEq D] [Fintype R] [DecidableEq R]
    (A : OAdv (Query D R) (Reply R) Bool) : ℝ :=
  |prob (fun w : A.Ω × (D → R) => guessLOut A w = true) -
    prob (fun w : A.Ω × (D → R) => guessROut A w = true)|

/-! ## Fixed PRF reductions for Claim 10.4 -/

/-- Simulate the real MAC game (both query kinds ask the PRF oracle on the message). -/
def simReal {D R α : Type} [DecidableEq R] :
    OComp (Query D R) (Reply R) α → OComp D R α
  | .ret a => .ret a
  | .query q k =>
    match q with
    | .inl m => .query m (fun r => simReal (k (.inl r)))
    | .inr (m, t) => .query m (fun r => simReal (k (.inr (decide (t = r)))))

/-- PRF distinguisher for the real MAC library. -/
abbrev macPRFRedReal {D R : Type} [DecidableEq R]
    (A : OAdv (Query D R) (Reply R) Bool) : OAdv D R Bool where
  Ω := A.Ω
  comp ω := simReal (A.comp ω)

/-- Simulate the fake MAC game against a PRF oracle: `gettag` asks the oracle and records
the pair; `checktag` answers membership in the recorded set without querying. -/
def simFake {D R α : Type} [DecidableEq D] [DecidableEq R] :
    Finset (D × R) → OComp (Query D R) (Reply R) α → OComp D R α
  | _, .ret a => .ret a
  | T, .query q k =>
    match q with
    | .inl m => .query m (fun r => simFake (insert (m, r) T) (k (.inl r)))
    | .inr (m, t) => simFake T (k (.inr (decide ((m, t) ∈ T))))

/-- PRF distinguisher for the fake MAC library. -/
abbrev macPRFRedFake {D R : Type} [DecidableEq D] [DecidableEq R]
    (A : OAdv (Query D R) (Reply R) Bool) : OAdv D R Bool where
  Ω := A.Ω
  comp ω := simFake ∅ (A.comp ω)


end JoyOfCryptography


