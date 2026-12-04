-- Prove2me | Definitions.hex_3c.hex_3b.Def_CityITPIR
-- name    : CityITPIR
-- status  : Definition
-- author  : @axhoover
-- created : 2026-12-03T03:58:58.452329+00:00
-- url     : https://prove2.me/theorems/3c3bd5eb-9ccd-55b2-801e-e8c495c27cac
-- title:
--   Information-theoretic PIR schemes (one-round, multi-server)
-- statement:
--   A one-round private information retrieval (PIR) scheme in the sense of Chor, Goldreich, Kushilevitz and Sudan. The database is $x : I \to \{0,1\}$, replicated on servers $s \in S$. To read index $i$, the user samples $\omega \in \Omega$ uniformly, sends query $q_s = \mathrm{query}(i,\omega,s) \in Q_s$ to each server $s$, which answers $\mathrm{answer}(s, q_s, x) \in A_s$; the user outputs $\mathrm{recon}(i,\omega,(a_s)_s)$.
--
--   - **Correct**: the user outputs $x_i$ for every database $x$, index $i$ and randomness $\omega$ (perfect correctness).
--   - **Private**: for every server $s$ and indices $i,i'$, the query sent to $s$ has the same distribution under uniform $\omega$ whether the user reads $i$ or $i'$ (perfect privacy against each single server).
--   - **commBits**: total communication $\sum_s (\lceil \log_2 |Q_s| \rceil + \lceil \log_2 |A_s| \rceil)$.
-- source:
--   Chor–Goldreich–Kushilevitz–Sudan, Private Information Retrieval, J. ACM 45(6) 1998; Dvir–Gopi, 2-Server PIR with sub-polynomial communication, https://arxiv.org/abs/1407.6692, Definition 1.1

import Mathlib

/-!
# Information-theoretic private information retrieval (shared model)

A one-round PIR scheme in the sense of Chor, Goldreich, Kushilevitz and Sudan
(CGKS95; J. ACM 1998), as in Dvir–Gopi (arXiv:1407.6692, Definition 1.1):
the database is `x : I → Bool` (an `n`-bit database when `I = Fin n`), replicated on the
servers `s : S`. To read index `i`, the user samples `ω : Ω` uniformly, sends the query
`query i ω s : Q s` to server `s`, which replies `answer s (query i ω s) x : A s`; the user
outputs `recon i ω (answers)`.

* `Correct`: the user always outputs `x i` (perfect correctness, for every `ω`).
* `Private`: for every server `s`, the distribution of the query sent to `s` (over a uniform
  `ω`) does not depend on `i` (perfect privacy against each single server).
* `commBits`: total communication, counted as `⌈log₂ |Q s|⌉ + ⌈log₂ |A s|⌉` bits per server,
  summed over the servers.

Statements about arbitrary schemes require `Nonempty Ω` (otherwise `Correct` and `Private`
hold vacuously); concrete schemes have nonempty randomness by construction.
-/

namespace CityITPIR

/-- A one-round PIR scheme with servers `S`, database index set `I`, user randomness `Ω`,
query alphabets `Q s` and answer alphabets `A s`. -/
structure Scheme (S I Ω : Type) (Q A : S → Type) where
  /-- The query sent to server `s` when reading index `i` with randomness `ω`. -/
  query : I → Ω → (s : S) → Q s
  /-- The answer of server `s` to query `q` on database `x`. -/
  answer : (s : S) → Q s → (I → Bool) → A s
  /-- The user's output from the index, its randomness, and all answers. -/
  recon : I → Ω → ((s : S) → A s) → Bool

namespace Scheme

variable {S I Ω : Type} {Q A : S → Type}

/-- The user's output when reading index `i` of database `x` with randomness `ω`. -/
def output (P : Scheme S I Ω Q A) (x : I → Bool) (i : I) (ω : Ω) : Bool :=
  P.recon i ω fun s => P.answer s (P.query i ω s) x

/-- Perfect correctness: the user outputs `x i` for every database, index and randomness. -/
def Correct (P : Scheme S I Ω Q A) : Prop :=
  ∀ (x : I → Bool) (i : I) (ω : Ω), P.output x i ω = x i

/-- Perfect privacy against each single server: for uniform `ω`, the query sent to server `s`
has the same distribution for every index `i`. -/
def Private [Fintype Ω] [∀ s, DecidableEq (Q s)] (P : Scheme S I Ω Q A) : Prop :=
  ∀ (s : S) (i i' : I) (q : Q s),
    (Finset.univ.filter fun ω => P.query i ω s = q).card =
      (Finset.univ.filter fun ω => P.query i' ω s = q).card

/-- Total communication in bits: `∑_s (⌈log₂ |Q s|⌉ + ⌈log₂ |A s|⌉)`. -/
def commBits [Fintype S] [∀ s, Fintype (Q s)] [∀ s, Fintype (A s)]
    (_P : Scheme S I Ω Q A) : ℕ :=
  ∑ s, (Nat.clog 2 (Fintype.card (Q s)) + Nat.clog 2 (Fintype.card (A s)))

end Scheme

/-! ### Sanity checks -/

/-- The trivial one-server scheme (the server sends the whole database) is correct. -/
example (n : ℕ) :
    (Scheme.mk (S := Unit) (I := Fin n) (Ω := Unit) (Q := fun _ => Unit)
      (A := fun _ => Fin n → Bool) (fun _ _ _ => ()) (fun _ _ x => x)
      (fun i _ a => a () i)).Correct := by
  intro x i ω
  rfl

end CityITPIR


