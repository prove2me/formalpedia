-- Prove2me | Definitions.hex_36.hex_bf.Def_CityIndiff
-- name    : CityIndiff
-- status  : Definition
-- author  : @axhoover
-- created : 2026-12-07T21:52:56.742847+00:00
-- url     : https://prove2.me/theorems/36bfee0f-06eb-5968-a7b0-a51b37d6387e
-- title:
--   Indifferentiability: oracle programs, real/hybrid/ideal worlds, single-stage games, MD/chop/sponge constructions and simulators
-- statement:
--   The model shared by every statement of the mission. `prob` is the uniform probability over a finite type ($0$ on an empty type). `OComp Q R α` is a free monad of deterministic adaptive oracle programs with `eval` (against a function), `runS` (against a stateful oracle), `sim` (queries answered by a stateful handler that itself queries an outer oracle) and `costLE`/`depthLE` (total query cost on every path). A simulator `Sim X Y M Z` has a state type, initial state, finite random tape and a step program querying $F:M\to Z$. A distinguisher `Dist` asks construction queries `inl m` and primitive queries `inr x`. `realOut` answers with $(C^f,f)$, `idealOut` with $(F,S^F)$ and `hybOut` with $(C^{S^F},S^F)$, one simulator state threaded through all queries. `advIndiff C S D` $=|\Pr_f[\mathrm{real}]-\Pr_{F,\omega}[\mathrm{ideal}]|$ with $f$, $F$ uniform functions and $\omega$ a uniform tape. Single-stage games `Game`, adversaries `GAdv` and the fixed transformation `simAdv S A`; `probRealGame` and `probIdealGame`. Constructions: Merkle–Damgård `mdC`, chop-MD `chopC`, the sponge `sponge`; prefix-free paddings; the explicit lazily answering simulators `mdSim`, `chopSim`, `spongeSim` (log lookup; a query completing the chain of a message $m$ through logged calls gets $F(m)$, with a fresh tape value for the chopped/capacity part; otherwise the tape value). Storage auditing (RSS11): fixed-length MD, `rssStore`, `rssRespond`, two-stage adversaries `StorageAdv` and `advStorageRO`.
-- source:
--   U. Maurer, R. Renner, C. Holenstein, Indifferentiability, impossibility results on reductions, and applications to the random oracle methodology, TCC 2004, https://eprint.iacr.org/2003/161; J.-S. Coron, Y. Dodis, C. Malinaud, P. Puniya, Merkle-Damgård revisited: how to construct a hash function, CRYPTO 2005, https://cs.nyu.edu/~dodis/ps/merkle.pdf; G. Bertoni, J. Daemen, M. Peeters, G. Van Assche, On the indifferentiability of the sponge construction, EUROCRYPT 2008, https://doi.org/10.1007/978-3-540-78967-3_11; T. Ristenpart, H. Shacham, T. Shrimpton, Careful with composition: limitations of the indifferentiability framework, EUROCRYPT 2011, https://eprint.iacr.org/2011/339

import Mathlib

/-!
# Indifferentiability: composition, Merkle–Damgård and the sponge

Finite, information-theoretic, concrete-security model.

* `OComp Q R α`: deterministic adaptive oracle programs (queries `Q`, answers `R`,
  output `α`); `eval` runs one against a fixed oracle function, `runS` against a
  stateful oracle, and `sim` lets a stateful handler that itself queries an outer
  oracle answer the queries (used for simulators and for adversary transformations).
  `costLE c A n`: on every execution path the queries of `A` have total cost `≤ n`
  under the cost function `c`; `depthLE A n` is the unit-cost case.
* `prob E`: probability of `E` under the uniform distribution on a finite type.
* The **ideal primitive** is a uniformly random function `f : X → Y` (a finite table);
  the **random oracle** is a uniformly random function `F : M → Z` on a finite message
  space. A **construction** is `C : M → OComp X Y Z`.
* A **simulator** `Sim X Y M Z` is a stateful oracle program with a finite random tape
  `Ω` that answers primitive queries `x : X` with oracle access to `F`.
* A **distinguisher** `Dist X Y M Z` asks construction queries `inl m` and primitive
  queries `inr x`. Real world: `(C^f, f)`; ideal world: `(F, S^F)` with one simulator
  state threaded through all primitive queries.
-/

namespace CityIndiff

/-- Probability of an event under the uniform distribution on a finite type
(`0` if the type is empty). -/
noncomputable def prob {Ω : Type*} [Fintype Ω] (E : Ω → Prop) : ℝ := by
  classical
  exact ((Finset.univ.filter E).card : ℝ) / (Fintype.card Ω : ℝ)

/-! ## Oracle programs -/

/-- Deterministic adaptive oracle programs. -/
inductive OComp (Q R α : Type) : Type
  | ret : α → OComp Q R α
  | query : Q → (R → OComp Q R α) → OComp Q R α

namespace OComp

variable {Q R α β : Type}

/-- Sequential composition. -/
def bind : OComp Q R α → (α → OComp Q R β) → OComp Q R β
  | ret a, g => g a
  | query q k, g => query q (fun r => (k r).bind g)

/-- Apply a function to the output. -/
def map (g : α → β) (c : OComp Q R α) : OComp Q R β := c.bind (fun a => ret (g a))

/-- Run against a fixed oracle function. -/
def eval (O : Q → R) : OComp Q R α → α
  | ret a => a
  | query q k => eval O (k (O q))

/-- Run against a stateful oracle `O`; returns the output and the final state. -/
def runS {S : Type} (O : S → Q → R × S) : OComp Q R α → S → α × S
  | ret a, s => (a, s)
  | query q k, s => runS O (k (O s q).1) (O s q).2

/-- Answer the queries of a program by a stateful handler `h` that may itself query an
outer oracle (with queries `Q'` and answers `R'`). -/
def sim {Q' R' S : Type} (h : S → Q → OComp Q' R' (R × S)) :
    OComp Q R α → S → OComp Q' R' (α × S)
  | ret a, s => ret (a, s)
  | query q k, s => (h s q).bind (fun rs => sim h (k rs.1) rs.2)

/-- On every execution path, the total cost of the queries (query `q` costs `c q`)
is at most `n`. -/
def costLE (c : Q → ℕ) : OComp Q R α → ℕ → Prop
  | ret _, _ => True
  | query q k, n => c q ≤ n ∧ ∀ r, costLE c (k r) (n - c q)

/-- On every execution path at most `n` queries are made. -/
def depthLE (A : OComp Q R α) (n : ℕ) : Prop := A.costLE (fun _ => 1) n

end OComp

/-! ## The indifferentiability game -/

/-- A simulator for a primitive `X → Y`, with oracle access to a random oracle
`M → Z`: state type `St`, initial state `init`, finite random tape `Ω`, and the
program `step ω st x` answering a primitive query `x` in state `st`. -/
structure Sim (X Y M Z : Type) where
  St : Type
  Ω : Type
  [fintypeΩ : Fintype Ω]
  init : St
  step : Ω → St → X → OComp M Z (Y × St)

attribute [instance] Sim.fintypeΩ

/-- Distinguishers: construction queries `inl m`, primitive queries `inr x`. -/
abbrev Dist (X Y M Z : Type) := OComp (M ⊕ X) (Z ⊕ Y) Bool

variable {X Y M Z : Type}

/-- The real-world oracle: construction queries answered by `C^f`, primitive queries
by `f`. -/
def realO (C : M → OComp X Y Z) (f : X → Y) : M ⊕ X → Z ⊕ Y
  | .inl m => .inl ((C m).eval f)
  | .inr x => .inr (f x)

/-- Output of `D` in the real world with primitive `f`. -/
def realOut (C : M → OComp X Y Z) (D : Dist X Y M Z) (f : X → Y) : Bool :=
  D.eval (realO C f)

/-- The ideal-world handler with simulator tape `ω`: construction queries are forwarded
to the random oracle, primitive queries are answered by the simulator (stateful). -/
def simH (S : Sim X Y M Z) (ω : S.Ω) : S.St → M ⊕ X → OComp M Z ((Z ⊕ Y) × S.St)
  | st, .inl m => .query m (fun z => .ret (.inl z, st))
  | st, .inr x => (S.step ω st x).map (fun p => (.inr p.1, p.2))

/-- Output of `D` in the ideal world with random oracle `F` and simulator tape `ω`;
the simulator starts in `S.init` and its state is kept across all queries. -/
def idealOut (S : Sim X Y M Z) (D : Dist X Y M Z) (F : M → Z) (ω : S.Ω) : Bool :=
  ((D.sim (simH S ω) S.init).eval F).1

/-- The hybrid handler: as `simH`, but construction queries are answered by running the
construction `C` with its primitive calls answered by the same (stateful) simulator. -/
def hybH (C : M → OComp X Y Z) (S : Sim X Y M Z) (ω : S.Ω) :
    S.St → M ⊕ X → OComp M Z ((Z ⊕ Y) × S.St)
  | st, .inl m => ((C m).sim (S.step ω) st).map (fun p => (.inl p.1, p.2))
  | st, .inr x => (S.step ω st x).map (fun p => (.inr p.1, p.2))

/-- Output of `D` in the hybrid world `(C^{S^F}, S^F)`. -/
def hybOut (C : M → OComp X Y Z) (S : Sim X Y M Z) (D : Dist X Y M Z) (F : M → Z)
    (ω : S.Ω) : Bool :=
  ((D.sim (hybH C S ω) S.init).eval F).1

section Adv

variable [Fintype X] [DecidableEq X] [Fintype Y] [Fintype M] [DecidableEq M] [Fintype Z]

/-- Indifferentiability advantage of `D` against construction `C` and simulator `S`:
`|Pr_f[D^{C^f, f} = 1] - Pr_{F, ω}[D^{F, S^F} = 1]|`, with `f : X → Y` and
`F : M → Z` uniformly random functions and `ω` a uniform simulator tape. -/
noncomputable def advIndiff (C : M → OComp X Y Z) (S : Sim X Y M Z) (D : Dist X Y M Z) : ℝ :=
  |prob (fun f : X → Y => realOut C D f = true) -
    prob (fun p : (M → Z) × S.Ω => idealOut S D p.1 p.2 = true)|

end Adv

/-! ## Single-stage games and composition -/

/-- A single-stage game: finite coins `Ω`; the program `run ω` queries the hash
(`inl m`, answer `inl z`) and invokes the adversary (`inr g`, answer `inr a`). -/
structure Game (M Z GQ GR : Type) where
  Ω : Type
  [fintypeΩ : Fintype Ω]
  run : Ω → OComp (M ⊕ GQ) (Z ⊕ GR) Bool

attribute [instance] Game.fintypeΩ

/-- A single-stage game adversary with oracle interface `Q → R`: one state `St`
(initially `init`) kept across all of its invocations, finite coins `Ω`, and the
program `step ω st g` answering the game's call `g`. -/
structure GAdv (Q R GQ GR : Type) where
  St : Type
  Ω : Type
  [fintypeΩ : Fintype Ω]
  init : St
  step : Ω → St → GQ → OComp Q R (GR × St)

attribute [instance] GAdv.fintypeΩ

variable {GQ GR : Type}

/-- The game in the real world: hash queries answered by `C^f`; the adversary has the
oracle `(C^f, f)`. -/
def realGameOut (C : M → OComp X Y Z) (G : Game M Z GQ GR)
    (A : GAdv (M ⊕ X) (Z ⊕ Y) GQ GR) (f : X → Y) (ωg : G.Ω) (ωa : A.Ω) : Bool :=
  ((G.run ωg).runS
    (fun st q => match q with
      | .inl m => (.inl ((C m).eval f), st)
      | .inr g => ((.inr ((A.step ωa st g).eval (realO C f)).1),
          ((A.step ωa st g).eval (realO C f)).2))
    A.init).1

/-- The game in the random-oracle model: hash queries answered by `F`; the adversary
`B` has the oracle `F`. -/
def idealGameOut (G : Game M Z GQ GR) (B : GAdv M Z GQ GR) (F : M → Z) (ωg : G.Ω)
    (ωb : B.Ω) : Bool :=
  ((G.run ωg).runS
    (fun st q => match q with
      | .inl m => (.inl (F m), st)
      | .inr g => (.inr ((B.step ωb st g).eval F).1, ((B.step ωb st g).eval F).2))
    B.init).1

/-- The fixed adversary transformation `A ↦ A^S`: run `A`, forwarding its hash queries
to the random oracle and answering its primitive queries by the simulator `S`, whose
state is kept across all invocations. -/
def simAdv (S : Sim X Y M Z) (A : GAdv (M ⊕ X) (Z ⊕ Y) GQ GR) : GAdv M Z GQ GR where
  St := A.St × S.St
  Ω := A.Ω × S.Ω
  init := (A.init, S.init)
  step ω st g := ((A.step ω.1 st.1 g).sim (simH S ω.2) st.2).map
    (fun p => (p.1.1, (p.1.2, p.2)))

section GameProb

variable [Fintype X] [DecidableEq X] [Fintype Y] [Fintype M] [DecidableEq M] [Fintype Z]

/-- `Pr[G^{C^f}(A^{C^f, f}) = 1]` over a uniform primitive `f` and uniform coins. -/
noncomputable def probRealGame (C : M → OComp X Y Z) (G : Game M Z GQ GR)
    (A : GAdv (M ⊕ X) (Z ⊕ Y) GQ GR) : ℝ :=
  prob (fun p : (X → Y) × G.Ω × A.Ω => realGameOut C G A p.1 p.2.1 p.2.2 = true)

/-- `Pr[G^F(B^F) = 1]` over a uniform random oracle `F` and uniform coins. -/
noncomputable def probIdealGame (G : Game M Z GQ GR) (B : GAdv M Z GQ GR) : ℝ :=
  prob (fun p : (M → Z) × G.Ω × B.Ω => idealGameOut G B p.1 p.2.1 p.2.2 = true)

end GameProb

/-! ## Logs of a lazily answering simulator -/

/-- The value stored under key `k` in an association list (first match). -/
def logFind {K V : Type} [DecidableEq K] : List (K × V) → K → Option V
  | [], _ => none
  | e :: es, k => if e.1 = k then some e.2 else logFind es k

/-! ## Merkle–Damgård -/

section MD

variable {S B : Type}

/-- Iterate the compression oracle `(s, x) ↦ s'` over a block list, starting at `s`. -/
def chain : List B → S → OComp (S × B) S S
  | [], s => .ret s
  | x :: xs, s => .query (s, x) (fun s' => chain xs s')

/-- Merkle–Damgård with initial value `iv` and padding `pad`: `H^f(m) = chain (pad m) iv`. -/
def mdC (iv : S) (pad : M → List B) (m : M) : OComp (S × B) S S := chain (pad m) iv

/-- chop-MD: the state is `Z × T` and the output is the `Z`-part of the final state. -/
def chopC {T : Type} (iv : Z × T) (pad : M → List B) (m : M) : OComp ((Z × T) × B) (Z × T) Z :=
  (chain (pad m) iv).map Prod.fst

/-- Cost of a distinguisher query against an MD-type construction: `|pad m|`
compression calls for a construction query, `1` for a primitive query. -/
def mdCost {X' : Type} (pad : M → List B) : M ⊕ X' → ℕ :=
  Sum.elim (fun m => (pad m).length) (fun _ => 1)

/-- A padding is prefix-free: `pad m` is a prefix of `pad m'` only if `m = m'`. -/
def PrefixFree (pad : M → List B) : Prop := ∀ m m', pad m <+: pad m' → m = m'

variable [DecidableEq S] [DecidableEq B]

/-- Follow a block list from state `s` through the logged compression calls. -/
def mdWalk (log : List ((S × B) × S)) : List B → S → Option S
  | [], s => some s
  | x :: xs, s => (logFind log (s, x)).bind (mdWalk log xs)

/-- The query `q = (s, x)` completes the chain of message `m` in `log`: following all but
the last block of `pad m` from `iv` through the log reaches `s`, and `x` is the last block. -/
def MDCompletes (log : List ((S × B) × S)) (iv : S) (pad : M → List B) (m : M)
    (q : S × B) : Prop :=
  mdWalk log (pad m).dropLast iv = some q.1 ∧ (pad m).getLast? = some q.2

variable [Fintype S] [Fintype B]

/-- **The CDMP05 simulator for prefix-free MD.** State: the log of answered queries.
Tape: a function `ρ : S × B → S`. On a query `q`: a logged query gets its logged answer;
a query completing the chain of some message `m` gets `F(m)` (one oracle query);
any other query gets `ρ q`. The answer is logged. -/
noncomputable def mdSim (iv : S) (pad : M → List B) : Sim (S × B) S M S where
  St := List ((S × B) × S)
  Ω := S × B → S
  init := []
  step ρ log q := by
    classical
    exact match logFind log q with
      | some y => .ret (y, log)
      | none =>
        if h : ∃ m, MDCompletes log iv pad m q then
          .query (Classical.choose h) (fun z => .ret (z, log ++ [(q, z)]))
        else .ret (ρ q, log ++ [(q, ρ q)])

/-- **The CDMP05 simulator for chop-MD.** As `mdSim`, on states `Z × T`; a query completing
the chain of `m` is answered `(F(m), (ρ q).2)`: the random-oracle value with a fresh
chopped part. -/
noncomputable def chopSim {T : Type} [DecidableEq Z] [DecidableEq T] [Fintype Z] [Fintype T]
    (iv : Z × T) (pad : M → List B) : Sim ((Z × T) × B) (Z × T) M Z where
  St := List (((Z × T) × B) × (Z × T))
  Ω := (Z × T) × B → Z × T
  init := []
  step ρ log q := by
    classical
    exact match logFind log q with
      | some y => .ret (y, log)
      | none =>
        if h : ∃ m, MDCompletes log iv pad m q then
          .query (Classical.choose h) (fun z => .ret ((z, (ρ q).2), log ++ [(q, (z, (ρ q).2))]))
        else .ret (ρ q, log ++ [(q, ρ q)])

end MD

/-! ## Plain MD on unpadded block messages -/

/-- Nonempty messages of at most `ℓ` blocks. -/
abbrev Msg (B : Type) (ℓ : ℕ) : Type := Σ n : Fin ℓ, (Fin (n.val + 1) → B)

/-- The blocks of a message. -/
def Msg.toList {B : Type} {ℓ : ℕ} (x : Msg B ℓ) : List B := List.ofFn x.2

/-! ## The sponge -/

section Sponge

variable {A Cp : Type} [AddCommGroup A] [Zero Cp]

/-- Absorb a block list into the state `(outer, inner)` and output the outer part:
each block `p` is added to the outer part and the primitive is applied. -/
def absorb : List A → A × Cp → OComp (A × Cp) (A × Cp) A
  | [], s => .ret s.1
  | p :: ps, s => .query (s.1 + p, s.2) (fun s' => absorb ps s')

/-- The sponge with padding `pad`, rate part `A`, capacity part `Cp`, one output block:
`H^f(m) = absorb (pad m) (0, 0)`. -/
def sponge (pad : M → List A) (m : M) : OComp (A × Cp) (A × Cp) A := absorb (pad m) (0, 0)

/-- Cost of a distinguisher query against the sponge: `|pad m|` primitive calls for a
construction query, `1` for a primitive query. -/
def spongeCost (pad : M → List A) : M ⊕ (A × Cp) → ℕ :=
  Sum.elim (fun m => (pad m).length) (fun _ => 1)

variable [DecidableEq A] [DecidableEq Cp]

/-- Follow a block list from state `s` through the logged primitive calls. -/
def spongeWalk (log : List ((A × Cp) × (A × Cp))) : List A → A × Cp → Option (A × Cp)
  | [], s => some s
  | p :: ps, s => (logFind log (s.1 + p, s.2)).bind (spongeWalk log ps)

/-- The query `s` completes the absorption of message `m` in `log`: following all but the
last block of `pad m` from `(0, 0)` reaches `s'`, and `s = (s'.1 + x, s'.2)` for the last
block `x` of `pad m`. -/
def SpongeCompletes (log : List ((A × Cp) × (A × Cp))) (pad : M → List A) (m : M)
    (s : A × Cp) : Prop :=
  ∃ s', spongeWalk log (pad m).dropLast (0, 0) = some s' ∧
    ∃ x, (pad m).getLast? = some x ∧ (s'.1 + x, s'.2) = s

variable [Fintype A] [Fintype Cp]

/-- **The BDPV08 sponge simulator.** State: the log of answered queries. Tape: a
function `ρ` on states. On a query `s`: a logged query gets its logged answer; a query
completing the absorption of some message `m` gets `(F(m), (ρ s).2)` (one oracle query:
the outer part is the random-oracle value, the inner part fresh); any other query gets
`ρ s`. The answer is logged. -/
noncomputable def spongeSim (pad : M → List A) : Sim (A × Cp) (A × Cp) M A where
  St := List ((A × Cp) × (A × Cp))
  Ω := A × Cp → A × Cp
  init := []
  step ρ log s := by
    classical
    exact match logFind log s with
      | some y => .ret (y, log)
      | none =>
        if h : ∃ m, SpongeCompletes log pad m s then
          .query (Classical.choose h) (fun z => .ret ((z, (ρ s).2), log ++ [(s, (z, (ρ s).2))]))
        else .ret (ρ s, log ++ [(s, ρ s)])

end Sponge

/-! ## A multi-stage game: hash-based storage auditing (RSS11) -/

section Storage

variable {S B : Type}

/-- The message `file ‖ c` of `k + 1` blocks. -/
def fileMsg {k : ℕ} (file : Fin k → B) (c : B) : Fin (k + 1) → B := Fin.snoc file c

/-- Fixed-length Merkle–Damgård on `k + 1`-block messages. -/
def fixedMD (iv : S) {k : ℕ} (m : Fin (k + 1) → B) : OComp (S × B) S S :=
  chain (List.ofFn m) iv

/-- Real-world storage stage: compute and keep only the chaining value after the file. -/
def rssStore (iv : S) {k : ℕ} (file : Fin k → B) : OComp (S × B) S S :=
  chain (List.ofFn file) iv

/-- Real-world response stage: one compression call on the stored chaining value. -/
def rssRespond (st : S) (c : B) : OComp (S × B) S S := .query (st, c) .ret

/-- A two-stage storage adversary in the random-oracle model with state type `St`:
coins `Ω` shared by both stages; `store ω file` (any number of oracle queries) outputs
the state; `respond ω st c` answers challenge `c` from the state alone. -/
structure StorageAdv (k : ℕ) (B S St : Type) where
  Ω : Type
  [fintypeΩ : Fintype Ω]
  store : Ω → (Fin k → B) → OComp (Fin (k + 1) → B) S St
  respond : Ω → St → B → OComp (Fin (k + 1) → B) S S

attribute [instance] StorageAdv.fintypeΩ

/-- The adversary passes the audit for every challenge, with random oracle `H`. -/
def storageWin {k : ℕ} {St : Type} (Bd : StorageAdv k B S St) (H : (Fin (k + 1) → B) → S)
    (ω : Bd.Ω) (file : Fin k → B) : Prop :=
  ∀ c, (Bd.respond ω ((Bd.store ω file).eval H) c).eval H = H (fileMsg file c)

/-- Probability, over coins, a uniform random oracle and a uniform file, that the
adversary passes every challenge. -/
noncomputable def advStorageRO [Fintype S] [Fintype B] [DecidableEq B] {k : ℕ} {St : Type}
    (Bd : StorageAdv k B S St) : ℝ :=
  prob (fun p : Bd.Ω × ((Fin (k + 1) → B) → S) × (Fin k → B) => storageWin Bd p.2.1 p.1 p.2.2)

end Storage

end CityIndiff


