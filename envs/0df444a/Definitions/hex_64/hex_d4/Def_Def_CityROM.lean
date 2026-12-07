-- Prove2me | Definitions.hex_64.hex_d4.Def_Def_CityROM
-- name    : Def_CityROM
-- status  : Definition
-- author  : @axhoover
-- created : 2026-12-07T21:46:29.792514+00:00
-- url     : https://prove2.me/theorems/64d484d0-b0bd-597f-ac7b-ce7815b7e8f4
-- title:
--   Random oracles, oracle algorithms, Bellare–Rogaway encryption and Merkle puzzles
-- statement:
--   The model shared by every statement of the mission. Probabilities are normalized counts over finite types ($\Pr$, $0$ on an empty type). An oracle algorithm is a finite tree of adaptive queries (`OComp`), run against a fixed function (`eval`, the eagerly sampled random oracle) or a stateful oracle (`run`); `NumQ`/`Bounded` bound the number of queries on every path, and `lazy` is the lazily sampled oracle with a table and a uniform tape. Adversaries have finite coins and are otherwise unbounded.
--
--   On top of this the file defines the collision, preimage and second-preimage games; the PRF game for $F(k,x)=H(k,x)$; hiding and binding for $\mathrm{Com}(m;r)=H(m,r)$; trapdoor function families with correctness and the one-wayness advantage; the Bellare–Rogaway schemes $(f(r),G(r)+x)$ (IND-CPA game) and $(f(r),G(r)+x,H(r,x))$ (IND-CCA2 game, challenge refused by the decryption oracle) together with their fixed reductions `cpaRed` and `ccaRed` (the latter answers decryption queries with a plaintext extractor over the logged $H$-queries and never uses the trapdoor); and Merkle puzzles (Alice's message, Bob's match, the transcript, the agreement probability and the eavesdropper's success probability).
--
--   **Formalization Note** Probabilities are normalized counts over finite types (`prob`, $0$ on an empty type); the random oracle is a uniform element of the finite function type. Query bounds hold on every path of the adversary's oracle tree, counted with repetition; adversaries are otherwise unbounded with finite coins.
-- source:
--   M. Bellare, P. Rogaway, Random oracles are practical: a paradigm for designing efficient protocols, ACM CCS 1993, https://doi.org/10.1145/168588.168596 (author copy https://cseweb.ucsd.edu/~mihir/papers/ro.pdf); D. Boneh, V. Shoup, A Graduate Course in Applied Cryptography, https://toc.cryptobook.us/; R. C. Merkle, Secure communications over insecure channels, CACM 21(4), 1978, https://doi.org/10.1145/359460.359473; B. Barak, M. Mahmoody-Ghidary, Merkle puzzles are optimal, CRYPTO 2009, https://eprint.iacr.org/2008/032, §1 (the scheme in the random-oracle model)

import Mathlib

/-!
# Random-oracle basics, Bellare–Rogaway 1993 encryption, and Merkle puzzles

* A random oracle `H : D → R` (finite `D`, `R`) is a uniformly random function, sampled
  *eagerly* as a uniform element of the finite type `D → R`. `OComp.lazy` is the lazy
  sampler (a table filled with fresh answers read from a uniform tape), used only to state
  the eager/lazy equivalence.
* Oracle algorithms are a free monad `OComp` with adaptive queries. `OComp.NumQ p c n` says
  that on *every* path of `c` (for all oracle answers) at most `n` queries satisfying `p`
  are made; `OComp.Bounded` counts all queries.
* Probabilities are uniform averages over finite types (`prob`, `0` on an empty type).
  Adversaries are computationally unbounded with finite coin sets; information-theoretic
  statements bound them only by their number of oracle queries.
* Contents: collision / preimage / second-preimage games; the PRF `F(k, x) = H(k, x)`;
  the commitment `Com(m; r) = H(m, r)`; trapdoor permutations and one-wayness; the
  Bellare–Rogaway schemes `(f(r), G(r) + x)` (IND-CPA) and `(f(r), G(r) + x, H(r, x))`
  (IND-CCA2) with their fixed reductions `cpaRed`, `ccaRed`; Merkle puzzles.
-/

namespace CityROM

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

variable {Q R α : Type}

/-- Run against a fixed function oracle `H` (eager random oracle, once `H` is sampled). -/
def eval (H : Q → R) : OComp Q R α → α
  | .ret a => a
  | .query x k => eval H (k (H x))

/-- Run against a stateful oracle `O`; returns the result and the final state. -/
def run {S : Type} (O : S → Q → R × S) : OComp Q R α → S → α × S
  | .ret a, s => (a, s)
  | .query x k, s => run O (k (O s x).1) (O s x).2

/-- `NumQ p c n`: on every path of `c` (for all oracle answers), at most `n` queries `x`
with `p x = true` are made. -/
def NumQ (p : Q → Bool) : OComp Q R α → ℕ → Prop
  | .ret _, _ => True
  | .query x k, n =>
    if p x then 0 < n ∧ ∀ r, NumQ p (k r) (n - 1) else ∀ r, NumQ p (k r) n

/-- At most `n` oracle queries (counted with repetition) on every path. -/
def Bounded (c : OComp Q R α) (n : ℕ) : Prop := NumQ (fun _ => true) c n

/-- **Lazy sampling.** The oracle keeps a table `L` of answered queries; a repeated query
is answered from the table, a fresh one with the next unused entry of the tape
`t : Fin m → R` (the `i`-th fresh query gets `t i`; `default` once the tape is used up). -/
def lazy [DecidableEq Q] [Inhabited R] {m : ℕ} (t : Fin m → R) :
    OComp Q R α → List (Q × R) → α
  | .ret a, _ => a
  | .query x k, L =>
    match L.lookup x with
    | some r => lazy t (k r) L
    | none =>
      let r := if h : L.length < m then t ⟨L.length, h⟩ else default
      lazy t (k r) (L ++ [(x, r)])

end OComp

/-- An oracle adversary with finite coins `Ω`, input `I`, queries `Q`, answers `R` and
output `α`. -/
structure OAdv (I Q R α : Type) where
  Ω : Type
  [fintypeΩ : Fintype Ω]
  comp : Ω → I → OComp Q R α

attribute [instance] OAdv.fintypeΩ

/-- On every coin value and input, at most `n` queries satisfying `p` on every path. -/
def OAdv.NumQ {I Q R α : Type} (A : OAdv I Q R α) (p : Q → Bool) (n : ℕ) : Prop :=
  ∀ ω i, (A.comp ω i).NumQ p n

/-- On every coin value and input, at most `n` queries in total on every path. -/
def OAdv.Bounded {I Q R α : Type} (A : OAdv I Q R α) (n : ℕ) : Prop :=
  ∀ ω i, (A.comp ω i).Bounded n

/-! ## Collisions, preimages, second preimages -/

section Basic

variable {D R : Type} [Fintype D] [Fintype R] [DecidableEq D] [DecidableEq R]

/-- Collision probability: `A^H` outputs `(x, x')` with `x ≠ x'` and `H x = H x'`, for a
uniform random `H : D → R`. -/
noncomputable def advColl (A : OAdv Unit D R (D × D)) : ℝ :=
  prob (fun w : A.Ω × (D → R) =>
    ((A.comp w.1 ()).eval w.2).1 ≠ ((A.comp w.1 ()).eval w.2).2 ∧
      w.2 ((A.comp w.1 ()).eval w.2).1 = w.2 ((A.comp w.1 ()).eval w.2).2)

/-- Preimage probability: on a uniform target `y ∈ R` independent of `H`, `A^H(y)`
outputs `x` with `H x = y`. -/
noncomputable def advPre (A : OAdv R D R D) : ℝ :=
  prob (fun w : A.Ω × (D → R) × R => w.2.1 ((A.comp w.1 w.2.2).eval w.2.1) = w.2.2)

/-- Second-preimage probability: on a uniform `x₀ ∈ D`, `A^H(x₀)` outputs `x ≠ x₀` with
`H x = H x₀`. -/
noncomputable def advSec (A : OAdv D D R D) : ℝ :=
  prob (fun w : A.Ω × (D → R) × D =>
    (A.comp w.1 w.2.2).eval w.2.1 ≠ w.2.2 ∧
      w.2.1 ((A.comp w.1 w.2.2).eval w.2.1) = w.2.1 w.2.2)

end Basic

/-! ## The random-oracle PRF `F(k, x) = H(k, x)` -/

section PRF

variable {K X Y : Type} [Fintype K] [Fintype X] [Fintype Y] [DecidableEq K] [DecidableEq X]

/-- Oracle of the PRF game: `.inl x` is a PRF query, `.inr (k', x)` a random-oracle query.
In the real world (`b = false`) PRF queries are answered `H(k, x)`, in the ideal world
(`b = true`) by an independent uniform `ρ : X → Y`; `H` queries are answered by `H`. -/
def prfO (H : K × X → Y) (k : K) (ρ : X → Y) (b : Bool) : X ⊕ (K × X) → Y
  | .inl x => if b then ρ x else H (k, x)
  | .inr p => H p

/-- PRF advantage of `A` in the ROM, over coins `(ω, k, H, ρ)`, all uniform. -/
noncomputable def advPRF (A : OAdv Unit (X ⊕ (K × X)) Y Bool) : ℝ :=
  |prob (fun w : A.Ω × K × (K × X → Y) × (X → Y) =>
      (A.comp w.1 ()).eval (prfO w.2.2.1 w.2.1 w.2.2.2 false) = true) -
    prob (fun w : A.Ω × K × (K × X → Y) × (X → Y) =>
      (A.comp w.1 ()).eval (prfO w.2.2.1 w.2.1 w.2.2.2 true) = true)|

end PRF

/-! ## The random-oracle commitment `Com(m; r) = H(m, r)` -/

section Commit

variable {M Rn C : Type} [Fintype M] [Fintype Rn] [Fintype C] [DecidableEq M] [DecidableEq Rn]
  [DecidableEq C]

/-- Hiding advantage for fixed messages `m₀, m₁`: `A^H` receives `H(m_b, r)` for uniform
`r ∈ Rn` and uniform `H : M × Rn → C`. -/
noncomputable def advHide (m₀ m₁ : M) (A : OAdv C (M × Rn) C Bool) : ℝ :=
  |prob (fun w : A.Ω × (M × Rn → C) × Rn =>
      (A.comp w.1 (w.2.1 (m₀, w.2.2))).eval w.2.1 = true) -
    prob (fun w : A.Ω × (M × Rn → C) × Rn =>
      (A.comp w.1 (w.2.1 (m₁, w.2.2))).eval w.2.1 = true)|

/-- Binding: `A^H` outputs two openings `(m, r)`, `(m', r')` with `m ≠ m'` and
`H(m, r) = H(m', r')`. -/
noncomputable def advBind (A : OAdv Unit (M × Rn) C ((M × Rn) × (M × Rn))) : ℝ :=
  prob (fun w : A.Ω × (M × Rn → C) =>
    ((A.comp w.1 ()).eval w.2).1.1 ≠ ((A.comp w.1 ()).eval w.2).2.1 ∧
      w.2 ((A.comp w.1 ()).eval w.2).1 = w.2 ((A.comp w.1 ()).eval w.2).2)

end Commit

/-! ## Trapdoor permutations -/

/-- A trapdoor function family on a finite domain `X`: key-generation coins `g` give a
public key `key g` and a trapdoor `td g`; `f k` is the forward map and `inv t` the inverse
with trapdoor `t`. -/
structure TDP (X : Type) where
  G : Type
  [fintypeG : Fintype G]
  [nonemptyG : Nonempty G]
  K : Type
  T : Type
  key : G → K
  td : G → T
  f : K → X → X
  inv : T → X → X

attribute [instance] TDP.fintypeG TDP.nonemptyG

/-- Correct inversion (on a finite domain this makes every `f (key g)` a permutation). -/
def TDP.Correct {X : Type} (P : TDP X) : Prop :=
  ∀ (g : P.G) (x : X), P.inv (P.td g) (P.f (P.key g) x) = x

/-- An inverter with finite coins: on a public key and `y` it outputs a point of `X`. -/
structure Inverter (K X : Type) where
  Ω : Type
  [fintypeΩ : Fintype Ω]
  run : Ω → K → X → X

attribute [instance] Inverter.fintypeΩ

/-- One-wayness advantage: `Pr[f_k(I(k, f_k(x))) = f_k(x)]` for `k` from key generation
and uniform `x ∈ X` (any preimage counts). -/
noncomputable def advOW {X : Type} [Fintype X] (P : TDP X) (I : Inverter P.K X) : ℝ :=
  prob (fun w : I.Ω × P.G × X =>
    P.f (P.key w.2.1) (I.run w.1 (P.key w.2.1) (P.f (P.key w.2.1) w.2.2)) =
      P.f (P.key w.2.1) w.2.2)

/-! ## Bellare–Rogaway 1993: IND-CPA scheme `E(x; r) = (f(r), G(r) + x)` -/

section BRCPA

variable {X M : Type} [Fintype X] [DecidableEq X] [AddCommGroup M] [Fintype M] [DecidableEq M]

/-- Queries of a CPA adversary: the challenge `(m₀, m₁)` or a random-oracle query `G(r)`. -/
inductive CQ (X M : Type)
  | chal (m₀ m₁ : M)
  | g (r : X)

/-- Answers: the challenge ciphertext (`none` after the first challenge) or a `G` value. -/
inductive CA (X M : Type)
  | ct (c : Option (X × M))
  | gv (v : M)

/-- IND-CPA oracle for public key `k`, random oracle `G : X → M`, encryption coins `r` and
bit `b`. State = whether the challenge was issued. The first challenge query gets
`(f_k(r), G(r) + m_b)`. -/
def cpaO (P : TDP X) (k : P.K) (G : X → M) (r : X) (b : Bool) :
    Bool → CQ X M → CA X M × Bool
  | false, .chal m₀ m₁ => (.ct (some (P.f k r, G r + if b then m₁ else m₀)), true)
  | true, .chal _ _ => (.ct none, true)
  | s, .g x => (.gv (G x), s)

/-- Output of the IND-CPA game with bit `b` on coins `(ω, key coins, r, G)`. -/
def cpaOut (P : TDP X) (A : OAdv P.K (CQ X M) (CA X M) Bool) (b : Bool)
    (w : A.Ω × P.G × X × (X → M)) : Bool :=
  ((A.comp w.1 (P.key w.2.1)).run (cpaO P (P.key w.2.1) w.2.2.2 w.2.2.1 b) false).1

/-- IND-CPA advantage in the ROM: `|Pr[A → 1 | b = 0] - Pr[A → 1 | b = 1]|`. -/
noncomputable def advCPA (P : TDP X) (A : OAdv P.K (CQ X M) (CA X M) Bool) : ℝ :=
  |prob (fun w => cpaOut P A false w = true) - prob (fun w => cpaOut P A true w = true)|

/-- Oracle simulated by the CPA reduction on input `y`: the challenge is `(y, c)` for the
reduction's uniform `c`; `G` queries are answered from the reduction's own uniform table
`G` and logged. -/
def cpaSimO (G : X → M) (y : X) (c : M) :
    Bool × List X → CQ X M → CA X M × (Bool × List X)
  | (false, L), .chal _ _ => (.ct (some (y, c)), (true, L))
  | (true, L), .chal _ _ => (.ct none, (true, L))
  | (s, L), .g x => (.gv (G x), (s, L ++ [x]))

/-- **BR93 CPA reduction.** Coins `(ω, G, c)`. On `(k, y)` it runs `A k` once against
`cpaSimO`, then scans the logged `G` queries for an `r` with `f_k(r) = y` and outputs the
first one (or `y` if there is none). It makes no oracle queries and evaluates `f_k` once
per logged query. -/
def cpaRed (P : TDP X) (A : OAdv P.K (CQ X M) (CA X M) Bool) : Inverter P.K X where
  Ω := A.Ω × (X → M) × M
  run p k y :=
    (((A.comp p.1 k).run (cpaSimO p.2.1 y p.2.2) (false, [])).2.2.find?
      (fun r => decide (P.f k r = y))).getD y

end BRCPA

/-! ## Bellare–Rogaway 1993: IND-CCA2 scheme `E(x; r) = (f(r), G(r) + x, H(r, x))` -/

section BRCCA

variable {X M T : Type} [Fintype X] [DecidableEq X] [AddCommGroup M] [Fintype M]
  [DecidableEq M] [Fintype T] [DecidableEq T]

/-- Queries of a CCA adversary: challenge, `G(r)`, `H(r, x)`, or decryption of `c`. -/
inductive DQ (X M T : Type)
  | chal (m₀ m₁ : M)
  | g (r : X)
  | h (r : X) (x : M)
  | dec (c : X × M × T)

/-- Answers: challenge ciphertext, `G` value, `H` value, or decryption result. -/
inductive DA (X M T : Type)
  | ct (c : Option (X × M × T))
  | gv (v : M)
  | hv (v : T)
  | pt (m : Option M)

/-- Decryption queries (the ones counted by `qD`). -/
def DQ.isDec : DQ X M T → Bool
  | .dec _ => true
  | _ => false

/-- BR93 encryption `(f_k(r), G(r) + x, H(r, x))`. -/
def brEnc (P : TDP X) (k : P.K) (G : X → M) (H : X × M → T) (x : M) (r : X) : X × M × T :=
  (P.f k r, G r + x, H (r, x))

/-- BR93 decryption: `r = f⁻¹(a)`, `x = c - G(r)`; output `x` if `H(r, x) = t`, else reject. -/
def brDec (P : TDP X) (t : P.T) (G : X → M) (H : X × M → T) (ct : X × M × T) : Option M :=
  if H (P.inv t ct.1, ct.2.1 - G (P.inv t ct.1)) = ct.2.2 then
    some (ct.2.1 - G (P.inv t ct.1))
  else none

/-- IND-CCA2 oracle with keys `(k, t)`, random oracles `G, H`, encryption coins `r` and bit
`b`. State = the challenge ciphertext once issued. The first challenge query gets
`brEnc k m_b r`, later ones `none`; decrypting the issued challenge returns `none`. -/
def ccaO (P : TDP X) (k : P.K) (t : P.T) (G : X → M) (H : X × M → T) (r : X) (b : Bool) :
    Option (X × M × T) → DQ X M T → DA X M T × Option (X × M × T)
  | none, .chal m₀ m₁ =>
    (.ct (some (brEnc P k G H (if b then m₁ else m₀) r)),
      some (brEnc P k G H (if b then m₁ else m₀) r))
  | some c, .chal _ _ => (.ct none, some c)
  | s, .g x => (.gv (G x), s)
  | s, .h r x => (.hv (H (r, x)), s)
  | s, .dec c => (.pt (if s = some c then none else brDec P t G H c), s)

/-- Output of the IND-CCA2 game with bit `b` on coins `(ω, key coins, r, G, H)`. -/
def ccaOut (P : TDP X) (A : OAdv P.K (DQ X M T) (DA X M T) Bool) (b : Bool)
    (w : A.Ω × P.G × X × (X → M) × (X × M → T)) : Bool :=
  ((A.comp w.1 (P.key w.2.1)).run
    (ccaO P (P.key w.2.1) (P.td w.2.1) w.2.2.2.1 w.2.2.2.2 w.2.2.1 b) none).1

/-- IND-CCA2 advantage in the ROM. -/
noncomputable def advCCA (P : TDP X) (A : OAdv P.K (DQ X M T) (DA X M T) Bool) : ℝ :=
  |prob (fun w => ccaOut P A false w = true) - prob (fun w => ccaOut P A true w = true)|

/-- State of the CCA reduction's simulator: challenge issued, log of `G` queries, log of
`H` queries. -/
abbrev SimSt (X M T : Type) := Option (X × M × T) × List X × List (X × M)

/-- Oracle simulated by the CCA reduction on public key `k` and input `y`, with its own
uniform tables `G, H` and uniform `(c, τ)`: the challenge is `(y, c, τ)`; `G`/`H` queries
are answered from the tables and logged; a decryption query `(a, c', t')` (other than the
issued challenge) is answered by the **plaintext extractor**: the first logged `H` query
`(r, x)` with `f_k(r) = a`, `G(r) + x = c'` and `H(r, x) = t'` gives `x`; otherwise reject.
The trapdoor is not used. -/
def ccaSimO (P : TDP X) (k : P.K) (G : X → M) (H : X × M → T) (y : X) (c : M) (τ : T) :
    SimSt X M T → DQ X M T → DA X M T × SimSt X M T
  | (none, LG, LH), .chal _ _ => (.ct (some (y, c, τ)), (some (y, c, τ), LG, LH))
  | (some s, LG, LH), .chal _ _ => (.ct none, (some s, LG, LH))
  | (s, LG, LH), .g x => (.gv (G x), (s, LG ++ [x], LH))
  | (s, LG, LH), .h r x => (.hv (H (r, x)), (s, LG, LH ++ [(r, x)]))
  | (s, LG, LH), .dec ct =>
    (.pt (if s = some ct then none else
      (LH.find? (fun p => decide (P.f k p.1 = ct.1 ∧ G p.1 + p.2 = ct.2.1 ∧
        H p = ct.2.2))).map Prod.snd), (s, LG, LH))

/-- **BR93 CCA reduction.** Coins `(ω, G, H, c, τ)`. On `(k, y)` it runs `A k` once
against `ccaSimO`, then scans the logged `G` queries and the first components of the logged
`H` queries for an `r` with `f_k(r) = y`, and outputs the first one (or `y`). It makes no
oracle queries. -/
def ccaRed (P : TDP X) (A : OAdv P.K (DQ X M T) (DA X M T) Bool) : Inverter P.K X where
  Ω := A.Ω × (X → M) × (X × M → T) × M × T
  run p k y :=
    let st := ((A.comp p.1 k).run (ccaSimO P k p.2.1 p.2.2.1 y p.2.2.2.1 p.2.2.2.2)
      (none, [], [])).2
    ((st.2.1 ++ st.2.2.map Prod.fst).find? (fun r => decide (P.f k r = y))).getD y

end BRCCA

/-! ## Merkle puzzles in the random-oracle model

Alice queries `H` at `x₁, …, xₙ` (uniform in `D`, independent) and sends `aᵢ = H(xᵢ)`.
Bob queries `H` at `y₁, …, yₙ` (uniform in `D`), takes the first `j` such that `H(y_j)`
equals some `aᵢ`, and the first such `i`, and sends `i` (or `⊥` if there is no `j`).
Alice's key is `x_i`, Bob's key is `y_j`. Each honest party makes `n` oracle queries. -/

section Merkle

variable {D R : Type} [Fintype D] [Fintype R] [DecidableEq D] [DecidableEq R] {n : ℕ}

/-- Alice's message `(H(x₁), …, H(xₙ))`. -/
def mpMsg (H : D → R) (x : Fin n → D) : Fin n → R := fun i => H (x i)

/-- Bob's match `(i, j)`: the first `j` with `H(y_j) ∈ {aᵢ}` and the first `i` with
`aᵢ = H(y_j)`. -/
def mpMatch (H : D → R) (a : Fin n → R) (y : Fin n → D) : Option (Fin n × Fin n) :=
  ((List.finRange n).find? (fun j => (List.finRange n).any (fun i => decide (a i = H (y j))))).bind
    (fun j => ((List.finRange n).find? (fun i => decide (a i = H (y j)))).map (fun i => (i, j)))

/-- The public transcript `(a, i)`. -/
def mpTranscript (H : D → R) (x y : Fin n → D) : (Fin n → R) × Option (Fin n) :=
  (mpMsg H x, (mpMatch H (mpMsg H x) y).map Prod.fst)

/-- The parties agree: Bob found a match `(i, j)` and `xᵢ = y_j`. -/
def mpAgree (H : D → R) (x y : Fin n → D) : Prop :=
  ∃ p, mpMatch H (mpMsg H x) y = some p ∧ x p.1 = y p.2

/-- Agreement probability over uniform `x, y ∈ Dⁿ` and uniform `H : D → R`. -/
noncomputable def mpCorrect (D R : Type) [Fintype D] [Fintype R] [DecidableEq D]
    [DecidableEq R] (n : ℕ) : ℝ :=
  prob (fun w : (Fin n → D) × (Fin n → D) × (D → R) => mpAgree w.2.2 w.1 w.2.1)

/-- Eavesdropper success: `E^H(transcript)` outputs Alice's key `xᵢ` (with `i` the index
Bob sent; Eve loses if Bob sent `⊥`). -/
noncomputable def mpEve (E : OAdv ((Fin n → R) × Option (Fin n)) D R D) : ℝ :=
  prob (fun w : E.Ω × (Fin n → D) × (Fin n → D) × (D → R) =>
    ∃ i, (mpTranscript w.2.2.2 w.2.1 w.2.2.1).2 = some i ∧
      (E.comp w.1 (mpTranscript w.2.2.2 w.2.1 w.2.2.1)).eval w.2.2.2 = w.2.1 i)

end Merkle

end CityROM


