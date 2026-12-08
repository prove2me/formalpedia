-- Prove2me | Definitions.hex_81.hex_7c.Def_CityBCS
-- name    : CityBCS
-- status  : Definition
-- author  : @axhoover
-- created : 2026-12-07T22:30:20.37838+00:00
-- url     : https://prove2.me/theorems/817c09bb-4970-5ee8-929d-fba15d81e0f5
-- title:
--   Merkle commitments, Fiat–Shamir, the BCS/Micali compilers and the Fischlin transform in the random-oracle model
-- statement:
--   The model shared by every statement of the mission. `prob` is the uniform probability over a finite type ($0$ on an empty type). `OComp Q R α` is a free monad of adaptive oracle programs with `eval` (run against a fixed function), `trace` (the ordered list of (query, answer) pairs) and `Bounded c q` (at most $q$ queries on every path, repetitions counted); adversaries `OAdv` have finite coins. Random oracles are eagerly sampled uniform functions on finite types; two independent oracles are queried through the sum type (`sumO`). Merkle trees: `merklePathRoot G d b v s` recomputes the root of position $b\in\{0,1\}^d$ from value $v$ and path $s\in R^d$ with compression $G:R\times R\to R$; `merkleExt` is the fixed straight-line extractor reading a query trace; `MerkleAdv` is a two-stage (commit, open) adversary; `advMerkleBind`, `advMerkleExt`. Public-coin protocols `PCIP`, round-by-round soundness `RBRSound`, Fiat–Shamir queries `FSQ` hashing the whole transcript prefix, `advFS`. IOPs `IOP` with oracles $\{0,1\}^d\to R$ and non-adaptive query sets `qset`, `RBRSound`, the BCS verifier `bcsAccept`, `BCSProof`, `advBCS`; PCPs `PCP`, `PCP.Sound`, `PCP.toIOP`. Σ-protocols `SigmaP` with `Complete`, `SpecialSound` (fixed extractor `ext`), `UniqueResp`; the Fischlin verifier (hashes in `Fin B`, sum bound $S'$), the online extractor `fischlinExt`, `advFischlin`, the honest prover and `fischlinCompErr`.
-- source:
--   E. Ben-Sasson, A. Chiesa, N. Spooner, Interactive Oracle Proofs, TCC 2016-B, https://eprint.iacr.org/2016/116; S. Micali, Computationally Sound Proofs, SIAM J. Comput. 30(4), 2000, https://doi.org/10.1137/S0097539795284959; R. Canetti, Y. Chen, J. Holmgren, A. Lombardi, G. N. Rothblum, R. D. Rothblum, D. Wichs, Fiat–Shamir: from practice to theory, STOC 2019, https://eprint.iacr.org/2018/1004; A. Chiesa, E. Yogev, Building Cryptographic Proofs from Hash Functions, 2024, https://snargsbook.org; M. Fischlin, Communication-Efficient Non-Interactive Proofs of Knowledge with Online Extractors, CRYPTO 2005, https://doi.org/10.1007/11535218_10; Y. Kondi, a. shelat, Improved Straight-Line Extraction in the Random Oracle Model with Applications to Signature Aggregation, ASIACRYPT 2022, https://eprint.iacr.org/2022/393; R. Merkle, A Certified Digital Signature, CRYPTO 1989, https://doi.org/10.1007/0-387-34805-0_21

import Mathlib

/-!
# Succinct arguments in the random-oracle model

Merkle commitments, Fiat–Shamir for multi-round public-coin protocols, the BCS / Micali
compilers, and the Fischlin transform.

Conventions.
* Random oracles are **eagerly sampled uniform functions** on finite types: the Merkle
  compression `G : R × R → R`, the Fiat–Shamir oracle `H : FSQ … → Ch`, the Fischlin oracle
  `H : FQ … → Fin B`. Independent oracles are independent uniform functions (domain
  separation); an adversary with access to two oracles queries the sum type and
  receives the sum type (`sumO`).
* Oracle algorithms are the free monad `OComp`: `eval` runs against a fixed function,
  `trace` lists the (query, answer) pairs on the run, `Bounded c n` says *every* path of
  `c` (for all oracle answers) makes at most `n` queries, counted with repetition.
* Probabilities are uniform averages over finite types (`prob`, `0` on an empty type).
  Adversaries are computationally unbounded, with finite coins `Ω`; statements bound them
  only by their number of oracle queries.
-/

namespace CityBCS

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

/-- Run against a fixed function oracle `O`. -/
def eval (O : Q → R) : OComp Q R α → α
  | .ret a => a
  | .query x k => eval O (k (O x))

/-- The (query, answer) pairs of the run against `O`, in order (with repetitions). -/
def trace (O : Q → R) : OComp Q R α → List (Q × R)
  | .ret _ => []
  | .query x k => (x, O x) :: trace O (k (O x))

/-- `NumQ p c n`: on every path of `c` (for all oracle answers), at most `n` queries `x`
with `p x = true` are made. -/
def NumQ (p : Q → Bool) : OComp Q R α → ℕ → Prop
  | .ret _, _ => True
  | .query x k, n =>
    if p x then 0 < n ∧ ∀ r, NumQ p (k r) (n - 1) else ∀ r, NumQ p (k r) n

/-- At most `n` oracle queries (counted with repetition) on every path. -/
def Bounded (c : OComp Q R α) (n : ℕ) : Prop := NumQ (fun _ => true) c n

end OComp

/-- An oracle adversary with finite coins `Ω`, input `I`, queries `Q`, answers `R` and
output `α`. -/
structure OAdv (I Q R α : Type) where
  Ω : Type
  [fintypeΩ : Fintype Ω]
  comp : Ω → I → OComp Q R α

attribute [instance] OAdv.fintypeΩ

/-- On every coin value and input, at most `n` queries in total on every path. -/
def OAdv.Bounded {I Q R α : Type} (A : OAdv I Q R α) (n : ℕ) : Prop :=
  ∀ ω i, (A.comp ω i).Bounded n

/-- Access to two independent oracles `G` and `H` through one query interface. -/
def sumO {Q₁ R₁ Q₂ R₂ : Type} (G : Q₁ → R₁) (H : Q₂ → R₂) : Q₁ ⊕ Q₂ → R₁ ⊕ R₂
  | .inl a => .inl (G a)
  | .inr b => .inr (H b)

/-! ## Transcripts -/

/-- The first `i` entries of a length-`k` transcript. -/
def pre {α : Type} {k : ℕ} (tr : Fin k → α) (i : Fin k) : Fin i.val → α :=
  fun j => tr ⟨j.val, lt_trans j.isLt i.isLt⟩

/-- Append one entry to a transcript. -/
def tsnoc {α : Type} {n : ℕ} (τ : Fin n → α) (a : α) : Fin (n + 1) → α :=
  fun j => if h : j.val < n then τ ⟨j.val, h⟩ else a

/-! ## Merkle trees

A tree of depth `d` has leaves indexed by bit strings `b : Fin d → Bool` (`b 0` is the
direction taken at the root, `true` = right). Leaves are elements of `R`, the range of
the compression function `G : R × R → R`. -/

section Merkle

variable {R : Type}

/-- Merkle root of the leaf vector `f`. -/
def merkleRoot (G : R × R → R) : (d : ℕ) → ((Fin d → Bool) → R) → R
  | 0, f => f Fin.elim0
  | d + 1, f => G (merkleRoot G d (fun b => f (Fin.cons false b)),
      merkleRoot G d (fun b => f (Fin.cons true b)))

/-- Authentication path of leaf `b`: `merkleSiblings G d f b i` is the root of the sibling
subtree at depth `i` (`i = 0` is just below the root). -/
def merkleSiblings (G : R × R → R) : (d : ℕ) → ((Fin d → Bool) → R) → (Fin d → Bool) →
    Fin d → R
  | 0, _, _ => Fin.elim0
  | d + 1, f, b => Fin.cons (merkleRoot G d (fun b' => f (Fin.cons (!(b 0)) b')))
      (merkleSiblings G d (fun b' => f (Fin.cons (b 0) b')) (Fin.tail b))

/-- The root recomputed from position `b`, leaf value `v` and authentication path `s`
(`d` evaluations of `G`). An opening `(b, v, s)` is valid for root `rt` iff
`merklePathRoot G d b v s = rt`. -/
def merklePathRoot (G : R × R → R) : (d : ℕ) → (Fin d → Bool) → R → (Fin d → R) → R
  | 0, _, v, _ => v
  | d + 1, b, v, s =>
    if b 0 then G (s 0, merklePathRoot G d (Fin.tail b) v (Fin.tail s))
    else G (merklePathRoot G d (Fin.tail b) v (Fin.tail s), s 0)

variable [DecidableEq R]

/-- **Straight-line Merkle extractor.** From a list `tr` of `G`-queries with their answers
and a node value `h`, follow position `b` downwards: find the first recorded query whose
answer is `h` and continue with its left (`b 0 = false`) or right (`b 0 = true`) input.
If no recorded query has answer `h`, the current value `h` is output. The extracted leaf
vector for root `rt` is `fun b => merkleExt tr d rt b`. -/
def merkleExt (tr : List ((R × R) × R)) : (d : ℕ) → R → (Fin d → Bool) → R
  | 0, h, _ => h
  | d + 1, h, b =>
    match tr.find? (fun e => decide (e.2 = h)) with
    | some e => merkleExt tr d (if b 0 then e.1.2 else e.1.1) (Fin.tail b)
    | none => h

variable [Fintype R]

/-- Binding game: `A^G` outputs a root, a position and two openings with different leaf
values, both valid for the root. -/
noncomputable def advMerkleBind {d : ℕ}
    (A : OAdv Unit (R × R) R (R × (Fin d → Bool) × (R × (Fin d → R)) × (R × (Fin d → R)))) :
    ℝ :=
  prob (fun w : A.Ω × (R × R → R) =>
    let o := (A.comp w.1 ()).eval w.2
    o.2.2.1.1 ≠ o.2.2.2.1 ∧
      merklePathRoot w.2 d o.2.1 o.2.2.1.1 o.2.2.1.2 = o.1 ∧
      merklePathRoot w.2 d o.2.1 o.2.2.2.1 o.2.2.2.2 = o.1)

/-- A two-stage Merkle adversary: `commit` outputs a root and a state; `opening`, on the
state, outputs a position, a leaf value and an authentication path. -/
structure MerkleAdv (R : Type) (d : ℕ) where
  Ω : Type
  [fintypeΩ : Fintype Ω]
  St : Type
  commit : Ω → OComp (R × R) R (R × St)
  opening : Ω → St → OComp (R × R) R ((Fin d → Bool) × R × (Fin d → R))

attribute [instance] MerkleAdv.fintypeΩ

/-- The commit stage makes at most `q₁` queries and the opening stage at most `q₂`, on
every path, for every coin value and state. -/
def MerkleAdv.Bounded {d : ℕ} (A : MerkleAdv R d) (q₁ q₂ : ℕ) : Prop :=
  ∀ ω, (A.commit ω).Bounded q₁ ∧ ∀ st, (A.opening ω st).Bounded q₂

/-- Extraction game: the extractor sees only the commit stage's query trace and the root;
the adversary wins if its later opening is valid but its leaf value differs from the
extracted leaf at that position. -/
noncomputable def advMerkleExt {d : ℕ} (A : MerkleAdv R d) : ℝ :=
  prob (fun w : A.Ω × (R × R → R) =>
    let c := (A.commit w.1).eval w.2
    let tr := (A.commit w.1).trace w.2
    let o := (A.opening w.1 c.2).eval w.2
    merklePathRoot w.2 d o.1 o.2.1 o.2.2 = c.1 ∧ o.2.1 ≠ merkleExt tr d c.1 o.1)

end Merkle

/-! ## Fiat–Shamir for multi-round public-coin protocols -/

/-- Fiat–Shamir queries: round `i`, the statement, the transcript so far (prover message,
challenge) and the round-`i` prover message. The challenge of round `i` is `H` of this. -/
def FSQ (X M Ch : Type) (k : ℕ) := Σ i : Fin k, X × (Fin i.val → M × Ch) × M

instance {X M Ch : Type} [Fintype X] [Fintype M] [Fintype Ch] [DecidableEq M] [DecidableEq Ch]
    {k : ℕ} : Fintype (FSQ X M Ch k) :=
  inferInstanceAs (Fintype (Σ i : Fin k, X × (Fin i.val → M × Ch) × M))

instance {X M Ch : Type} [DecidableEq X] [Fintype M] [Fintype Ch] [DecidableEq M]
    [DecidableEq Ch] {k : ℕ} : DecidableEq (FSQ X M Ch k) :=
  inferInstanceAs (DecidableEq (Σ i : Fin k, X × (Fin i.val → M × Ch) × M))

/-- A `k`-round public-coin interactive proof for the language `inL`: in round `i` the
prover sends `mᵢ ∈ M` and the verifier a uniform `cᵢ ∈ Ch`; the prover then sends a final
message `mf ∈ M` and the verifier outputs `V x tr mf`. -/
structure PCIP (X : Type) (k : ℕ) (M Ch : Type) where
  inL : X → Prop
  V : X → (Fin k → M × Ch) → M → Bool

/-- **Round-by-round soundness** with error `ε` (Canetti et al. 2019), witnessed by the
state function `doom` ("the partial transcript is doomed"): the empty transcript is
doomed on every `x ∉ L`; from a doomed prefix, for every prover message, the uniform
challenge leaves the doomed set with probability at most `ε`; and a doomed full
transcript is rejected whatever the final message. -/
def PCIP.RBRSound {X M Ch : Type} [Fintype Ch] {k : ℕ} (P : PCIP X k M Ch)
    (doom : X → (n : ℕ) → (Fin n → M × Ch) → Prop) (ε : ℝ) : Prop :=
  (∀ x, ¬ P.inL x → doom x 0 Fin.elim0) ∧
  (∀ x (n : ℕ), n < k → ∀ τ : Fin n → M × Ch, doom x n τ → ∀ m : M,
    prob (fun c : Ch => ¬ doom x (n + 1) (tsnoc τ (m, c))) ≤ ε) ∧
  (∀ x (tr : Fin k → M × Ch) (mf : M), doom x k tr → P.V x tr mf = false)

/-- The Fiat–Shamir verifier: every challenge is the hash of the statement and the
transcript prefix, and the interactive verifier accepts. -/
def fsAccept {X M Ch : Type} {k : ℕ} (P : PCIP X k M Ch) (H : FSQ X M Ch k → Ch) (x : X)
    (tr : Fin k → M × Ch) (mf : M) : Prop :=
  (∀ i : Fin k, (tr i).2 = H ⟨i, x, pre tr i, (tr i).1⟩) ∧ P.V x tr mf = true

/-- Soundness error of the Fiat–Shamir argument against `A`: probability over the coins and
a uniform `H` that `A^H` outputs `(x, tr, mf)` with `x ∉ L` accepted by `fsAccept`. -/
noncomputable def advFS {X M Ch : Type} [Fintype X] [Fintype M] [Fintype Ch] [DecidableEq X]
    [DecidableEq M] [DecidableEq Ch] {k : ℕ} (P : PCIP X k M Ch)
    (A : OAdv Unit (FSQ X M Ch k) Ch (X × (Fin k → M × Ch) × M)) : ℝ :=
  prob (fun w : A.Ω × (FSQ X M Ch k → Ch) =>
    let o := (A.comp w.1 ()).eval w.2
    ¬ P.inL o.1 ∧ fsAccept P w.2 o.1 o.2.1 o.2.2)

/-! ## Interactive oracle proofs and the BCS compiler -/

/-- A `k`-round public-coin IOP with oracles `(Fin d → Bool) → R`: in round `i` the prover
sends an oracle `fᵢ` and the verifier a uniform `cᵢ ∈ Ch`. Afterwards the verifier reads
the positions `qset x c ⊆ Fin k × (Fin d → Bool)` (which depend only on `x` and the
challenges) and decides with `V` from the values at those positions. -/
structure IOP (X : Type) (k d : ℕ) (R Ch : Type) where
  inL : X → Prop
  qset : X → (Fin k → Ch) → Finset (Fin k × (Fin d → Bool))
  V : X → (Fin k → Ch) → (Fin k × (Fin d → Bool) → Option R) → Bool

/-- The verifier's view of the oracles `f` at positions `S`. -/
def view {k d : ℕ} {R : Type} (S : Finset (Fin k × (Fin d → Bool)))
    (f : Fin k → (Fin d → Bool) → R) : Fin k × (Fin d → Bool) → Option R :=
  fun p => if p ∈ S then some (f p.1 p.2) else none

/-- Round-by-round soundness of an IOP with error `ε`, witnessed by `doom`. -/
def IOP.RBRSound {X R Ch : Type} [Fintype Ch] {k d : ℕ} (P : IOP X k d R Ch)
    (doom : X → (n : ℕ) → (Fin n → ((Fin d → Bool) → R) × Ch) → Prop) (ε : ℝ) : Prop :=
  (∀ x, ¬ P.inL x → doom x 0 Fin.elim0) ∧
  (∀ x (n : ℕ), n < k → ∀ τ : Fin n → ((Fin d → Bool) → R) × Ch, doom x n τ →
    ∀ f : (Fin d → Bool) → R, prob (fun c : Ch => ¬ doom x (n + 1) (tsnoc τ (f, c))) ≤ ε) ∧
  (∀ x (tr : Fin k → ((Fin d → Bool) → R) × Ch), doom x k tr →
    P.V x (fun i => (tr i).2) (view (P.qset x (fun i => (tr i).2)) (fun i => (tr i).1)) =
      false)

/-- A BCS proof: the statement, the transcript of (Merkle root, challenge) pairs, and for
every position a claimed value with its authentication path (only the positions in
`qset` are read). -/
abbrev BCSProof (X R Ch : Type) (k d : ℕ) :=
  X × (Fin k → R × Ch) × (Fin k × (Fin d → Bool) → R × (Fin d → R))

/-- The **BCS verifier** (Ben-Sasson–Chiesa–Spooner 2016) with Merkle compression `G` and
Fiat–Shamir oracle `H`: challenge `i` is `H(i, x, previous (root, challenge) pairs, rootᵢ)`;
every queried position is opened with a valid authentication path against the root of
its round; and the IOP verifier accepts the opened values. -/
def bcsAccept {X R Ch : Type} [DecidableEq R] {k d : ℕ} (P : IOP X k d R Ch)
    (G : R × R → R) (H : FSQ X R Ch k → Ch) (π : BCSProof X R Ch k d) : Prop :=
  (∀ i : Fin k, (π.2.1 i).2 = H ⟨i, π.1, pre π.2.1 i, (π.2.1 i).1⟩) ∧
  (∀ p ∈ P.qset π.1 (fun i => (π.2.1 i).2),
    merklePathRoot G d p.2 (π.2.2 p).1 (π.2.2 p).2 = (π.2.1 p.1).1) ∧
  P.V π.1 (fun i => (π.2.1 i).2)
    (fun p => if p ∈ P.qset π.1 (fun i => (π.2.1 i).2) then some (π.2.2 p).1 else none) = true

/-- Soundness error of the BCS argument against `A`, which queries `G` (left) and `H`
(right): probability over the coins and independent uniform `G`, `H` that `A` outputs an
accepted proof of a statement `x ∉ L`. -/
noncomputable def advBCS {X R Ch : Type} [Fintype X] [Fintype R] [Fintype Ch] [DecidableEq X]
    [DecidableEq R] [DecidableEq Ch] {k d : ℕ} (P : IOP X k d R Ch)
    (A : OAdv Unit ((R × R) ⊕ FSQ X R Ch k) (R ⊕ Ch) (BCSProof X R Ch k d)) : ℝ :=
  prob (fun w : A.Ω × (R × R → R) × (FSQ X R Ch k → Ch) =>
    let π := (A.comp w.1 ()).eval (sumO w.2.1 w.2.2)
    ¬ P.inL π.1 ∧ bcsAccept P w.2.1 w.2.2 π)

/-! ## PCPs and Micali's construction -/

/-- A PCP with proof oracles `(Fin d → Bool) → R`, verifier randomness `Ch`, query set
`qset x c` and decision `V`. -/
structure PCP (X : Type) (d : ℕ) (R Ch : Type) where
  inL : X → Prop
  qset : X → Ch → Finset (Fin d → Bool)
  V : X → Ch → ((Fin d → Bool) → Option R) → Bool

/-- Soundness error `ε`: for `x ∉ L` and every proof `π`, the verifier accepts with
probability at most `ε` over uniform randomness. -/
def PCP.Sound {X R Ch : Type} [Fintype Ch] {d : ℕ} (P : PCP X d R Ch) (ε : ℝ) : Prop :=
  ∀ x, ¬ P.inL x → ∀ π : (Fin d → Bool) → R,
    prob (fun c : Ch => P.V x c (fun b => if b ∈ P.qset x c then some (π b) else none) = true)
      ≤ ε

/-- A PCP as a one-round IOP. The BCS compiler applied to it is **Micali's CS proof**:
the prover sends the Merkle root of the PCP, the verifier randomness is `H(x, root)`, and
the queried positions are opened. -/
def PCP.toIOP {X R Ch : Type} {d : ℕ} (P : PCP X d R Ch) : IOP X 1 d R Ch where
  inL := P.inL
  qset x c := (P.qset x (c 0)).image (fun b => ((0 : Fin 1), b))
  V x c v := P.V x (c 0) (fun b => v (0, b))

/-! ## Σ-protocols and the Fischlin transform -/

/-- A Σ-protocol for `Rel ⊆ X × W` with challenges `Ch`, with its special-soundness
extractor `ext`. -/
structure SigmaP (X Ch : Type) where
  W : Type
  Rel : X → W → Prop
  A : Type
  Z : Type
  Rho : Type
  [fintypeRho : Fintype Rho]
  commit : X → W → Rho → A
  respond : X → W → Rho → Ch → Z
  verify : X → A → Ch → Z → Bool
  ext : X → A → Ch → Z → Ch → Z → W

attribute [instance] SigmaP.fintypeRho

/-- Perfect completeness. -/
def SigmaP.Complete {X Ch : Type} (S : SigmaP X Ch) : Prop :=
  ∀ x w, S.Rel x w → ∀ ρ c, S.verify x (S.commit x w ρ) c (S.respond x w ρ c) = true

/-- Special soundness: two accepting transcripts with the same first message and different
challenges give a witness through `ext`. -/
def SigmaP.SpecialSound {X Ch : Type} (S : SigmaP X Ch) : Prop :=
  ∀ x a c z c' z', c ≠ c' → S.verify x a c z = true → S.verify x a c' z' = true →
    S.Rel x (S.ext x a c z c' z')

/-- Unique responses: for each `(x, a, c)` at most one response is accepted. -/
def SigmaP.UniqueResp {X Ch : Type} (S : SigmaP X Ch) : Prop :=
  ∀ x a c z z', S.verify x a c z = true → S.verify x a c z' = true → z = z'

/-- Fischlin queries `(x, a⃗, i, cᵢ, zᵢ)` for `r` parallel repetitions. -/
abbrev FQ {X Ch : Type} (S : SigmaP X Ch) (r : ℕ) := X × (Fin r → S.A) × Fin r × Ch × S.Z

/-- A Fischlin proof `(a⃗, c⃗, z⃗)`. -/
abbrev FProof {X Ch : Type} (S : SigmaP X Ch) (r : ℕ) :=
  (Fin r → S.A) × (Fin r → Ch) × (Fin r → S.Z)

/-- The **Fischlin verifier** with hash `H : FQ → Fin B` and sum bound `S'`: every
repetition is accepted and `∑ᵢ H(x, a⃗, i, cᵢ, zᵢ) ≤ S'` (hash values read as numbers). -/
def fischlinAccept {X Ch : Type} (S : SigmaP X Ch) {r B : ℕ} (S' : ℕ) (H : FQ S r → Fin B)
    (x : X) (π : FProof S r) : Prop :=
  (∀ i, S.verify x (π.1 i) (π.2.1 i) (π.2.2 i) = true) ∧
    ∑ i, (H (x, π.1, i, π.2.1 i, π.2.2 i)).val ≤ S'

/-- The honest Fischlin prover (in the form of Kondi–shelat 2022): commit `r` times; for
each `i`, take the first challenge `c ∈ Fin m` whose hash `H(x, a⃗, i, c, zᵢ(c))` is `0`;
abort (`none`) if some repetition has no such challenge. -/
def fischlinHonest {X : Type} {m : ℕ} (S : SigmaP X (Fin m)) {r B : ℕ} (H : FQ S r → Fin B)
    (x : X) (w : S.W) (ρ : Fin r → S.Rho) : Option (FProof S r) :=
  let a := fun i => S.commit x w (ρ i)
  let cs := fun i : Fin r =>
    (List.finRange m).find? (fun c => decide ((H (x, a, i, c, S.respond x w (ρ i) c)).val = 0))
  if h : ∀ i, (cs i).isSome then
    some (a, fun i => (cs i).get (h i), fun i => S.respond x w (ρ i) ((cs i).get (h i)))
  else none

/-- Completeness error of the honest Fischlin prover on `(x, w)`: over uniform prover coins
and uniform `H`, it aborts or its proof is rejected. -/
noncomputable def fischlinCompErr {X : Type} [Fintype X] [DecidableEq X] {m : ℕ}
    (S : SigmaP X (Fin m)) [Fintype S.A] [Fintype S.Z] [DecidableEq S.A] [DecidableEq S.Z]
    (r B S' : ℕ) (x : X) (w : S.W) : ℝ :=
  prob (fun v : (Fin r → S.Rho) × (FQ S r → Fin B) =>
    ∀ π, fischlinHonest S v.2 x w v.1 = some π → ¬ fischlinAccept S S' v.2 x π)

/-- **Fischlin's online extractor.** It reads the prover's hash queries `tr` followed by the
`r` hash points of the proof itself, and looks for two points `(x, a⃗, i, c, z)`,
`(x, a⃗, i, c', z')` with the statement and first messages of the proof, the same `i`,
`c ≠ c'`, both accepting; it then outputs `ext x aᵢ c z c' z'`. -/
def fischlinExt {X Ch : Type} [DecidableEq X] [DecidableEq Ch] (S : SigmaP X Ch)
    [DecidableEq S.A] [Fintype S.A] {r : ℕ} (x : X) (π : FProof S r) (tr : List (FQ S r)) :
    Option S.W :=
  let L := tr ++ List.ofFn (fun i => (x, π.1, i, π.2.1 i, π.2.2 i))
  L.findSome? (fun p => L.findSome? (fun p' =>
    if p.1 = x ∧ p'.1 = x ∧ p.2.1 = π.1 ∧ p'.2.1 = π.1 ∧ p.2.2.1 = p'.2.2.1 ∧
        p.2.2.2.1 ≠ p'.2.2.2.1 ∧ S.verify x (π.1 p.2.2.1) p.2.2.2.1 p.2.2.2.2 = true ∧
        S.verify x (π.1 p.2.2.1) p'.2.2.2.1 p'.2.2.2.2 = true
    then some (S.ext x (π.1 p.2.2.1) p.2.2.2.1 p.2.2.2.2 p'.2.2.2.1 p'.2.2.2.2) else none))

/-- Extraction failure of the Fischlin transform against a prover `A^H` that outputs a
statement and a proof: probability over the coins and a uniform `H` that the proof is
accepted but `fischlinExt`, run on `A`'s query trace, does not output a witness for `x`. -/
noncomputable def advFischlin {X Ch : Type} [Fintype X] [Fintype Ch] [DecidableEq X]
    [DecidableEq Ch] (S : SigmaP X Ch) [Fintype S.A] [Fintype S.Z] [DecidableEq S.A]
    [DecidableEq S.Z] {r B : ℕ} (S' : ℕ) (A : OAdv Unit (FQ S r) (Fin B) (X × FProof S r)) :
    ℝ :=
  prob (fun w : A.Ω × (FQ S r → Fin B) =>
    let o := (A.comp w.1 ()).eval w.2
    fischlinAccept S S' w.2 o.1 o.2 ∧
      ¬ ∃ wit, fischlinExt S o.1 o.2 (((A.comp w.1 ()).trace w.2).map Prod.fst) = some wit ∧
        S.Rel o.1 wit)

end CityBCS


