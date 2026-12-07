-- Prove2me | Definitions.hex_13.hex_71.Def_CitySigma
-- name    : CitySigma
-- status  : Definition
-- author  : @axhoover
-- created : 2026-12-04T22:23:25.760611+00:00
-- url     : https://prove2.me/theorems/1371ad6e-a11d-5ccb-afb8-cd9071d74357
-- title:
--   Σ-protocols, AND/OR composition, and the Fiat–Shamir transform in the random-oracle model
-- statement:
--   A Σ-protocol over a finite challenge set `Ch` (`SigmaProtocol Ch`) has statements, witnesses and a relation `Rel`; first messages, responses and finite prover coins with `commit`, `respond`, `verify`; and carries its special-HVZK simulator `sim` (finite coins) and special-soundness extractor `ext`. `Complete`: honest proofs of true statements always verify. `SpecialSound`: `ext` turns two accepting transcripts $(a,c,z),(a,c',z')$ with $c\ne c'$ into a witness. `SHVZK`: on true statements, for each fixed challenge $c$, the honest pair $(a,z)$ has exactly the distribution of `sim x c`. `SimAccepts`: simulated transcripts always verify. `andSigma` runs two protocols on one challenge. `orSigma` (Cramer–Damgård–Schoenmakers, challenges in an additive group) proves $x_1\in L_1$ or $x_2\in L_2$: the prover simulates the branch it has no witness for on a uniform challenge $d$ and answers the real branch on the remaining share, and a response $(c_1,z_1,z_2)$ is accepted iff branch 1 accepts on $c_1$ and branch 2 on $c-c_1$. An `OracleAlg` makes $q$ adaptive queries to an oracle (each query a function of its coins and previous answers). A Fiat–Shamir prover queries $H : X\times A\to\mathrm{Ch}$ and outputs $(x,a,z)$; `fsWin` is the probability over its coins and a uniform $H$ that $x$ has no witness and `verify x a (H (x,a)) z` holds.
-- source:
--   Cramer, Damgård, Schoenmakers, Proofs of Partial Knowledge and Simplified Design of Witness Hiding Protocols, CRYPTO 1994, https://doi.org/10.1007/3-540-48658-5_19; Fiat, Shamir, How to Prove Yourself, CRYPTO 1986, https://doi.org/10.1007/3-540-47721-7_12; random-oracle model: Bellare, Rogaway, CCS 1993, https://doi.org/10.1145/168588.168596; (q+1)/|Ch| bound standard

import Mathlib

/-!
# Sigma protocols: AND/OR composition and the Fiat–Shamir transform

* A Σ-protocol for a relation `Rel ⊆ X × W` over a finite challenge set `Ch`: the prover
  sends `commit x w ρ`, receives a challenge `c`, and answers `respond x w ρ c`; the verifier
  checks `verify x a c z`. The structure also carries the special-HVZK simulator `sim` and
  the special-soundness extractor `ext`, so that both properties refer to explicit algorithms.
* AND composition (`andSigma`) runs both protocols on one challenge.
* OR composition (`orSigma`, Cramer–Damgård–Schoenmakers 1994) over an additive group of
  challenges: the prover simulates the branch it has no witness for and splits the
  challenge as `c = c₁ + c₂`.
* The Fiat–Shamir transform in the random-oracle model: a cheating prover makes `q`
  adaptive queries to a uniformly random `H : X × A → Ch` and outputs `(x, a, z)`; it wins
  if `x` has no witness and `verify x a (H (x, a)) z`.

All randomness is uniform over finite types.
-/

namespace CitySigma

/-- Probability of an event under the uniform distribution on a finite type
(`0` if the type is empty). -/
noncomputable def prob {Ω : Type*} [Fintype Ω] (E : Ω → Prop) : ℝ := by
  classical
  exact ((Finset.univ.filter E).card : ℝ) / (Fintype.card Ω : ℝ)

/-- A Σ-protocol with challenge set `Ch`, together with its special-HVZK simulator and its
special-soundness extractor. -/
structure SigmaProtocol (Ch : Type) where
  /-- Statements. -/
  X : Type
  /-- Witnesses. -/
  W : Type
  /-- The NP relation. -/
  Rel : X → W → Prop
  /-- First messages. -/
  A : Type
  /-- Responses. -/
  Z : Type
  /-- Prover coins. -/
  Rho : Type
  [fintypeRho : Fintype Rho]
  [nonemptyRho : Nonempty Rho]
  commit : X → W → Rho → A
  respond : X → W → Rho → Ch → Z
  verify : X → A → Ch → Z → Bool
  /-- Simulator coins. -/
  SR : Type
  [fintypeSR : Fintype SR]
  [nonemptySR : Nonempty SR]
  /-- Special-HVZK simulator: given the statement and the challenge, outputs `(a, z)`. -/
  sim : X → Ch → SR → A × Z
  /-- Special-soundness extractor: from two transcripts `(a, c, z)`, `(a, c', z')`. -/
  ext : X → A → Ch → Z → Ch → Z → W

attribute [instance] SigmaProtocol.fintypeRho SigmaProtocol.nonemptyRho SigmaProtocol.fintypeSR SigmaProtocol.nonemptySR

variable {Ch : Type}

/-- Perfect completeness: the honest prover is always accepted on a true statement. -/
def SigmaProtocol.Complete (S : SigmaProtocol Ch) : Prop :=
  ∀ x w, S.Rel x w → ∀ ρ c, S.verify x (S.commit x w ρ) c (S.respond x w ρ c) = true

/-- Special soundness: from two accepting transcripts with the same first message and
different challenges, `ext` computes a witness. -/
def SigmaProtocol.SpecialSound (S : SigmaProtocol Ch) : Prop :=
  ∀ x a c z c' z', c ≠ c' → S.verify x a c z = true → S.verify x a c' z' = true →
    S.Rel x (S.ext x a c z c' z')

/-- Perfect special honest-verifier zero knowledge: on a true statement and for every fixed
challenge `c`, the honest pair `(a, z)` (over uniform prover coins) has exactly the
distribution of `sim x c` (over uniform simulator coins). -/
def SigmaProtocol.SHVZK [Fintype Ch] (S : SigmaProtocol Ch) : Prop :=
  ∀ x w, S.Rel x w → ∀ (c : Ch) (t : S.A × S.Z),
    prob (fun ρ : S.Rho => (S.commit x w ρ, S.respond x w ρ c) = t) =
      prob (fun s : S.SR => S.sim x c s = t)

/-- The simulator always outputs accepting transcripts, on every statement (true or not). -/
def SigmaProtocol.SimAccepts (S : SigmaProtocol Ch) : Prop :=
  ∀ x c s, S.verify x (S.sim x c s).1 c (S.sim x c s).2 = true

/-! ## AND composition -/

/-- AND composition: prove `x₁ ∈ L₁` and `x₂ ∈ L₂` with one challenge. -/
def andSigma (S₁ S₂ : SigmaProtocol Ch) : SigmaProtocol Ch where
  X := S₁.X × S₂.X
  W := S₁.W × S₂.W
  Rel x w := S₁.Rel x.1 w.1 ∧ S₂.Rel x.2 w.2
  A := S₁.A × S₂.A
  Z := S₁.Z × S₂.Z
  Rho := S₁.Rho × S₂.Rho
  commit x w ρ := (S₁.commit x.1 w.1 ρ.1, S₂.commit x.2 w.2 ρ.2)
  respond x w ρ c := (S₁.respond x.1 w.1 ρ.1 c, S₂.respond x.2 w.2 ρ.2 c)
  verify x a c z := S₁.verify x.1 a.1 c z.1 && S₂.verify x.2 a.2 c z.2
  SR := S₁.SR × S₂.SR
  sim x c s := (((S₁.sim x.1 c s.1).1, (S₂.sim x.2 c s.2).1),
    ((S₁.sim x.1 c s.1).2, (S₂.sim x.2 c s.2).2))
  ext x a c z c' z' := (S₁.ext x.1 a.1 c z.1 c' z'.1, S₂.ext x.2 a.2 c z.2 c' z'.2)

/-! ## OR composition (Cramer–Damgård–Schoenmakers) -/

/-- OR composition over an additive group of challenges: prove `x₁ ∈ L₁` or `x₂ ∈ L₂`.

* A witness is `Sum.inl w₁` or `Sum.inr w₂`.
* Prover coins are `(ρ₁, ρ₂, d, s₁, s₂)`. With `inl w₁` the prover runs the real
  `S₁` on coins `ρ₁` and simulates `S₂` on challenge `d` with coins `s₂`; on challenge `c`
  it answers `(c - d, z₁, z₂)`. With `inr w₂` it simulates `S₁` on challenge `d` with coins
  `s₁`, runs the real `S₂` on `ρ₂`, and on challenge `c` answers `(d, z₁, z₂)` with
  `z₂` the real response to `c - d`.
* A response `(c₁, z₁, z₂)` is accepted iff `(a₁, c₁, z₁)` is accepted by `S₁` and
  `(a₂, c - c₁, z₂)` by `S₂`.
* The simulator samples `c₁` and runs both simulators, on `c₁` and on `c - c₁`.
* The extractor uses the branch whose sub-challenges differ. -/
noncomputable def orSigma [Fintype Ch] [AddCommGroup Ch] (S₁ S₂ : SigmaProtocol Ch) : SigmaProtocol Ch where
  X := S₁.X × S₂.X
  W := S₁.W ⊕ S₂.W
  Rel x w := Sum.elim (S₁.Rel x.1) (S₂.Rel x.2) w
  A := S₁.A × S₂.A
  Z := Ch × S₁.Z × S₂.Z
  Rho := S₁.Rho × S₂.Rho × Ch × S₁.SR × S₂.SR
  commit x w ρ :=
    match w with
    | Sum.inl w₁ => (S₁.commit x.1 w₁ ρ.1, (S₂.sim x.2 ρ.2.2.1 ρ.2.2.2.2).1)
    | Sum.inr w₂ => ((S₁.sim x.1 ρ.2.2.1 ρ.2.2.2.1).1, S₂.commit x.2 w₂ ρ.2.1)
  respond x w ρ c :=
    match w with
    | Sum.inl w₁ => (c - ρ.2.2.1, S₁.respond x.1 w₁ ρ.1 (c - ρ.2.2.1),
        (S₂.sim x.2 ρ.2.2.1 ρ.2.2.2.2).2)
    | Sum.inr w₂ => (ρ.2.2.1, (S₁.sim x.1 ρ.2.2.1 ρ.2.2.2.1).2,
        S₂.respond x.2 w₂ ρ.2.1 (c - ρ.2.2.1))
  verify x a c z := S₁.verify x.1 a.1 z.1 z.2.1 && S₂.verify x.2 a.2 (c - z.1) z.2.2
  SR := Ch × S₁.SR × S₂.SR
  sim x c s := (((S₁.sim x.1 s.1 s.2.1).1, (S₂.sim x.2 (c - s.1) s.2.2).1),
    (s.1, (S₁.sim x.1 s.1 s.2.1).2, (S₂.sim x.2 (c - s.1) s.2.2).2))
  ext x a c z c' z' := by
    classical
    exact if z.1 ≠ z'.1 then Sum.inl (S₁.ext x.1 a.1 z.1 z.2.1 z'.1 z'.2.1)
      else Sum.inr (S₂.ext x.2 a.2 (c - z.1) z.2.2 (c' - z'.1) z'.2.2)

/-! ## Fiat–Shamir in the random-oracle model -/

/-- A `q`-query oracle algorithm with coins `Ω`, queries in `Q`, answers in `R` and output
in `O`. Query `i` is `query ω [r₀, …, r_{i-1}]`, a function of the coins and the previous
answers (so queries are adaptive); after `q` answers it outputs `out ω [r₀, …, r_{q-1}]`. -/
structure OracleAlg (Q R O : Type) where
  q : ℕ
  Ω : Type
  [fintypeΩ : Fintype Ω]
  [nonemptyΩ : Nonempty Ω]
  query : Ω → List R → Q
  out : Ω → List R → O

attribute [instance] OracleAlg.fintypeΩ OracleAlg.nonemptyΩ

/-- The list of the first `i` oracle answers when `P` runs with coins `ω` and oracle `H`. -/
def OracleAlg.answers {Q R O : Type} (P : OracleAlg Q R O) (ω : P.Ω) (H : Q → R) :
    ℕ → List R
  | 0 => []
  | i + 1 => P.answers ω H i ++ [H (P.query ω (P.answers ω H i))]

/-- The output of `P` with coins `ω` and oracle `H`. -/
def OracleAlg.run {Q R O : Type} (P : OracleAlg Q R O) (ω : P.Ω) (H : Q → R) : O :=
  P.out ω (P.answers ω H P.q)

/-- A Fiat–Shamir prover for `S`: a `q`-query algorithm with oracle `H : X × A → Ch` that
outputs a statement and a non-interactive proof `(x, a, z)`. -/
abbrev FSProver (S : SigmaProtocol Ch) := OracleAlg (S.X × S.A) Ch (S.X × S.A × S.Z)

/-- Fiat–Shamir soundness error: the probability, over the prover's coins and a uniformly
random oracle `H : X × A → Ch`, that the prover outputs `(x, a, z)` with `x` having no
witness and `verify x a (H (x, a)) z`. -/
noncomputable def fsWin [Fintype Ch] (S : SigmaProtocol Ch) [Fintype S.X] [DecidableEq S.X]
    [Fintype S.A] [DecidableEq S.A] (P : FSProver S) : ℝ :=
  prob (fun w : P.Ω × (S.X × S.A → Ch) =>
    (¬ ∃ wit, S.Rel (P.run w.1 w.2).1 wit) ∧
      S.verify (P.run w.1 w.2).1 (P.run w.1 w.2).2.1 (w.2 ((P.run w.1 w.2).1,
        (P.run w.1 w.2).2.1)) (P.run w.1 w.2).2.2 = true)

/-- The challenges for which some response is accepted after first message `a` on `x`. -/
noncomputable def answerable [Fintype Ch] (S : SigmaProtocol Ch) (x : S.X) (a : S.A) : Finset Ch := by
  classical
  exact Finset.univ.filter fun c => ∃ z, S.verify x a c z = true

end CitySigma


