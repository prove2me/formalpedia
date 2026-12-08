-- Prove2me | Definitions.hex_75.hex_38.Def_EPRPhase_Complexity
-- name    : EPRPhase_Complexity
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:21:38.066074+00:00
-- url     : https://prove2.me/theorems/75383dc0-1556-581b-a117-9415ebc364ff
-- title:
--   Promise-BPP, polynomial-time computable reals, and "X-complete", "in BPP", "reducible" for $S^+$-Hamiltonian problems
-- statement:
--   - A real $r$ is polynomial-time computable if a polynomial-time Turing machine maps $q$ (in unary) to a rational within $2^{-q}$ of $r$.
--   - Promise-BPP: a polynomial-time machine reads $(x,r)$ with $r$ uniform of polynomial length, accepts YES inputs with probability $\ge2/3$ and NO inputs with probability $\le1/3$.
--   - For a term set $S$ ($S^+$ problems are families over the exponent $c$): StoqMA-complete (resp. NP-, QMA-complete) means StoqMA-hard (resp. NP-, QMA-hard) at some $c$ and in StoqMA (resp. NP, QMA) at every $c$; in BPP means in promise-BPP at every $c$; $S^+$ is reducible to $T^+$ if for every $c$ there are $c'$ and a polynomial-time many-one reduction from the $S^+$ problem at $c$ to the $T^+$ problem at $c'$ ("by reducible we mean there exists a polynomial-time reduction", p. 2).
-- source:
--   Marwaha, Sud, A complexity phase transition at the EPR Hamiltonian, arXiv:2604.13026v1, pp. 2–5 (reducible, X-complete, BPP)

import Mathlib
import Definitions.hex_e6.hex_43.Def_ContinuumCoulombHardness
import Definitions.hex_0e.hex_f9.Def_SingleInteraction_Supplement_StoqMA
import Definitions.hex_60.hex_41.Def_SingleInteraction_Supplement_Classes
import Definitions.hex_60.hex_50.Def_SingleInteraction_onCodes
import Definitions.hex_27.hex_e7.Def_EPRPhase_SPlus

/-!
# Complexity notions for the `S⁺`-Hamiltonian problems

Marwaha and Sud, arXiv:2604.13026v1, pp. 2–5: "X-complete", "in BPP", "reducible" ("by reducible
we mean there exists a polynomial-time reduction", p. 2), and the real constants of a fixed term.

Conventions.
* StoqMA, NP and QMA membership and hardness are the published `InStoqMA`/`StoqMAHard`
  (Definition 5 of Hecker, BBT06 verifiers), `InNP`/`NPHard` and `InQMA`/`QMAHard`, on the published
  bit-string promise-problem layer; an instance problem is moved to bit strings by the published
  `SingleInteraction.onCodes`.
* An `S⁺` problem is a family over the exponent `c` (`KPlus S c`). "X-complete" means X-hard at some
  `c` and in X at every `c`; "in BPP" means in promise-BPP at every `c`; "`S⁺` reduces to `T⁺`" means
  for every `c` there are `c'` and a polynomial-time many-one reduction from `KPlus S c` to `KPlus T c'`.
* Promise-BPP (not public on the platform at drafting time): a polynomial-time Turing machine reads
  `(x, r)` with `r` uniform of length `p(|x|)`; it accepts with probability `≥ 2/3` on YES and
  `≤ 1/3` on NO inputs.
* `RealPolyTime r`: the real `r` is polynomial-time computable (a machine outputs, from `q` in
  unary, a binary rational within `2^{−q}` of `r`). The paper treats the coefficients of its fixed
  terms as constants and never says how they are given; the theorems assume them computable.
-/

noncomputable section

open OAI.ContinuumCoulomb OAI.ContinuumCoulomb.BinaryEncoding SingleInteraction.Supplement

namespace EPRPhase

/-- The real number `r` is polynomial-time computable. -/
def RealPolyTime (r : ℝ) : Prop :=
  ∃ f : ℕ → BinaryRational,
    Nonempty (Turing.TM2ComputableInPolyTime unary.encode binaryRationalCodec.encode f) ∧
    ∀ q : ℕ, 0 < (f q).denominator ∧ |((f q).value : ℝ) - r| ≤ (1 / 2 : ℝ) ^ q

/-- The fraction of random strings `r ∈ {0,1}^m` on which `f (x, r)` accepts. -/
def acceptFrac (f : BitString × BitString → Bool) (m : ℕ) (x : BitString) : ℝ :=
  ((Finset.univ.filter fun r : Fin m → Bool => f (x, List.ofFn r) = true).card : ℝ) / 2 ^ m

/-- Membership in promise-BPP. -/
def InPromiseBPP (P : PromiseProblem BitString) : Prop :=
  ∃ (f : BitString × BitString → Bool) (p : Polynomial ℕ),
    Nonempty (Turing.TM2ComputableInPolyTime (pair bitsCodec bitsCodec).encode
      (fun b : Bool => [b]) f) ∧
    (∀ x ∈ P.yes, (2 : ℝ) / 3 ≤ acceptFrac f (p.eval x.length) x) ∧
    ∀ x ∈ P.no, acceptFrac f (p.eval x.length) x ≤ 1 / 3

/-- The `S⁺`-Hamiltonian problem is StoqMA-complete: StoqMA-hard at some exponent, in StoqMA at
every exponent. -/
def StoqMAComplete (S : List LocalTerm) : Prop :=
  (∃ c : ℕ, StoqMAHard sPlusCodec.encode (KPlus S c)) ∧
    ∀ c : ℕ, InStoqMA (SingleInteraction.onCodes sPlusCodec (KPlus S c))

/-- The `S⁺`-Hamiltonian problem is NP-complete. -/
def NPComplete (S : List LocalTerm) : Prop :=
  (∃ c : ℕ, NPHard sPlusCodec.encode (KPlus S c)) ∧
    ∀ c : ℕ, InNP (SingleInteraction.onCodes sPlusCodec (KPlus S c))

/-- The `S⁺`-Hamiltonian problem is QMA-complete. -/
def QMAComplete (S : List LocalTerm) : Prop :=
  (∃ c : ℕ, QMAHard sPlusCodec.encode (KPlus S c)) ∧
    ∀ c : ℕ, InQMA (SingleInteraction.onCodes sPlusCodec (KPlus S c))

/-- The `S⁺`-Hamiltonian problem is in (promise-)BPP at every exponent. -/
def InBPP (S : List LocalTerm) : Prop :=
  ∀ c : ℕ, InPromiseBPP (SingleInteraction.onCodes sPlusCodec (KPlus S c))

/-- The `S⁺`-Hamiltonian problem is polynomial-time reducible to the `T⁺`-Hamiltonian problem. -/
def ReducesTo (S T : List LocalTerm) : Prop :=
  ∀ c : ℕ, ∃ c' : ℕ,
    Nonempty (PolynomialManyOne sPlusCodec.encode sPlusCodec.encode (KPlus S c) (KPlus T c'))

end EPRPhase


