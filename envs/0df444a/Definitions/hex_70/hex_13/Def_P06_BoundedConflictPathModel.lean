-- Prove2me | Definitions.hex_70.hex_13.Def_P06_BoundedConflictPathModel
-- name    : P06_BoundedConflictPathModel
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-18T22:27:55.37003+00:00
-- url     : https://prove2.me/theorems/7013a345-171a-5625-8e2a-40b566bda5b0
-- title:
--   Explicit query paths and ordinary polynomial lifts through Boolean slots
-- statement:
--   A path is a list of coordinate and outcome pairs. Its weight multiplies x_i for true and 1−x_i for false, retaining all repetitions. A conflict flag is one exactly when both outcomes occur at a coordinate. Certificates are polynomials in clause and Boolean slots over F₂[x]; the native substitution sends these slots to F_j and x_i²−x_i respectively. A lift vanishes at zero slots and substitutes to the path weight. For each nonempty coordinate set T of size at most d contained in the conflict set, the bad-path lift chooses one i in T and multiplies −Z_i by the weight after erasing the first occurrence of each outcome at i. Other sets contribute zero. The assembled certificate sums supplied lifts and these bad-path lifts over a finite indexed family.
-- source:
--   New Lean formalization of the explicit-path algebra in P06:v3:20261218T114545Z:01, proof paragraphs 1–2 (parent 43b127d0c7003ab0db806c375bc1201f4898c549; a5d37335.json SHA-256 2fc3b41c0c5a76c930c280dc7ea23c3e2718e53b94a677a78e08318a0b6d9a5f). The support promise uses the public theorem P06_ConflictSelectorHierarchy. No graph compression, path-discovery, automaton, circuit-size or general IPS result is claimed.

import Definitions.hex_15.hex_1a.Def_P06_ConflictSelectorModel
import Mathlib.Algebra.MvPolynomial.CommRing

namespace ConflictPath
open MvPolynomial ConflictSelector

abbrev Path (ι : Type) := List (ι × Bool)
abbrev Cert (ι J : Type) := MvPolynomial (J ⊕ ι) (Poly ι)

variable {ι J P : Type}

noncomputable def factor (q : ι × Bool) : Poly ι := if q.2 then X q.1 else 1 - X q.1

noncomputable def weight (p : Path ι) : Poly ι := (p.map factor).prod

noncomputable def native (F : J → Poly ι) : J ⊕ ι → Poly ι
  | .inl j => F j
  | .inr i => X i ^ 2 - X i

def Lifts (F : J → Poly ι) (p : Path ι) (A : Cert ι J) : Prop :=
  eval 0 A = 0 ∧ eval (native F) A = weight p

noncomputable def clause (j : J) (r : Poly ι) : Cert ι J := X (.inl j) * C r

variable [DecidableEq ι]

def flags (p : Path ι) (i : ι) : B :=
  if (i, true) ∈ p ∧ (i, false) ∈ p then 1 else 0

def residual (p : Path ι) (i : ι) : Path ι :=
  (p.erase (i, true)).erase (i, false)

noncomputable def replacePair (J : Type) (p : Path ι) (i : ι) : Cert ι J :=
  -X (.inr i) * C (weight (residual p i))

variable [Fintype ι]

noncomputable def term (J : Type) (p : Path ι) (T : Finset ι) : Cert ι J :=
  if h : T.Nonempty then
    if T ⊆ active (flags p) then replacePair J p (Classical.choose h) else 0
  else 0

noncomputable def bad (J : Type) (d : ℕ) (p : Path ι) : Cert ι J :=
  ∑ T ∈ (Finset.univ : Finset ι).powerset.filter (fun T => 1 ≤ T.card ∧ T.card ≤ d), term J p T

def Bounded (d : ℕ) (p : Path ι) : Prop :=
  1 ≤ (active (flags p)).card ∧ (active (flags p)).card ≤ d

def Valid (F : J → Poly ι) (d : ℕ) (p : Path ι) : Option (Cert ι J) → Prop
  | some A => Lifts F p A
  | none => Bounded d p

noncomputable def assemble [Fintype P] (d : ℕ) (paths : P → Path ι)
    (given : P → Option (Cert ι J)) : Cert ι J :=
  ∑ k, (given k).getD (bad J d (paths k))

def Statement : Prop :=
  ∀ {ι J : Type} [Fintype ι] [DecidableEq ι] (F : J → Poly ι) (d : ℕ),
    (∀ p : Path ι, ∀ i ∈ active (flags p),
      (residual p i).length = p.length - 2 ∧
      (weight (residual p i)).totalDegree ≤ p.length - 2 ∧ Lifts F p (replacePair J p i)) ∧
    (∀ p : Path ι, (bad J d p).totalDegree ≤ 1 ∧ eval 0 (bad J d p) = 0 ∧
      eval (native F) (bad J d p) = C (eval (flags p) (selector ι d)) * weight p ∧
      (Bounded d p → Lifts F p (bad J d p))) ∧
    (∀ (p : Path ι) (j : J) (r : Poly ι), F j * r = weight p → Lifts F p (clause j r)) ∧
    (∀ {P : Type} [Fintype P] (paths : P → Path ι) (given : P → Option (Cert ι J)),
      (∑ k, weight (paths k)) = 1 → (∀ k, Valid F d (paths k) (given k)) →
      eval 0 (assemble d paths given) = 0 ∧ eval (native F) (assemble d paths given) = 1)

end ConflictPath


