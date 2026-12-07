-- Prove2me | Definitions.hex_98.hex_e8.Def_QTimeLock_Experiments
-- name    : QTimeLock_Experiments
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:12:08.543014+00:00
-- url     : https://prove2.me/theorems/98e8851f-4c33-551d-b83a-e7547e2d33f0
-- title:
--   The one-wayness experiments of Section 5.1 (list game, experiment $G$, $\lambda$-fold repetition)
-- statement:
--   A family $\{U_a\}_{a\in\{0,1\}^k}$ of unitaries on $\mathbb C^{2^n}$ hides a uniform pair $(a,x)\in\{0,1\}^k\times\{0,1\}^n$ in the state $U_a|x\rangle$. The **overlap condition** with parameter $\varepsilon$ is
--   $$|\langle x|U_a^\dagger U_{a'}|x'\rangle|\le\varepsilon\qquad\text{for all distinct pairs }(a,x)\neq(a',x').$$
--
--   1. **List experiment (Lemma 5.3).** The adversary measures $U_a|x\rangle$ with a POVM $\{M_L\}$ whose outcomes are sets $L$ of candidate pairs. It wins if $(a,x)\in L$.
--   2. **Experiment $G$ (Lemma 5.4).** Take a random oracle $H:\{0,1\}^k\times\{0,1\}^n\to\{0,1\}^\lambda$ and set $z=H(a,x)$. The adversary receives $U_a|x\rangle$ and $z$, makes $r$ query rounds to $H$ and outputs $(a',x')$. Then $G=1$ iff $(a',x')=(a,x)$.
--   3. **$\lambda$-fold experiment (Corollary 5.5).** Take $\lambda$ independent copies of $G$ with oracles $H_1,\dots,H_\lambda$. The adversary acts jointly on all copies and wins iff all $\lambda$ pairs are correct.
--
--   All probabilities are averaged over the oracles, the hidden pairs and the adversary's measurements.
-- source:
--   Ananth, Lin, Quantum Time-Lock Puzzles in the Quantum Random Oracle Model, arXiv:2609.38894v1, pp. 17–20, Lemmas 5.3, 5.4, Corollary 5.5

import Mathlib
import Definitions.hex_9b.hex_ed.Def_QTimeLock_QROM

set_option autoImplicit false

open scoped Matrix ComplexOrder

noncomputable section

namespace QTimeLock

/-! # The one-wayness experiments of Section 5.1 (pp. 17–20)

A family `{U_a}_{a∈{0,1}^k}` of unitaries on `ℂ^{2^n}` hides a uniform pair
`(a, x) ∈ {0,1}^k × {0,1}^n` in the state `U_a|x⟩`. -/

/-- The candidate pairs `(a, x) ∈ {0,1}^k × {0,1}^n`. -/
abbrev Pairs (k n : ℕ) := (Fin k → ZMod 2) × (Fin n → ZMod 2)

/-- The hidden-pair state `U_a|x⟩`. -/
def hiddenVec {k n : ℕ} (U : (Fin k → ZMod 2) → Matrix (Qb (Fin n)) (Qb (Fin n)) ℂ)
    (p : Pairs k n) : Qb (Fin n) → ℂ :=
  U p.1 *ᵥ ket p.2

/-- The overlap condition of Lemmas 5.3 and 5.4: `|⟨x|U_a^† U_{a'}|x'⟩| ≤ ε` for any distinct pairs
`(a, x) ≠ (a', x')`. -/
def OverlapLE {k n : ℕ} (U : (Fin k → ZMod 2) → Matrix (Qb (Fin n)) (Qb (Fin n)) ℂ) (ε : ℝ) :
    Prop :=
  ∀ p p' : Pairs k n, p ≠ p' → ‖braket (hiddenVec U p) (hiddenVec U p')‖ ≤ ε

/-- **The list experiment of Lemma 5.3** (p. 17). The adversary, computationally unbounded, measures
one copy of `U_a|x⟩` with a POVM `{M_L}` whose outcomes are lists (sets) `L` of candidate pairs; it
wins if `(a, x) ∈ L`. Winning probability, over uniform `(a, x)` and the measurement. -/
def listWinProb {k n : ℕ} (U : (Fin k → ZMod 2) → Matrix (Qb (Fin n)) (Qb (Fin n)) ℂ)
    (M : Finset (Pairs k n) → Matrix (Qb (Fin n)) (Qb (Fin n)) ℂ) : ℝ :=
  avg fun p : Pairs k n =>
    ∑ L ∈ Finset.univ.filter (fun L : Finset (Pairs k n) => p ∈ L),
      probOf (M L) (outer (hiddenVec U p) (hiddenVec U p))

/-- The single random oracle `H : {0,1}^k × {0,1}^n → {0,1}^λ` of Lemma 5.4 (pairs as bit strings
indexed by `Fin k ⊕ Fin n`). -/
def tagSpec (k n lam : ℕ) : OracleSpec where
  O := Unit
  In := fun _ => Fin k ⊕ Fin n
  Out := fun _ => Fin lam

/-- The `λ` independent random oracles `H_1, …, H_λ : {0,1}^k × {0,1}^n → {0,1}^λ` of
Corollary 5.5. -/
def tagSpecRep (k n lam : ℕ) : OracleSpec where
  O := Fin lam
  In := fun _ => Fin k ⊕ Fin n
  Out := fun _ => Fin lam

/-- The challenge `|z⟩ ⊗ ψ` on the register (tag, token) with basis `{0,1}^λ × {0,1}^n`. -/
def taggedVec {n lam : ℕ} (z : Fin lam → ZMod 2) (ψ : Qb (Fin n) → ℂ) :
    (Fin lam → ZMod 2) × Qb (Fin n) → ℂ :=
  fun zy => if zy.1 = z then ψ zy.2 else 0

/-- **Experiment `G` of Lemma 5.4** (p. 19): `Pr[G = 1]`. A random oracle `H`; uniform `(a, x)`;
`z := H(a, x)`; the adversary receives one copy of `U_a|x⟩` and `z`, makes `r` query rounds to `H`
and outputs `(a', x')`; `G = 1` iff `(a', x') = (a, x)`. Averaged over `H`, `(a, x)` and the
adversary's measurements. -/
def gameG {k n lam r : ℕ} (U : (Fin k → ZMod 2) → Matrix (Qb (Fin n)) (Qb (Fin n)) ℂ)
    (A : QAdv (tagSpec k n lam) ((Fin lam → ZMod 2) × Qb (Fin n)) (Pairs k n) r) : ℝ :=
  oracleAvg (tagSpec k n lam) fun H =>
    avg fun p : Pairs k n =>
      A.outProb H
        (outer (taggedVec (H () (Sum.elim p.1 p.2)) (hiddenVec U p))
          (taggedVec (H () (Sum.elim p.1 p.2)) (hiddenVec U p))) p

/-- **The `λ`-fold experiment of Corollary 5.5** (p. 20): `Pr[(a'ᵢ, x'ᵢ) = (aᵢ, xᵢ) for every i]`.
Independent uniform `(aᵢ, xᵢ)` and random oracles `H_i`; the adversary receives all challenges
`⊗ᵢ |zᵢ⟩ ⊗ U_{aᵢ}|xᵢ⟩` with `zᵢ = H_i(aᵢ, xᵢ)`, makes `r` query rounds with arbitrary joint quantum
computation, and outputs one candidate pair per copy. -/
def gameRep {k n lam r : ℕ} (U : (Fin k → ZMod 2) → Matrix (Qb (Fin n)) (Qb (Fin n)) ℂ)
    (A : QAdv (tagSpecRep k n lam) (Fin lam → (Fin lam → ZMod 2) × Qb (Fin n))
      (Fin lam → Pairs k n) r) : ℝ :=
  oracleAvg (tagSpecRep k n lam) fun H =>
    avg fun ps : Fin lam → Pairs k n =>
      A.outProb H
        (outer (piKet fun i => taggedVec (H i (Sum.elim (ps i).1 (ps i).2)) (hiddenVec U (ps i)))
          (piKet fun i => taggedVec (H i (Sum.elim (ps i).1 (ps i).2)) (hiddenVec U (ps i)))) ps

end QTimeLock


