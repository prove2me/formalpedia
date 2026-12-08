-- Prove2me | Definitions.hex_73.hex_c0.Def_BipartiteQS_Purification_RelEnt
-- name    : BipartiteQS_Purification_RelEnt
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T13:00:32.34465+00:00
-- url     : https://prove2.me/theorems/73c081b7-94b9-5d44-891f-1fcdac7ed962
-- title:
--   State families, $E_R^{\mathcal C}$ and $E_R^{\mathcal C\infty}$ for a state family, admissible families, $S_{\rm PPT}$, $S_{\rm Sep}$, As Cont for $E_R^{\mathcal C\infty}$
-- statement:
--   All systems are finite-dimensional and logarithms are base 2.
--
--   - The **relative entropy** of states $\rho,\sigma$ is $S(\rho\|\sigma)=\operatorname{Tr}\rho(\log\rho-\log\sigma)$ if $\operatorname{supp}\rho\subseteq\operatorname{supp}\sigma$, and $+\infty$ otherwise (the published `AntisymEnt.relEnt`; the infimum over one set is the published `AntisymEnt.relEntEnt`).
--   - A **state family** $\mathcal C$ assigns to every pair of finite systems $A,B$ a set $\mathcal C_{A,B}$ of operators on $A\otimes B$. The **relative entropy of entanglement** is $E_R^{\mathcal C}(\rho)=\inf_{\sigma\in\mathcal C_{A,B}}S(\rho\|\sigma)\in[0,\infty]$, and its **regularisation** is $E_R^{\mathcal C\infty}(\rho)=\lim_{n\to\infty}E_R^{\mathcal C}(\rho^{\otimes n})/n$, with $\rho^{\otimes n}$ across the cut $A^n|B^n$.
--   - $\mathcal C$ is **admissible** if every $\mathcal C_{A,B}$ is a convex set of states containing the maximally mixed state $\mathbb 1/(|A||B|)$ (when $A,B\ne\emptyset$), and $\mathcal C$ is closed under three operations: tensor products ($\sigma\in\mathcal C_{A,B}$, $\sigma'\in\mathcal C_{A',B'}$ imply $\sigma\otimes\sigma'\in\mathcal C_{AA',BB'}$), local partial traces ($\sigma\in\mathcal C_{AA',BB'}$ implies $\operatorname{Tr}_{A'B'}\sigma\in\mathcal C_{A,B}$), and relabelling of the local bases by bijections $A\to A'$, $B\to B'$.
--   - $S_{\rm PPT}$ is the set of states whose partial transpose $(\rho^\Gamma)_{(a,b),(a',b')}=\rho_{(a,b'),(a',b)}$ is positive semidefinite. $S_{\rm Sep}$ is the convex hull of the product states $\sigma^A\otimes\sigma^B$. In every dimension these are the published `AntisymEnt.pptStates` and `AntisymEnt.sepStates`.
--   - $E_R^{\mathcal C\infty}$ is **asymptotically continuous** (the form of As Cont in Proposition 3.23) if two things hold: the limit defining $E_R^{\mathcal C\infty}(\rho)$ exists for every state; and there is a function $\delta$ with $\delta(\epsilon)\to0$ as $\epsilon\to0^+$ such that, in every finite bipartite system of dimension $d=|A||B|$, all states with $\|\rho-\sigma\|_1\le\epsilon$ satisfy $|E_R^{\mathcal C\infty}(\rho)-E_R^{\mathcal C\infty}(\sigma)|\le\delta(\epsilon)\log d$. Here $\|X\|_1=\operatorname{Tr}|X|$.
--
--   **Formalization Note** The published relative entropy is computed from the spectral decompositions with $0\log0=0$. On states it is real and nonnegative (Klein's inequality), so taking the nonnegative part changes no value. $E_R^{\mathcal C\infty}$ is a real `limUnder`; the asymptotic-continuity predicate asserts that the limit exists. The truncation $E_R^{\mathcal C}\mapsto$ real value is exact whenever $E_R^{\mathcal C}<\infty$, which holds when $\mathcal C_{A,B}$ contains the maximally mixed state. The three closure conditions in "admissible" are not in the thesis's statement; they are the hypotheses its proof uses (see Proposition 3.23). The function $\delta$ is fixed before the dimension.
-- source:
--   Christandl, The Structure of Bipartite Quantum States (2006), arXiv:quant-ph/0604183v1, Preliminaries (relative entropy), p. xix; Table 3.3, p. 106; partial transpose, p. 102; Proposition 3.23, pp. 120–121

import Mathlib
import Definitions.hex_31.hex_54.Def_EntPurification_Basic
import Definitions.hex_1b.hex_82.Def_EntPurification_Measures
import Definitions.hex_4d.hex_52.Def_BipartiteQS_Purification_Basic
import Definitions.hex_ab.hex_b7.Def_AntisymEnt_Basic
import Definitions.hex_4e.hex_09.Def_AntisymEnt_Measures

/-!
# Relative entropy of entanglement with respect to a family of sets of states, its regularisation, and As Cont

Christandl, *The Structure of Bipartite Quantum States* (PhD thesis, 2006),
arXiv:quant-ph/0604183v1: relative entropy (Preliminaries, p. xix), Table 3.3 (`E_R^C`,
`E_R^{C∞}`, p. 106, PDF 133), the partial transpose (p. 102, PDF 129), separable states,
and §3.3.3 / Proposition 3.23 (pp. 120–121, PDF 147–148).

A set of states `S_C` is given in every finite bipartite dimension at once: a *state family* `C`
assigns to every pair of finite systems `A, B` a set `C A B` of operators on `A ⊗ B`.
Logarithms are base 2; the trace norm is the unnormalised `‖X‖₁ = Tr |X|` (published
`EntPurification.traceNorm`); the local partial trace `Tr_{A'B'}` is the published
`EntPurification.tracePrimes`. The relative entropy in bits (`+∞` unless `supp ρ ⊆ supp σ`), the
relative entropy of entanglement with respect to one set, the separable states and the PPT states
are the published `AntisymEnt.relEnt`, `AntisymEnt.relEntEnt`, `AntisymEnt.sepStates` and
`AntisymEnt.pptStates`.
-/

open Matrix Filter Topology
open scoped Kronecker ComplexOrder ENNReal

namespace BipartiteQS.Purification

attribute [local instance] Classical.propDecidable

/-- A family of sets of bipartite operators, one set `C A B` for every pair of finite systems. -/
abbrev StateFamily : Type 1 :=
  ∀ (A B : Type) [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B],
    Set (Matrix (A × B) (A × B) ℂ)

/-- The relative entropy of entanglement with respect to `C` (Table 3.3, p. 106):
`E_R^C(ρ) = inf_{σ ∈ S_C} S(ρ‖σ)` (the table's `min`; values in `[0, ∞]`). -/
noncomputable def ER (C : StateFamily) {A B : Type} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B] (ρ : Matrix (A × B) (A × B) ℂ) : ℝ≥0∞ :=
  AntisymEnt.relEntEnt (C A B) ρ

/-- The regularised relative entropy of entanglement (Table 3.3, p. 106):
`E_R^{C∞}(ρ) = lim_{n→∞} E_R^C(ρ^{⊗n}) / n`, with `ρ^{⊗n}` across the cut `A^n | B^n`. As a
real `limUnder`, it is meaningful only where the limit exists; Proposition 3.23 asserts
existence explicitly. -/
noncomputable def ERreg (C : StateFamily) {A B : Type} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B] (ρ : Matrix (A × B) (A × B) ℂ) : ℝ :=
  limUnder atTop (fun n : ℕ => (ER C (EntPurification.tensorPow ρ n)).toReal / n)

/-- The admissibility conditions on a state family used in Proposition 3.23 (as corrected):
* (book) every `C A B` is a convex set of states containing the maximally mixed state
  `1/(|A||B|)` (when `A, B` are nonempty);
* (correction: used in the proof on p. 121 but not stated) `C` is closed under tensor products
  across the cut `AA' | BB'`, under the local partial trace `Tr_{A'B'}`, and under relabelling of
  the local bases by bijections `A ≃ A'`, `B ≃ B'` (this includes permuting the copies inside
  `A^n` and `B^n`). -/
structure IsAdmissibleFamily (C : StateFamily) : Prop where
  states : ∀ (A B : Type) [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (σ : Matrix (A × B) (A × B) ℂ), σ ∈ C A B → WildeQIT.IsDensityOperator σ
  convex : ∀ (A B : Type) [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B],
    Convex ℝ (C A B)
  maxMixed : ∀ (A B : Type) [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B],
    0 < Fintype.card (A × B) →
      ((1 / (Fintype.card (A × B) : ℝ) : ℝ) : ℂ) • (1 : Matrix (A × B) (A × B) ℂ) ∈ C A B
  tensor : ∀ (A B A' B' : Type) [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype A'] [DecidableEq A'] [Fintype B'] [DecidableEq B']
    (σ : Matrix (A × B) (A × B) ℂ) (σ' : Matrix (A' × B') (A' × B') ℂ),
    σ ∈ C A B → σ' ∈ C A' B' → tensorBip σ σ' ∈ C (A × A') (B × B')
  partialTrace : ∀ (A B A' B' : Type) [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype A'] [DecidableEq A'] [Fintype B'] [DecidableEq B']
    (σ : Matrix ((A × A') × (B × B')) ((A × A') × (B × B')) ℂ),
    σ ∈ C (A × A') (B × B') → EntPurification.tracePrimes σ ∈ C A B
  relabel : ∀ (A B A' B' : Type) [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype A'] [DecidableEq A'] [Fintype B'] [DecidableEq B']
    (e : A ≃ A') (f : B ≃ B') (σ : Matrix (A × B) (A × B) ℂ),
    σ ∈ C A B → Matrix.reindex (e.prodCongr f) (e.prodCongr f) σ ∈ C A' B'

/-- `S_PPT` (p. 102): the states whose partial transpose on Bob's system is positive
semidefinite, in every dimension (the published `AntisymEnt.pptStates`). -/
def pptStates : StateFamily := fun A B _ _ _ _ => AntisymEnt.pptStates A B

/-- `S_Sep`: the separable states, the convex hull of the product states, in every dimension (the
published `AntisymEnt.sepStates`). -/
def sepStates : StateFamily := fun A B _ _ _ _ => AntisymEnt.sepStates A B

/-- **As Cont** for the regularised relative entropy of entanglement `E_R^{C∞}`, in the form of
Proposition 3.23 (p. 120–121): the regularisation exists for every state, and there is a
function `δ` with `δ(ε) → 0` as `ε → 0⁺` such that, in every finite bipartite dimension
`d = |A|·|B|`, all states with `‖ρ − σ‖₁ ≤ ε` satisfy
`|E_R^{C∞}(ρ) − E_R^{C∞}(σ)| ≤ δ(ε) log₂ d`. The function `δ` is chosen before the
dimension. -/
def IsAsContReg (C : StateFamily) : Prop :=
  (∀ (A B : Type) [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
      (ρ : Matrix (A × B) (A × B) ℂ), WildeQIT.IsDensityOperator ρ →
      Tendsto (fun n : ℕ => (ER C (EntPurification.tensorPow ρ n)).toReal / n) atTop
        (𝓝 (ERreg C ρ))) ∧
  ∃ δ : ℝ → ℝ, Tendsto δ (𝓝[>] 0) (𝓝 0) ∧
    ∀ (A B : Type) [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
      (ρ σ : Matrix (A × B) (A × B) ℂ) (ε : ℝ),
      WildeQIT.IsDensityOperator ρ → WildeQIT.IsDensityOperator σ →
      EntPurification.traceNorm (ρ - σ) ≤ ε →
      |ERreg C ρ - ERreg C σ| ≤ δ ε * Real.logb 2 (Fintype.card (A × B))

end BipartiteQS.Purification


