-- Prove2me | Definitions.hex_03.hex_5a.Def_RedundancyFreeHam_Polymer
-- name    : RedundancyFreeHam_Polymer
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:24:31.878481+00:00
-- url     : https://prove2.me/theorems/035a212e-d67d-57d9-8824-3b02e7871e48
-- title:
--   Inputs and free energy of the Section III problem (canonical realization, $Z=\mathrm{tr}\,e^{\beta H}$)
-- statement:
--   An input consists of a graph $G$ on $n$ vertices (an edge list), one rational coupling $J_i$ per vertex, a rational inverse temperature $\beta$ and an accuracy $\varepsilon=1/k$. The Hamiltonian is the canonical realization $H=\sum_iJ_iO_i$ of $G$ (Eq. (2)); in the Pauli redundancy-free case the partition function depends only on $G$ and $J$ (p. 2). The partition function and free energy are
--
--   $$Z=\operatorname{tr}\exp[\beta H]=1+\sum_{k\ge1}\frac{\beta^k}{k!}\operatorname{tr}(H^k),\qquad F=\log Z,$$
--
--   with the normalized trace (p. 4). An input is admissible for a degree bound $d$ and a value $\kappa$ when $G$ has maximum degree at most $d$, $|J_i|\le1$, $\beta\ge0$, $\beta^2d\le\kappa$ and $k\ge1$.
--
--   **Formalization Note** Couplings and $\beta$ are binary rationals; $k$ is written in unary, so that a running time polynomial in $n$ and $1/\varepsilon$ is polynomial in the input length.
-- source:
--   Hastings, Schmidhuber, On The Complexity of Redundancy-Free Quantum Hamiltonians, arXiv:2610.03697v1, Section I, p. 2; Section III, Eqs. (18)-(25), pp. 4-8

import Mathlib
import Definitions.hex_27.hex_db.Def_RedundancyFreeHam_Glass

open Matrix
open OAI.ContinuumCoulomb OAI.ContinuumCoulomb.BinaryEncoding

namespace RedundancyFreeHam

/-!
# The Section III problem: the free energy of a canonical redundancy-free Hamiltonian

arXiv:2610.03697v1, Section I, p. 2 ("In section III, we show that for sufficiently small κ …");
Section III, Eqs. (18)–(25), pp. 4–8; complexity count, p. 8.

* In the Pauli redundancy-free case the partition function depends only on the anticommutation
  graph `G` and the couplings `J` (p. 2); the input is a graph on `Fin N` (edge list) with one
  coupling per vertex, realized by the canonical realization (Eq. (2)) `H = Σ_i J_i O_i`.
* `Z = tr exp[βH]` with the normalized trace (Section III, p. 4: `Z = 1 + Σ_{k≥1} β^k/k! tr(H^k)`)
  and `F = log Z`.
* An input is `((N, edges), (J, (β, k)))` with `J` a list of binary rationals, `β` a binary
  rational and the accuracy `ε = 1/k` given by `k` in unary, so that "time polynomial in `n` and
  `1/ε`" is polynomial time in the input length.
-/

/-- Inputs `((N, edge list), (couplings, (β, k)))`; the accuracy is `ε = 1/k`. -/
abbrev PolymerInput := (ℕ × List (ℕ × ℕ)) × (List BinaryRational × (BinaryRational × ℕ))

/-- Binary encoding of inputs; `k` is written in unary. -/
def polymerCodec : Codec PolymerInput :=
  pair (pair natural (list (pair natural natural)))
    (pair (list binaryRationalCodec) (pair binaryRationalCodec unary))

/-- The coupling of vertex `i` (`0` outside the list). -/
def inputCoupling (x : PolymerInput) (i : Fin x.1.1) : ℝ :=
  (((x.2.1.getD i.val ⟨0, 1⟩).value : ℚ) : ℝ)

open Classical in
/-- The canonical-realization Hamiltonian `H = Σ_i J_i O_i` of the input graph. -/
noncomputable def inputHam (x : PolymerInput) :
    Matrix (QBasis (Fin x.1.1)) (QBasis (Fin x.1.1)) ℂ :=
  hamiltonian (inputCoupling x) (fun i => pauliString (canonicalString (graphOf x.1.1 x.1.2) i))

/-- The free energy `F = log Z`, `Z = tr exp[βH]` with the normalized trace. -/
noncomputable def inputFreeEnergy (x : PolymerInput) : ℝ :=
  Real.log (((Fintype.card (QBasis (Fin x.1.1)) : ℝ))⁻¹ *
    (NormedSpace.exp ((((x.2.2.1.value : ℚ) : ℝ) : ℂ) • inputHam x)).trace.re)

open Classical in
/-- An admissible input for degree bound `d` and `κ`: endpoints in range, one coupling per vertex,
maximum degree `≤ d`, `|J_i| ≤ 1`, `β ≥ 0`, `β² d ≤ κ`, and `k ≥ 1`. -/
def PolymerValid (d : ℕ) (κ : ℝ) (x : PolymerInput) : Prop :=
  (∀ p ∈ x.1.2, p.1 < x.1.1 ∧ p.2 < x.1.1) ∧ x.2.1.length = x.1.1 ∧
    (∀ v, (graphOf x.1.1 x.1.2).degree v ≤ d) ∧ (∀ i, |inputCoupling x i| ≤ 1) ∧
    0 ≤ (((x.2.2.1.value : ℚ) : ℝ)) ∧ (((x.2.2.1.value : ℚ) : ℝ)) ^ 2 * d ≤ κ ∧ 1 ≤ x.2.2.2

end RedundancyFreeHam


