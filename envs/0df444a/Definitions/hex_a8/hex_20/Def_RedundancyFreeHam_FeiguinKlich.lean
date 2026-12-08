-- Prove2me | Definitions.hex_a8.hex_20.Def_RedundancyFreeHam_FeiguinKlich
-- name    : RedundancyFreeHam_FeiguinKlich
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:23:34.678019+00:00
-- url     : https://prove2.me/theorems/a8201d59-df4b-53cb-b597-8d261eaea789
-- title:
--   The Feiguin–Klich Hamiltonian $H_{FK}=\sum_i\mathcal P_i(\beta)^\dagger\mathcal P_i(\beta)$ and path counts $n(i,j,\ell)$
-- statement:
--   Consider qudits of dimension $D$ on the vertices of a graph of maximum degree at most $d$, and $H=\sum_{(i,j)\in E}O_{i,j}$ with Hermitian two-site terms, $\|O_{i,j}\|\le1$. Take a left and a right copy and $H_L=H\otimes I$. Let $P_i$ project orthogonally to the maximally entangled state of site $i$ (between $L_i$ and $R_i$), and
--
--   $$\mathcal P_i(\beta)=e^{-\beta H_L/2}P_ie^{\beta H_L/2},\qquad h^{fk}_i(\beta)=\mathcal P_i(\beta)^\dagger\mathcal P_i(\beta),\qquad H_{FK}=\sum_ih^{fk}_i(\beta)$$
--
--   (Eqs. (79)-(80)). The thermofield double is $(e^{-\beta H/2}\otimes I)\Psi_{\rm ME}$, and $n(i,j,\ell)$ is the number of paths of length $\ell$ from $i$ to $j$.
--
--   **Formalization Note** The paper prints "a graph of degree at most G"; every statement of the section uses $\beta d$, so the degree bound is $d$. Terms are assigned to edges $\{i,j\}$ with $i<j$.
-- source:
--   Hastings, Schmidhuber, On The Complexity of Redundancy-Free Quantum Hamiltonians, arXiv:2610.03697v1, Section VII, Eqs. (79)-(80), p. 22; Lemma 7, p. 24

import Mathlib
import Definitions.hex_04.hex_8e.Def_RedundancyFreeHam_Basic

open Matrix
open scoped Kronecker

namespace RedundancyFreeHam

/-!
# The Feiguin–Klich Hamiltonian of a general Hamiltonian on an interaction graph

arXiv:2610.03697v1, Section VII, Eqs. (79)–(80), p. 22; Lemmas 4–7 and Theorem 3, pp. 23–25.

* Sites `Fin n`, a qudit of dimension `D` on each site; a graph `G` on the sites of maximum degree
  at most `d` (printed "degree at most G", p. 22; every statement uses `βd`), and
  `H = Σ_{(i,j) ∈ E} O_{i,j}` with `O_{i,j}` a Hermitian operator on sites `i, j`, `‖O_{i,j}‖ ≤ 1`
  (one term per edge, `i < j`).
* Two copies `L`, `R`: basis `(Fin n → Fin D) × (Fin n → Fin D)`; `H_L = H ⊗ I`.
* `P_i` projects orthogonally to the maximally entangled state of site `i` (`L_i ⊗ R_i`);
  `𝒫_i(β) = e^{−βH_L/2} P_i e^{βH_L/2}` (non-Hermitian); `h^fk_i(β) = 𝒫_i(β)† 𝒫_i(β)`;
  `H_FK = Σ_i h^fk_i(β)` (Eqs. (79)–(80)).
* The thermofield double `Ψ_tf(β) = (e^{−βH/2} ⊗ I) Ψ_ME` (unnormalized; only its span is used).
* `n(i, j, ℓ)`: number of (simple) paths of length `ℓ` from `i` to `j` in `G` (Lemma 7).
-/

/-- A two-site operator `O` on sites `i, j` (basis `(s_i, s_j)`) embedded in the `n`-site space. -/
def embed2 {n D : ℕ} (i j : Fin n) (O : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ) :
    Matrix (Fin n → Fin D) (Fin n → Fin D) ℂ :=
  fun s t => if (∀ k, k ≠ i → k ≠ j → s k = t k) then O (s i, s j) (t i, t j) else 0

/-- Admissible data: `G` has maximum degree at most `d`, and each edge term `O i j` (`i < j`) is
Hermitian with operator norm at most one. -/
def FKAdmissible {n D : ℕ} (G : SimpleGraph (Fin n)) (d : ℕ)
    (O : Fin n → Fin n → Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ) : Prop :=
  (∀ i, ∀ s : Finset (Fin n), (∀ j ∈ s, G.Adj i j) → s.card ≤ d) ∧
    ∀ i j, G.Adj i j → i < j → (O i j).IsHermitian ∧ opNorm (O i j) ≤ 1

open Classical in
/-- `H = Σ_{(i,j) ∈ E, i < j} O_{i,j}`. -/
noncomputable def fkHam {n D : ℕ} (G : SimpleGraph (Fin n))
    (O : Fin n → Fin n → Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ) :
    Matrix (Fin n → Fin D) (Fin n → Fin D) ℂ :=
  ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => G.Adj p.1 p.2 ∧ p.1 < p.2),
    embed2 p.1 p.2 (O p.1 p.2)

/-- `H_L = H ⊗ I_R`. -/
noncomputable def fkHamL {n D : ℕ} (G : SimpleGraph (Fin n))
    (O : Fin n → Fin n → Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ) :
    Matrix ((Fin n → Fin D) × (Fin n → Fin D)) ((Fin n → Fin D) × (Fin n → Fin D)) ℂ :=
  fkHam G O ⊗ₖ (1 : Matrix (Fin n → Fin D) (Fin n → Fin D) ℂ)

/-- `P_i = I − |Φ_i⟩⟨Φ_i| ⊗ I`, `Φ_i = D^{−1/2} Σ_a |a⟩_{L_i}|a⟩_{R_i}`. -/
noncomputable def projME {n D : ℕ} (i : Fin n) :
    Matrix ((Fin n → Fin D) × (Fin n → Fin D)) ((Fin n → Fin D) × (Fin n → Fin D)) ℂ :=
  1 - fun xy x'y' =>
    if xy.1 i = xy.2 i ∧ x'y'.1 i = x'y'.2 i ∧
        (∀ k, k ≠ i → xy.1 k = x'y'.1 k ∧ xy.2 k = x'y'.2 k)
    then ((D : ℂ))⁻¹ else 0

/-- `𝒫_i(β) = e^{−βH_L/2} P_i e^{βH_L/2}`. -/
noncomputable def fkP {n D : ℕ} (G : SimpleGraph (Fin n))
    (O : Fin n → Fin n → Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ) (β : ℝ) (i : Fin n) :
    Matrix ((Fin n → Fin D) × (Fin n → Fin D)) ((Fin n → Fin D) × (Fin n → Fin D)) ℂ :=
  NormedSpace.exp (-((β / 2 : ℝ) : ℂ) • fkHamL G O) * projME i *
    NormedSpace.exp (((β / 2 : ℝ) : ℂ) • fkHamL G O)

/-- `h^fk_i(β) = 𝒫_i(β)† 𝒫_i(β)` (Eq. (80)). -/
noncomputable def fkH {n D : ℕ} (G : SimpleGraph (Fin n))
    (O : Fin n → Fin n → Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ) (β : ℝ) (i : Fin n) :
    Matrix ((Fin n → Fin D) × (Fin n → Fin D)) ((Fin n → Fin D) × (Fin n → Fin D)) ℂ :=
  (fkP G O β i)ᴴ * fkP G O β i

/-- The Feiguin–Klich Hamiltonian `H_FK = Σ_i h^fk_i(β)` (Eq. (79)). -/
noncomputable def fkTotal {n D : ℕ} (G : SimpleGraph (Fin n))
    (O : Fin n → Fin n → Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ) (β : ℝ) :
    Matrix ((Fin n → Fin D) × (Fin n → Fin D)) ((Fin n → Fin D) × (Fin n → Fin D)) ℂ :=
  ∑ i, fkH G O β i

/-- The (unnormalized) thermofield double `(e^{−βH/2} ⊗ I) Ψ_ME`. -/
noncomputable def fkTFD {n D : ℕ} (G : SimpleGraph (Fin n))
    (O : Fin n → Fin n → Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ) (β : ℝ) :
    (Fin n → Fin D) × (Fin n → Fin D) → ℂ :=
  ketOp (NormedSpace.exp (-((β / 2 : ℝ) : ℂ) • fkHam G O))

/-- Dimension of the kernel of a square matrix. -/
noncomputable def kerDim {κ : Type*} [Fintype κ] [DecidableEq κ] (M : Matrix κ κ ℂ) : ℕ :=
  Module.finrank ℂ (LinearMap.ker (Matrix.toLin' M))

open Classical in
/-- `n(i, j, ℓ)`: the number of paths (walks without repeated vertices) of length `ℓ` from `i`
to `j` in `G`. -/
noncomputable def pathCount {n : ℕ} (G : SimpleGraph (Fin n)) (i j : Fin n) (ℓ : ℕ) : ℕ :=
  ((G.finsetWalkLength ℓ i j).filter (fun p => p.IsPath)).card

end RedundancyFreeHam


