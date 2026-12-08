-- Prove2me | Definitions.hex_38.hex_b2.Def_EPRPhase_Gadget
-- name    : EPRPhase_Gadget
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:19:18.306728+00:00
-- url     : https://prove2.me/theorems/38b200ac-6898-5867-8b6a-01684c6af898
-- title:
--   Gadget Hamiltonians $H_K(\tilde G)$, parity, bit flips, the strengths $t^X_u,t^Y_u,t^Z_u$, logical Paulis and the ground-space projector
-- statement:
--   For $\tilde n$ qubits and a finite set $E$ of pairs with weights $w$: $H_K(\tilde G)=\sum_{(u,v)\in E}w_{uv}K_{u,v}$ (§3.1, p. 12).
--   - $z$ has even parity if it has an even number of ones; $\bar z$ flips every bit; $\bar z^{(u)}$ flips every bit except bit $u$; $\prod_iX_i$ maps $|z\rangle$ to $|\bar z\rangle$.
--   - For a vector $\chi$ with amplitudes $\alpha_z$: $t^X_u=\sum_{z\in B}\alpha_z^*\alpha_{\bar z^{(u)}}$, $t^Y_u=\sum_{z\in B}\alpha_z^*(-1)^{z_u}\alpha_{\bar z^{(u)}}$, $t^Z_u=\sum_{z\in B}|\alpha_z|^2(-1)^{z_u}$ ($B$ the even-parity strings; Lemma 4, p. 13).
--   - $O^{(L)}=\sum_{i,j}O_{ij}|e_i\rangle\langle e_j|$ is the single-qubit operator $O$ in the basis $e_0,e_1$.
--   - $P_-$ is the orthogonal projector onto the ground space (eigenspace of the least eigenvalue), so $O_{--}=P_-OP_-$ (§2.2, p. 10).
-- source:
--   Marwaha, Sud, A complexity phase transition at the EPR Hamiltonian, arXiv:2604.13026v1, §2.2, p. 10; §3.1, p. 12; Lemma 4, p. 13; Appendix B, pp. 24–25

import Mathlib
import Definitions.hex_7f.hex_fa.Def_SingleInteraction_Supplement_Linalg
import Definitions.hex_0f.hex_b0.Def_EPRPhase_Pauli

/-!
# Gadget Hamiltonians `H_K(G̃)` and the logical Paulis of Lemma 4

Marwaha and Sud, arXiv:2604.13026v1, §3.1 (p. 12: "`H_K(G)` denotes the Hamiltonian formed by the
interaction `K` on the edges `E` weighted by the edge weights `w`"), Lemma 4 (p. 13) and its proof
(Appendix B, pp. 24–25).

Conventions.
* A weighted graph on `[ñ] = Fin ñ` is a finite set `E` of pairs `(u, v)` with `u < v` (each
  undirected edge once) and weights `w`; positivity of the weights is a hypothesis where it is used.
  `H_K(G̃) = Σ_{(u,v) ∈ E} w_uv K_{u,v}`.
* Bit strings are `z : Fin ñ → Fin 2`. `z` has even parity if it has an even number of ones.
  `z̄` flips every bit; `z̄^(u)` flips every bit except bit `u` (the string written `\overline{z}^{(u)}`
  in Lemma 4: `z̄` with bit `u` flipped back).
* `allX ñ = Π_{i ∈ [ñ]} X_i`, the matrix with `(Π X_i)|z⟩ = |z̄⟩`.
* Amplitudes `α_z` of a vector `χ` are `χ z`; `t^X_u, t^Y_u, t^Z_u` are the printed sums over the
  even-parity strings `B`.
* `logicalOp O e = Σ_{i,j} O_ij |e_i⟩⟨e_j|`: the single-qubit operator `O` acting in the
  two-dimensional space with basis `|0^(L)⟩ = e 0`, `|1^(L)⟩ = e 1` (the paper's `O^(L)`).
* `groundProj H` is the matrix of the orthogonal projector `P₋` onto the ground space of `H` (the
  eigenspace of the least eigenvalue, the published `SingleInteraction.Supplement.groundSpace`), so
  `O₋₋ = P₋ O P₋` (§2.2, p. 10) is `groundProj H * O * groundProj H`.
-/

noncomputable section

open Matrix SingleInteraction.Supplement

namespace EPRPhase

/-- `H_K(G̃) = Σ_{(u,v) ∈ E} w_uv K_{u,v}`. -/
def graphHam {n : ℕ} (K : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ) (E : Finset (Fin n × Fin n))
    (w : Fin n × Fin n → ℝ) : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  ∑ e ∈ E, ((w e : ℝ) : ℂ) • onPair K e.1 e.2

/-- `z` has even parity (an even number of ones). -/
def EvenParity {n : ℕ} (z : Fin n → Fin 2) : Prop :=
  (Finset.univ.filter fun i => z i = 1).card % 2 = 0

instance {n : ℕ} : DecidablePred (EvenParity (n := n)) := fun z => by
  unfold EvenParity; infer_instance

/-- `z̄`: every bit flipped. -/
def flipAll {n : ℕ} (z : Fin n → Fin 2) : Fin n → Fin 2 := fun i => 1 - z i

/-- `z̄^(u)`: every bit flipped except bit `u`. -/
def flipAllBut {n : ℕ} (u : Fin n) (z : Fin n → Fin 2) : Fin n → Fin 2 :=
  fun i => if i = u then z i else 1 - z i

/-- `Π_{i ∈ [n]} X_i`. -/
def allX (n : ℕ) : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  fun s t => if s = flipAll t then 1 else 0

/-- The sign `(−1)^{z_u}`. -/
def bitSign {n : ℕ} (z : Fin n → Fin 2) (u : Fin n) : ℂ := if z u = 1 then -1 else 1

/-- `t^X_u = Σ_{z ∈ B} α*_z α_{z̄^(u)}`. -/
def tX {n : ℕ} (χ : (Fin n → Fin 2) → ℂ) (u : Fin n) : ℂ :=
  ∑ z ∈ Finset.univ.filter EvenParity, star (χ z) * χ (flipAllBut u z)

/-- `t^Y_u = Σ_{z ∈ B} α*_z (−1)^{z_u} α_{z̄^(u)}`. -/
def tY {n : ℕ} (χ : (Fin n → Fin 2) → ℂ) (u : Fin n) : ℂ :=
  ∑ z ∈ Finset.univ.filter EvenParity, star (χ z) * bitSign z u * χ (flipAllBut u z)

/-- `t^Z_u = Σ_{z ∈ B} |α_z|² (−1)^{z_u}`. -/
def tZ {n : ℕ} (χ : (Fin n → Fin 2) → ℂ) (u : Fin n) : ℂ :=
  ∑ z ∈ Finset.univ.filter EvenParity, ((Complex.normSq (χ z) : ℝ) : ℂ) * bitSign z u

/-- `O^(L) = Σ_{i,j} O_ij |e_i⟩⟨e_j|`, the single-qubit operator `O` in the basis `e 0, e 1`. -/
def logicalOp {ι : Type*} (O : Matrix (Fin 2) (Fin 2) ℂ) (e : Fin 2 → ι → ℂ) : Matrix ι ι ℂ :=
  ∑ i : Fin 2, ∑ j : Fin 2, O i j • vecMulVec (e i) (star (e j))

/-- The matrix of the orthogonal projector `P₋` onto the ground space of `H` (§2.2, p. 10). -/
def groundProj {ι : Type*} [Fintype ι] [DecidableEq ι] (H : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  Matrix.toEuclideanLin.symm (groundSpace H).starProjection.toLinearMap

end EPRPhase


