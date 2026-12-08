-- Prove2me | Definitions.hex_0e.hex_b6.Def_FullyConnectedAreaLaw_Deviation
-- name    : FullyConnectedAreaLaw_Deviation
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:23:52.004586+00:00
-- url     : https://prove2.me/theorems/0eb6f836-2e55-5322-ac81-9ea430196c30
-- title:
--   Mean-field projectors P_i, Q_i, the deviation number M and its projectors Π_{≤z}, Π_{>z}
-- statement:
--   For reference vectors $|0\rangle_i\in\mathbb C^d$: $P_i=(|0\rangle\langle0|)_i$, $Q_i=1-P_i$ (S.65); $M=\sum_iQ_i$ (S.81). For a real $z$, $\Pi_{>z}$ is the projection onto the eigenspaces of $M$ with eigenvalue $>z$ (S.82) and $\Pi_{\le z}=1-\Pi_{>z}$.
--
--   **Formalization Note** For unit reference vectors, $M=\sum_{S\subseteq\Lambda}|S|\,\Pi_S$ with the orthogonal projectors $\Pi_S=\bigotimes_{i\in S}Q_i\bigotimes_{i\notin S}P_i$, so $\Pi_{>z}=\sum_{|S|>z}\Pi_S$ and $\Pi_{\le z}=\sum_{|S|\le z}\Pi_S$; these sums are the definitions.
-- source:
--   D. Kim and T. Kuwahara, Quantum complexity and generalized area law in fully connected models, arXiv:2411.02140v3, Eq. (S.65), SI p. 7 (PDF 18); Eqs. (S.81)-(S.82), SI p. 9 (PDF 20)

import Mathlib
import Definitions.hex_7c.hex_06.Def_FullyConnectedAreaLaw_Basic

set_option autoImplicit false

open scoped BigOperators Matrix

noncomputable section

namespace FullyConnectedAreaLaw

/-!
# Mean-field projectors `P_i`, `Q_i`, the deviation number `M` and the projectors `Π_{≤z}`, `Π_{>z}`

D. Kim and T. Kuwahara, arXiv:2411.02140v3, Eq. (S.65), SI p. 7 (PDF 18); Eqs. (S.81)-(S.82),
SI p. 9 (PDF 20); Corollary 5, SI p. 21 (PDF 32).

**Formalization Note.** For a family of reference vectors `e i ∈ ℂ^d` (the paper's `|0⟩_i`),
`P_i = (|0⟩⟨0|)_i` and `Q_i = 1 − P_i` act on site `i`, and `M = Σ_i Q_i`. For unit vectors the
`Q_i` are commuting projectors, so `M = Σ_{S ⊆ Λ} |S| Π_S` with the orthogonal projectors
`Π_S = ⊗_{i ∈ S} Q_i ⊗_{i ∉ S} P_i` (the tensor product is the matrix with entries
`Π_i (·)_{x_i y_i}`); the spectral projector of `M` onto eigenvalues `> z` is therefore
`Π_{>z} = Σ_{|S| > z} Π_S`, and `Π_{≤z} = 1 − Π_{>z} = Σ_{|S| ≤ z} Π_S`. The threshold `z` is real.
-/

open Classical

/-- The single-site projector `|0⟩⟨0|` onto the reference vector `e`. -/
def Ploc {d : ℕ} (e : Fin d → ℂ) : Matrix (Fin d) (Fin d) ℂ := ketbra e e

/-- The single-site projector `1 − |0⟩⟨0|`. -/
def Qloc {d : ℕ} (e : Fin d → ℂ) : Matrix (Fin d) (Fin d) ℂ := 1 - Ploc e

/-- `P_i = (|0⟩⟨0|)_i` on site `i` (Eq. (S.65)). -/
def Pproj {n d : ℕ} (e : Fin n → Fin d → ℂ) (i : Fin n) : Op n d := siteOp i (Ploc (e i))

/-- `Q_i = 1 − P_i` on site `i` (Eq. (S.65)). -/
def Qproj {n d : ℕ} (e : Fin n → Fin d → ℂ) (i : Fin n) : Op n d := siteOp i (Qloc (e i))

/-- The deviation number `M = Σ_{i ∈ Λ} Q_i` (Eq. (S.81)). -/
def devNumber {n d : ℕ} (e : Fin n → Fin d → ℂ) : Op n d := ∑ i : Fin n, Qproj e i

/-- The tensor product `⊗_i A_i` of single-site operators. -/
def prodOp {n d : ℕ} (A : Fin n → Matrix (Fin d) (Fin d) ℂ) : Op n d :=
  fun x y => ∏ i : Fin n, A i (x i) (y i)

/-- `Π_S = ⊗_{i ∈ S} Q_i ⊗_{i ∉ S} P_i`: exactly the sites of `S` deviate from `|0⟩`. -/
def sectorProj {n d : ℕ} (e : Fin n → Fin d → ℂ) (S : Finset (Fin n)) : Op n d :=
  prodOp fun i => if i ∈ S then Qloc (e i) else Ploc (e i)

/-- `Π_{≤z}`: the spectral projector of `M` onto eigenvalues `≤ z` (at most `z` deviations). -/
def piLe {n d : ℕ} (e : Fin n → Fin d → ℂ) (z : ℝ) : Op n d :=
  ∑ S ∈ (Finset.univ.filter fun S : Finset (Fin n) => (S.card : ℝ) ≤ z), sectorProj e S

/-- `Π_{>z}`: the spectral projector of `M` onto eigenvalues `> z` (Eq. (S.82)). -/
def piGt {n d : ℕ} (e : Fin n → Fin d → ℂ) (z : ℝ) : Op n d :=
  ∑ S ∈ (Finset.univ.filter fun S : Finset (Fin n) => z < (S.card : ℝ)), sectorProj e S

end FullyConnectedAreaLaw


