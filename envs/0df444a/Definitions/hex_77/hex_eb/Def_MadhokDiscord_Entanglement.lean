-- Prove2me | Definitions.hex_77.hex_eb.Def_MadhokDiscord_Entanglement
-- name    : MadhokDiscord_Entanglement
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:36:36.51462+00:00
-- url     : https://prove2.me/theorems/77ebe8f6-e76f-5d46-be32-ce4cbaaaf36b
-- title:
--   Entanglement of formation $E_F$ and entanglement cost $E_C$ as regularized $E_F$
-- statement:
--   * **Entanglement of formation**: $E_F(\sigma_{AB})=\min\sum_kq_kS(\mathrm{Tr}_B|\varphi_k\rangle\langle\varphi_k|)$ over decompositions $\sigma=\sum_kq_k|\varphi_k\rangle\langle\varphi_k|$ into finitely many unit vectors with probability weights.
--   * **Entanglement cost** in the paper's sense, "the regularized version of the entanglement of formation": $E_C(\sigma)=\lim_nE_F(\sigma^{\otimes n})/n$, with $\sigma^{\otimes n}$ bipartite as $A^n|B^n$.
--
--   **Formalization Note** The minimum is `sInf` (nonempty and bounded below by 0 for a density matrix); finite decompositions suffice in finite dimension. $E_C$ is `limUnder`; the statement using it also asserts convergence. The operational entanglement cost is not defined: its equality with the regularized $E_F$ is quoted from ref. [3].
-- source:
--   Madhok, Datta, arXiv:1008.4135v2, p. 2 (display after Eq. (4))

import Definitions.hex_b5.hex_b9.Def_MadhokDiscord_Basic

open Filter Topology

namespace MadhokDiscord

/-!
# Entanglement of formation and its regularization

Madhok, Datta, arXiv:1008.4135v2, p. 2 (display after Eq. (4)): "E_C(·) is the entanglement
cost, the regularized version of the entanglement of formation [3]".
-/

variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- **Entanglement of formation** `E_F(σ_AB) = min Σ_k q_k S(Tr_B |φ_k⟩⟨φ_k|)` over the
decompositions `σ = Σ_k q_k |φ_k⟩⟨φ_k|` into finitely many unit vectors `φ_k` with probability
weights `q_k` (ref. [3] of the paper).

**Formalization Note** The minimum is the infimum `sInf`. Finite decompositions suffice in finite
dimension. For a density matrix the set is nonempty (a spectral decomposition) and bounded below
by `0`; `|φ⟩⟨φ|` is the published `QAlgorithms.pureDensity`. -/
noncomputable def EoF (σ : Matrix (A × B) (A × B) ℂ) : ℝ :=
  sInf {x : ℝ | ∃ (m : ℕ) (q : Fin m → ℝ) (φ : Fin m → EuclideanSpace ℂ (A × B)),
    (∀ k, 0 ≤ q k) ∧ ∑ k, q k = 1 ∧ (∀ k, ‖φ k‖ = 1) ∧
    σ = ∑ k, (q k : ℂ) • QAlgorithms.pureDensity (φ k) ∧
    x = ∑ k, q k * QAlgorithms.vnEntropy (QAlgorithms.traceRight (QAlgorithms.pureDensity (φ k)))}

/-- **Entanglement cost** in the paper's sense, the regularized entanglement of formation
`E_C(σ) = lim_{n→∞} E_F(σ^{⊗n})/n` (p. 2), with `σ^{⊗n}` bipartite as `A^n | B^n`.

**Formalization Note** `limUnder`: the value is the limit when it exists; the statement that uses
it also asserts convergence. The operational entanglement cost is not defined (its equality with
the regularized `E_F` is quoted from [3]). -/
noncomputable def entCost (σ : Matrix (A × B) (A × B) ℂ) : ℝ :=
  limUnder atTop (fun n : ℕ => EoF (tensorPow σ n) / n)

end MadhokDiscord


