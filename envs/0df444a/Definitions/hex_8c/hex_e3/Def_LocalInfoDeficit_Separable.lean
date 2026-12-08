-- Prove2me | Definitions.hex_8c.hex_e3.Def_LocalInfoDeficit_Separable
-- name    : LocalInfoDeficit_Separable
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:07:21.545638+00:00
-- url     : https://prove2.me/theorems/8ce32feb-d4be-57f6-8c08-f714b910cb5d
-- title:
--   Separable states, relative entropy distance $E^S_r$ and relative entropy of entanglement $E_r$
-- statement:
--   A state is (fully) **separable** with respect to an allocation if it is a finite convex combination $\sum_iq_i\bigotimes_X\tau_{i,X}$ of products of density matrices $\tau_{i,X}$ on the parties' spaces.
--
--   For a set $\mathcal S$ of states, the relative entropy distance is $E^{\mathcal S}_r(\rho)=\inf_{\sigma\in\mathcal S}S(\rho\|\sigma)$ (eq. (33)), with $S(\rho\|\sigma)=\operatorname{tr}\rho(\log_2\rho-\log_2\sigma)$ if $\operatorname{supp}\rho\subseteq\operatorname{supp}\sigma$ and $+\infty$ otherwise. The **relative entropy of entanglement** $E_r$ is the distance to the separable states; for more than two parties these are the fully separable states (Section VI E).
--
--   **Formalization Note** Values lie in $[-\infty,+\infty]$ (`EReal`), so an empty set or an infinite distance gives $+\infty$, never a junk $0$. $S(\rho\|\sigma)$ is the published `WildeQIT.QMemory.qRelEntropy`. Finite convex combinations already give every separable state in finite dimension (Carathéodory).
-- source:
--   M. Horodecki, P. Horodecki, R. Horodecki, J. Oppenheim, A. Sen(De), U. Sen, B. Synak, Local versus non-local information in quantum information theory: formalism and phenomena, arXiv:quant-ph/0410090v1, Theorem 1, eq. (23), p. 14; Lemma 2, eq. (33), p. 15; Section VI E, p. 17

import Mathlib
import Definitions.hex_1c.hex_bd.Def_LocalInfoDeficit_Config
import Definitions.hex_8f.hex_3c.Def_WildeQIT_QMemory_qRelEntropy

open Matrix

namespace LocalInfoDeficit

/-!
# Separable states, relative entropy distance `E^S_r` and relative entropy of entanglement `Er`

arXiv:quant-ph/0410090v1, Theorem 1 (eq. (23), p. 14), Lemma 2 (eq. (33), p. 15), Theorems 2-3
(p. 15) and Section VI E (p. 17: for more than two parties `Er` is the distance to the fully
separable states).

* `IsSep own σ` — `σ` is (fully) **separable** w.r.t. the allocation `own`: a finite convex
  combination `Σ_i q_i ⊗_X τ_{i,X}` of products of density matrices `τ_{i,X}` of the parties'
  spaces. (In finite dimension, finite combinations already give the whole closed convex hull,
  by Carathéodory's theorem.)
* `relEntDist S ρ = E^S_r(ρ) = inf_{σ∈S} S(ρ‖σ)` (eq. (33)), valued in `EReal` (`+∞` when `S` is
  empty or no `σ ∈ S` has support containing that of `ρ`).
* `relEntEnt own ρ = Er(ρ)`, the relative entropy distance to the separable states.

`S(ρ‖σ)` is the published `WildeQIT.QMemory.qRelEntropy`: `tr ρ (log₂ ρ − log₂ σ)` if
`supp ρ ⊆ supp σ`, `+∞` otherwise (base 2, as the paper's proof of Lemma 1 writes `log₂`).
-/

variable {J : Type} [Fintype J] [DecidableEq J] {P : Type} [Fintype P] [DecidableEq P]

/-- `σ` is fully separable w.r.t. the allocation `own`. -/
def IsSep {d : J → ℕ} (own : J → P) (σ : Matrix (Sp d) (Sp d) ℂ) : Prop :=
  ∃ (n : ℕ) (q : Fin n → ℝ) (τ : Fin n → (X : P) → Matrix (Loc d own X) (Loc d own X) ℂ),
    (∀ i, 0 ≤ q i) ∧ ∑ i, q i = 1 ∧ (∀ i X, QAlgorithms.IsDensityMatrix (τ i X)) ∧
    σ = ∑ i, (q i : ℂ) • tensorLocal own (τ i)

/-- The relative entropy distance `E^S_r(ρ) = inf_{σ∈S} S(ρ‖σ)` from a set `S` (eq. (33)). -/
noncomputable def relEntDist {ι : Type} [Fintype ι] [DecidableEq ι] (S : Set (Matrix ι ι ℂ))
    (ρ : Matrix ι ι ℂ) : EReal :=
  ⨅ σ ∈ S, WildeQIT.QMemory.qRelEntropy ρ σ

/-- The relative entropy of entanglement `Er(ρ)` w.r.t. the allocation `own`. -/
noncomputable def relEntEnt {d : J → ℕ} (own : J → P) (ρ : Matrix (Sp d) (Sp d) ℂ) : EReal :=
  relEntDist {σ | IsSep own σ} ρ

end LocalInfoDeficit


