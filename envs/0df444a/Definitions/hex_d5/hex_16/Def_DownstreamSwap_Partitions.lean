-- Prove2me | Definitions.hex_d5.hex_16.Def_DownstreamSwap_Partitions
-- name    : DownstreamSwap_Partitions
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T21:26:40.581084+00:00
-- url     : https://prove2.me/theorems/d51635ce-7f82-5857-adef-72e367ca8bd7
-- title:
--   Halfspace traces $P(n)$, simplex-induced subsets $\mathcal S_\epsilon$, $\mathcal B^{(k)}_\epsilon$, realizable partitions $\mathcal D_k(\mathcal C_\epsilon)$ and total bias
-- statement:
--   1. **Halfspace traces** (Lemma 2, p. 10). For a finite $P\subset\mathbb R^d$: $P(n)=\{P\cap H_1\cap\dots\cap H_n : H_j\text{ halfspaces of }\mathbb R^d\}$, a finite family of subsets of $P$.
--   2. **Simplex-induced subsets** (Definition 6, p. 9): $\mathcal S_\epsilon=\mathcal C_\epsilon(d+1)$; and $\mathcal B^{(k)}_\epsilon=\mathcal C_\epsilon(k)$ (Theorem 7, p. 25).
--   3. **Realizable partitions** (Section 3.1, p. 13): $\mathcal D_k(\mathcal C_\epsilon)$ is the set of maps $\rho:\mathcal C_\epsilon\to[k]$ with $\rho(\hat y)=\mathrm{BR}(u,\hat y)$ for some utility $u:[k]\times C\to[0,1]$ affine in the outcome.
--   4. **Total bias**: $\beta_{\pi_T}(\rho)=\sum_{j\in[k]}\beta_{\pi_T}(\rho^{-1}(j))$.
--
--   **Formalization Note** Halfspaces are closed, $\{x:\langle a,x\rangle\le b\}$ with $a\ne0$; on a finite set open and closed halfspaces cut out the same subsets. $P(n)$ is a finset of subsets of $P$, so its cardinality is an honest count.
-- source:
--   Rivkin et al., Improved Multi-Dimensional Forecasting for Swap Regret, arXiv:2606.29533v1, Lemma 2, Definition 6, Section 3.1, Theorem 7, pp. 9, 10, 13, 25

import Mathlib
import Definitions.hex_51.hex_6e.Def_DownstreamSwap_Model

namespace DownstreamSwap

/-!
# Halfspace traces, simplex-induced subsets and realizable best-response partitions

Rivkin, Deo-Campo Vuong, Kleinberg, Onyeze, Sinanaj and Tardos, *Improved Multi-Dimensional
Forecasting for Swap Regret*, arXiv:2606.29533v1: the family `P(n)` of Lemma 2 (p. 10),
Definition 6 (simplex-induced subsets `S_ε`, p. 9), the family `B_ε^(k)` of Theorem 7 (p. 25), and
the realizable partitions `D_k(C_ε)` with their total bias (Section 3.1, p. 13). Printed page =
PDF page.

**Formalization Note.**
* A halfspace of `ℝ^d` is a closed halfspace `{x | ⟨a, x⟩ ≤ b}` with `a ≠ 0`. On a finite set open
  and closed halfspaces cut out the same subsets (shift `b` past the finitely many values of
  `⟨a, x⟩`), so `P(n)` does not depend on this choice.
* `halfspaceTraces P n` is the paper's `P(n) = {P ∩ H_1 ∩ … ∩ H_n}` for a finite `P`, as a finset
  of subsets of `P` (so its cardinality is an honest count). For `n = 0` it is `{P}`.
* `simplexInduced Cε = P(d+1)` for `P = Cε` (Definition 6) and `halfspaceIntersections Cε k`
  `= P(k)` for `P = Cε` (the `B_ε^(k)` of Theorem 7).
* `realizablePartitions C Cε k` is `D_k(C_ε)`: the maps `ρ : C_ε → [k]` of the form
  `ρ(ŷ) = BR(u, ŷ)` for some utility `u : [k] × C → [0,1]` affine in the outcome (tie-broken best
  responses included). `totalBias π ρ = ∑_j β(ρ⁻¹(j))`.
-/

open Classical

/-- The family `P(n)` of Lemma 2 (p. 10): the subsets of the finite set `P` of the form
`P ∩ H_1 ∩ … ∩ H_n` for halfspaces `H_1, …, H_n` of `ℝ^d`. -/
noncomputable def halfspaceTraces {d : ℕ} (P : Finset (Fin d → ℝ)) (n : ℕ) :
    Finset (Finset (Fin d → ℝ)) :=
  P.powerset.filter (fun S => ∃ H : Fin n → (Fin d → ℝ) × ℝ, (∀ j, (H j).1 ≠ 0) ∧
    ∀ x ∈ P, (x ∈ S ↔ ∀ j, x ∈ halfspace (H j).1 (H j).2))

/-- The simplex-induced subsets `S_ε = {C_ε ∩ H_1 ∩ … ∩ H_{d+1}}` (Definition 6, p. 9). -/
noncomputable def simplexInduced {d : ℕ} (Cε : Finset (Fin d → ℝ)) : Finset (Finset (Fin d → ℝ)) :=
  halfspaceTraces Cε (d + 1)

/-- The family `B_ε^(k) = {C_ε ∩ H_1 ∩ … ∩ H_k}` of Theorem 7 (p. 25). -/
noncomputable def halfspaceIntersections {d : ℕ} (Cε : Finset (Fin d → ℝ)) (k : ℕ) :
    Finset (Finset (Fin d → ℝ)) :=
  halfspaceTraces Cε k

/-- The realizable best-response partitions `D_k(C_ε)` (Section 3.1, p. 13): maps
`ρ : C_ε → [k]` with `ρ(ŷ) = BR(u, ŷ)` for a utility `u : [k] × C → [0,1]` affine in the
outcome. -/
noncomputable def realizablePartitions {d : ℕ} (C : Set (Fin d → ℝ)) (Cε : Finset (Fin d → ℝ))
    (k : ℕ) [NeZero k] : Finset (Cε → Fin k) :=
  Finset.univ.filter (fun ρ => ∃ u : Fin k → (Fin d → ℝ) → ℝ, IsUtility C u ∧
    ∀ y : Cε, ρ y = br u (y : Fin d → ℝ))

/-- The total bias `β_{π_T}(ρ) = ∑_{j ∈ [k]} β_{π_T}(ρ⁻¹(j))` of a labelled partition
`ρ : C_ε → [k]` (Section 3.1, p. 13). -/
noncomputable def totalBias {d T k : ℕ} {Cε : Finset (Fin d → ℝ)}
    (π : Fin T → (Fin d → ℝ) × (Fin d → ℝ)) (ρ : Cε → Fin k) : ℝ :=
  ∑ j, bias π {y | ∃ h : y ∈ Cε, ρ ⟨y, h⟩ = j}

end DownstreamSwap


