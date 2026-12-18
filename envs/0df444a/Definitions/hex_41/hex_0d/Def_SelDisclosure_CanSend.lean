-- Prove2me | Definitions.hex_41.hex_0d.Def_SelDisclosure_CanSend
-- name    : SelDisclosure_CanSend
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:44:23.014424+00:00
-- url     : https://prove2.me/theorems/410de137-0e3e-5480-a279-2e9c4f964ae7
-- title:
--   Datasets, free disposal (Assumption 1) and the upper set U(M)
-- statement:
--   The type $(\mu,j)$ holds the dataset $\mu f_j\in\mathbb R_{\ge0}^{\mathcal D}$. **Assumption 1 (free disposal):** a sender with dataset $x$ can send any message $m$ that is a sub-dataset, $0\le m(d)\le x(d)$ for every outcome $d$. The **upper set** $U(M)$ of a set of messages $M$ is the set of types (with $\mu\in[0,1]$) that can send some message of $M$; $\mathcal T$ denotes the set of complete datasets $\mu f_k$, $\mu\in[0,1]$.
--
--   **Formalization Note** Messages are nonnegative vectors on $\mathcal D$ (the paper writes $M=[0,1]\times\Delta\mathcal D$).
-- source:
--   Ying Gao, Inference from Selectively Disclosed Data, arXiv:2204.07191v3, Section 2, Assumption 1, p. 5 (PDF 6), and p. 6 (PDF 7)

import Mathlib
import Definitions.hex_68.hex_dd.Def_SelDisclosure_Game

namespace SelDisclosure

variable {J : ℕ} {D : Type*} [Fintype D]

/-- The complete dataset `t = μ f_j` of the type `(μ, j)` (Gao, arXiv:2204.07191v3, Section 2,
p. 5 (PDF 6)), a nonnegative vector on the outcome set `𝒟` when `μ ≥ 0`. -/
def dataset (G : Game J D) (t : ℝ × Fin J) : D → ℝ := fun d => t.1 * G.f t.2 d

/-- Free disposal (Assumption 1, p. 5 (PDF 6)): a holder of the dataset `x ∈ ℝ^𝒟` can send the
message `m` iff `m` is a sub-dataset, `0 ≤ m(d) ≤ x(d)` for every outcome `d`. Messages are
nonnegative vectors on `𝒟` (the paper writes `M = [0,1] × Δ𝒟`). -/
def CanSend (x m : D → ℝ) : Prop := 0 ≤ m ∧ m ≤ x

/-- The upper set `U(M)` of a set of messages (Section 2, p. 6 (PDF 7)): the types
`(μ, j)` with `μ ∈ [0,1]` that can send some message of `M`. -/
def upperSet (G : Game J D) (M : Set (D → ℝ)) : Set (ℝ × Fin J) :=
  {t | t.1 ∈ Set.Icc (0 : ℝ) 1 ∧ ∃ m ∈ M, CanSend (dataset G t) m}

/-- The set `𝒯` of complete datasets `μ f_k`, `μ ∈ [0,1]` (Section 2, p. 5 (PDF 6)). -/
def completeDatasets (G : Game J D) : Set (D → ℝ) :=
  {m | ∃ μ ∈ Set.Icc (0 : ℝ) 1, ∃ k, m = dataset G (μ, k)}

end SelDisclosure


