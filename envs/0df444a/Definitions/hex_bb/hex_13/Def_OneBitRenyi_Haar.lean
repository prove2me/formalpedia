-- Prove2me | Definitions.hex_bb.hex_13.Def_OneBitRenyi_Haar
-- name    : OneBitRenyi_Haar
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:19:23.055087+00:00
-- url     : https://prove2.me/theorems/bb1345f0-3bca-551c-a763-865156f471fb
-- title:
--   The Haar-orthogonal tensor model $\pi_N(g_{j,i})=I^{\otimes(j-1)}\otimes O_{j,i}\otimes I^{\otimes(r-j)}$ (Eq. (5))
-- statement:
--   For each $N$, $(O^{(N)}_{j,i})_{1\le j\le r,1\le i\le d}$ are independent Haar-distributed matrices in $O(N)$: the law is the product of $rd$ copies of the normalized Haar measure on the compact group $O(N)$. The representation on $(\mathbb R^N)^{\otimes r}$ (dimension $m_N=N^r$) is
--
--   $$
--   \pi_N(g_{j,i})=I_N^{\otimes(j-1)}\otimes O^{(N)}_{j,i}\otimes I_N^{\otimes(r-j)} ,
--   $$
--
--   extended to $G_{r,d}$ by $\pi_N(g)=\bigotimes_j\rho_j(g_j)$, where $\rho_j:F_d\to O(N)$ is the homomorphism with $\rho_j(g_i)=O_{j,i}$. No relation between different $N$ is required.
--
--   **Formalization Note** $O(N)$ is `Matrix.orthogonalGroup (Fin N) ℝ` with the Borel σ-algebra. The Haar measure is `Measure.haarMeasure ⊤` (mass one), and the sample space is `Fin r × Fin d → O(N)` with `Measure.pi`. The tensor factor $(\mathbb R^N)^{\otimes r}$ is indexed by `Fin r → Fin N`, with $\pi_N(g)_{x,y}=\prod_j\rho_j(g_j)_{x_j,y_j}$. The `O(N)` and Haar definitions duplicate `FourierRankQLB.Od`/`haarO`, which are not yet published.
-- source:
--   G. Zhen, C. Zhu, R. Chen, X. Wang, Almost One Bit Violation of Minimum-Output Rényi Entropy Additivity Simultaneously at All Orders, arXiv:2609.18747v1, Section 2.1, p. 4, Eq. (5)

import Mathlib
import Definitions.hex_26.hex_d3.Def_OneBitRenyi_Model

open Matrix MeasureTheory

/-!
# The Haar-orthogonal tensor model `π_N` (Eq. (5))

arXiv:2609.18747v1, Section 2.1, p. 4, Eq. (5). For each `N`, the `r·d` matrices
`O^{(N)}_{j,i} ∈ O(N)` are independent and Haar distributed: the sample space is
`O(N)^{Fin r × Fin d}` with the product of normalized Haar probability measures on the compact
group `O(N) = {O ∈ ℝ^{N×N} : O Oᵀ = I}` (Mathlib's `Matrix.orthogonalGroup`, Borel σ-algebra).
`π_N(g_{j,i}) = I^{⊗(j−1)} ⊗ O_{j,i} ⊗ I^{⊗(r−j)}` on `(ℝ^N)^{⊗r}`, indexed by `Fin r → Fin N`
(`m_N = N^r`). Its extension to `G_{r,d}` is `π_N(g) = ⊗_j ρ_j(g_j)`, where `ρ_j : F_d → O(N)` is the
homomorphism with `ρ_j(g_i) = O_{j,i}`; in coordinates `π_N(g)_{x,y} = ∏_j ρ_j(g_j)_{x_j, y_j}`. On a
generator this is the displayed formula (5). Each `N` has its own probability space (no coupling).
-/

namespace OneBitRenyi

noncomputable section

/-- The orthogonal group `O(N)`. -/
abbrev Od (N : ℕ) : Type := Matrix.orthogonalGroup (Fin N) ℝ

/-- The Borel σ-algebra on `O(N)`. -/
instance instMeasurableSpaceOd (N : ℕ) : MeasurableSpace (Od N) := borel _

instance instBorelSpaceOd (N : ℕ) : BorelSpace (Od N) := ⟨rfl⟩

/-- `O(N)` is compact: it is closed and its entries are bounded by one. -/
instance instCompactSpaceOd (N : ℕ) : CompactSpace (Od N) := by
  refine isCompact_iff_compactSpace.mp ?_
  have hc : IsCompact (Set.pi Set.univ fun _ : Fin N => Set.pi Set.univ fun _ : Fin N =>
      Metric.closedBall (0 : ℝ) 1 : Set (Matrix (Fin N) (Fin N) ℝ)) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall 0 1
  refine IsCompact.of_isClosed_subset hc ?_ ?_
  · have : ((Matrix.orthogonalGroup (Fin N) ℝ : Submonoid (Matrix (Fin N) (Fin N) ℝ)) :
        Set (Matrix (Fin N) (Fin N) ℝ)) = {A | A * Aᵀ = 1} := by
      ext A
      exact Matrix.mem_orthogonalGroup_iff (n := Fin N) (R := ℝ)
    rw [this]
    exact isClosed_eq (by fun_prop) continuous_const
  · intro A hA i _ j _
    simpa using entry_norm_bound_of_unitary hA i j

/-- The normalized Haar measure on `O(N)` (total mass one). -/
def haarO (N : ℕ) : Measure (Od N) := Measure.haarMeasure ⊤

instance instIsProbabilityMeasureHaarO (N : ℕ) : IsProbabilityMeasure (haarO N) :=
  ⟨by simpa [haarO] using Measure.haarMeasure_self (G := Od N) (K₀ := ⊤)⟩

/-- A sample of the model at size `N`: the matrices `(O^{(N)}_{j,i})_{j,i}`. -/
abbrev Sample (r d N : ℕ) : Type := Fin r × Fin d → Od N

/-- The law of the model: `r·d` independent normalized Haar matrices on `O(N)`. -/
def haarModel (r d N : ℕ) : Measure (Sample r d N) := Measure.pi fun _ => haarO N

/-- `ρ_j : F_d^{(j)} → O(N)`, the homomorphism with `ρ_j(g_{j,i}) = O_{j,i}`. -/
def factorRep {r d N : ℕ} (ω : Sample r d N) (j : Fin r) : FreeGroup (Fin d) →* Od N :=
  FreeGroup.lift fun i => ω (j, i)

/-- `π_N(g) = ⊗_{j=1}^r ρ_j(g_j)` on `(ℝ^N)^{⊗r}`, i.e. `π_N(g)_{x,y} = ∏_j ρ_j(g_j)_{x_j,y_j}`; on
generators `π_N(g_{j,i}) = I^{⊗(j−1)} ⊗ O_{j,i} ⊗ I^{⊗(r−j)}` (Eq. (5)). -/
def piN {r d N : ℕ} (ω : Sample r d N) (g : G r d) :
    Matrix (Fin r → Fin N) (Fin r → Fin N) ℝ :=
  Matrix.of fun x y => ∏ j, ((factorRep ω j (g j) : Od N) : Matrix (Fin N) (Fin N) ℝ) (x j) (y j)

end

end OneBitRenyi


