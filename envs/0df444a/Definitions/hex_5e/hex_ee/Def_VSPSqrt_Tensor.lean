-- Prove2me | Definitions.hex_5e.hex_ee.Def_VSPSqrt_Tensor
-- name    : VSPSqrt_Tensor
-- status  : Definition
-- author  : @Chengu Wang
-- created : 2026-12-12T19:36:54.504598+00:00
-- url     : https://prove2.me/theorems/5eeee9e1-fb0e-500d-b83d-ce421a405d4e
-- title:
--   Real and complex tensors: Hilbert–Schmidt and partition norms, Gaussian evaluation and partial injective norms
-- statement:
--   A tensor $A$ of order $r$ with slot dimensions $N_1,\dots,N_r$ is an array indexed by $[N_1]\times\dots\times[N_r]$, real or complex.
--
--   1. The Hilbert–Schmidt norm is $\|A\|_{\rm HS}=(\sum|A_i|^2)^{1/2}$.
--   2. For a partition $J$ of $[r]$, the **partition norm** is
--   $$\|A\|_J=\sup\Bigl\{\Bigl|\sum_iA_i\prod_{g\in J}y^g_{i|_g}\Bigr|:\ \|y^g\|_{\rm HS}\le1\Bigr\}.$$
--   For complex tensors the $y^g$ are complex with Hermitian norm at most one.
--   3. Write $\max_{Q\in\mathcal P(r)}q^{|Q|/2}\|A\|_Q$ for the maximum over all partitions $Q$ of $[r]$.
--   4. Let $G_1,\dots,G_r$ be independent standard Gaussian vectors in $\mathbb R^{N_1},\dots,\mathbb R^{N_r}$, and put $A(G_1,\dots,G_r)=\sum_iA_i\prod_aG_{a,i_a}$.
--   5. For $T\subseteq[r]$, the partial injective norm is
--   $$\varphi_T=\sup\{|A(x_T,G_{T^c})|:|x_a|\le1\ (a\in T)\},$$
--   and $H_T(s)=\|\varphi_T\|_s^2$.
--   6. For $I\subseteq\{1,\dots,b\}$, $Q_I$ is the partition of $\{0,\dots,b\}$ that keeps each slot of $I$ as a singleton and joins all other slots, including $0$, into one block.
--   7. For a complex tensor $T$ of order $k$ on $\mathbb C^N$, $\langle T,W^{\otimes k}\rangle=\sum_iT_i\prod_t(Y_{i_t}+iZ_{i_t})$.
--
--   These are the objects of Section 6, used for Theorem 6.4 and Corollary 6.6.
--
--   **Formalization Note.**
--   - Suprema are real `sSup` of nonempty bounded sets.
--   - $\|A\|_J$ is taken over the blocks of $J$. The test arrays $y^g$ are indexed by the coordinates of the slots in $g$.
-- source:
--   C. Wang, "Tight Bounds on the Randomized Communication Complexity of Vector-in-Subspace", arXiv:2610.30052 (2026), https://arxiv.org/abs/2610.30052, Section 2.2, eq. (2.2), p. 6 (partition norms); Section 6, pp. 17–20 (A(G_1,…,G_r), φ_T, H_T(s), Q_I, ⟨T,W^{⊗k}⟩)

import Mathlib
import Definitions.hex_22.hex_7c.Def_VSPSqrt_Gaussian

/-!
# Tensors, Hilbert–Schmidt and partition norms, Gaussian multilinear forms

Source: C. Wang, *Tight Bounds on the Randomized Communication Complexity of
Vector-in-Subspace*, Section 2.2 (eq. (2.4): partition norms) and Section 6 (Gaussian
slots `G_1, …, G_r`, the partially evaluated injective norms `φ_T`, the partitions `Q_I`).

A tensor `A ∈ H_1 ⊗ ⋯ ⊗ H_r` with `H_a = ℝ^{N_a}` (or `ℂ^{N_a}`) is stored by its
coordinates in the standard orthonormal bases.
-/

namespace VSPSqrt

open MeasureTheory ProbabilityTheory Complex
open scoped ENNReal

/-- Coordinates of a tensor in `𝕜^{N_0} ⊗ ⋯ ⊗ 𝕜^{N_{r-1}}`. -/
abbrev Tensor (𝕜 : Type) (r : ℕ) (N : Fin r → ℕ) := ((a : Fin r) → Fin (N a)) → 𝕜

/-- The Hilbert–Schmidt (Frobenius) norm. -/
noncomputable def hsNorm {𝕜 : Type} [RCLike 𝕜] {r : ℕ} {N : Fin r → ℕ} (A : Tensor 𝕜 r N) :
    ℝ :=
  Real.sqrt (∑ idx, ‖A idx‖ ^ 2)

/-- The partition norm `‖A‖_J` of eq. (2.4) for the blocks `J` of a partition of the slots:
the supremum of `|⟨A, ⊗_{g ∈ J} y^g⟩|` over test tensors `y^g ∈ ⊗_{a ∈ g} 𝕜^{N_a}` of
Hilbert–Schmidt norm at most one. The pairing is bilinear; for `𝕜 = ℂ` the test tensors are
complex with Hermitian norm at most one. -/
noncomputable def partNorm {𝕜 : Type} [RCLike 𝕜] {r : ℕ} {N : Fin r → ℕ} (A : Tensor 𝕜 r N)
    (J : Finset (Finset (Fin r))) : ℝ :=
  sSup {t : ℝ | ∃ y : (g : Finset (Fin r)) → ((a : g) → Fin (N a)) → 𝕜,
    (∀ g ∈ J, ∑ i, ‖y g i‖ ^ 2 ≤ 1) ∧
      t = ‖∑ idx, A idx * ∏ g ∈ J, y g (fun a => idx a)‖}

/-- `max_{Q ∈ 𝒫(r)} q^{|Q|/2} ‖A‖_Q`, the maximum over all partitions of the slots. -/
noncomputable def maxPartTerm {𝕜 : Type} [RCLike 𝕜] {r : ℕ} {N : Fin r → ℕ} (A : Tensor 𝕜 r N)
    (q : ℝ) : ℝ :=
  ⨆ Q : Finpartition (Finset.univ : Finset (Fin r)),
    q ^ ((Q.parts.card : ℝ) / 2) * partNorm A Q.parts

/-- Independent standard Gaussians `G_a ∼ γ_{N_a}`, one in each slot. -/
noncomputable def slotLaw {r : ℕ} (N : Fin r → ℕ) : Measure ((a : Fin r) → Vec (N a)) :=
  Measure.pi fun a => gaussVec (N a)

/-- The multilinear form `A(x_0, …, x_{r-1})`. -/
def evalT {r : ℕ} {N : Fin r → ℕ} (A : Tensor ℝ r N) (x : (a : Fin r) → Vec (N a)) : ℝ :=
  ∑ idx, A idx * ∏ a, x a (idx a)

/-- `φ_T = sup { |A(x_T, G_{T^c})| : x_a ∈ H_a, |x_a| ≤ 1 (a ∈ T) }`: the injective norm,
over the slots in `T`, of `A` with the slots outside `T` evaluated at the Gaussians.
In particular `φ_∅ = |A(G_0, …, G_{r-1})|`. -/
noncomputable def partialSup {r : ℕ} {N : Fin r → ℕ} (A : Tensor ℝ r N) (T : Finset (Fin r))
    (G : (a : Fin r) → Vec (N a)) : ℝ :=
  sSup {t : ℝ | ∃ x : (a : Fin r) → Vec (N a), (∀ a ∈ T, ‖x a‖ ≤ 1) ∧
    t = |evalT A (fun a => if a ∈ T then x a else G a)|}

/-- `H_T(s) = ‖φ_T‖_s^2`, the squared `L^s` norm under the Gaussian slots. -/
noncomputable def momentGrowth {r : ℕ} {N : Fin r → ℕ} (A : Tensor ℝ r N) (T : Finset (Fin r))
    (s : ℝ) : ℝ :=
  (eLpNorm (partialSup A T) (ENNReal.ofReal s) (slotLaw N)).toReal ^ 2

/-- For a tensor with slots `0, 1, …, b` and `I ⊆ {1, …, b}`: the partition `Q_I` that keeps
the slots of `I` as singletons and joins all other slots, including `0`, into one block. -/
def slotBlocks {b : ℕ} (I : Finset (Fin (b + 1))) : Finset (Finset (Fin (b + 1))) :=
  insert (Finset.univ \ I) (I.image fun i => {i})

/-- `⟨T, W^{⊗ k}⟩ = ∑_idx T_idx ∏_j (Y_{idx j} + i Z_{idx j})` for `W = Y + iZ`. -/
def cTensorEval {N k : ℕ} (T : (Fin k → Fin N) → ℂ) (Y Z : Vec N) : ℂ :=
  ∑ idx, T idx * ∏ j, ((Y (idx j) : ℂ) + I * (Z (idx j) : ℂ))

end VSPSqrt


