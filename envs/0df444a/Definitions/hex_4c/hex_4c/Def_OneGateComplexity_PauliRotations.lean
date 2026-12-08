-- Prove2me | Definitions.hex_4c.hex_4c.Def_OneGateComplexity_PauliRotations
-- name    : OneGateComplexity_PauliRotations
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:34:52.407071+00:00
-- url     : https://prove2.me/theorems/4c4c2552-2e29-5dd5-b79f-244f7faf7cc0
-- title:
--   Random Pauli rotations $U(\theta)$, directions $X_j(\theta)$ and the greedy selector
-- statement:
--   **Random Pauli rotations** (p. 4): for $j=1,\dots,T$, $P_j$ is uniform on $\mathfrak p^\circ_n$ and $\theta_j$ uniform on $\mathbb T=\mathbb R/2\pi\mathbb Z$, all independent; $U(\theta)=e^{i\theta_TP_T}\cdots e^{i\theta_1P_1}$ with $e^{i\theta P}=\cos\theta\,I+i\sin\theta\,P$ ($P^2=I$). $X_j(\theta)=U_{<j}(\theta)^\dagger P_jU_{<j}(\theta)$, $U_{<j}=e^{i\theta_{j-1}P_{j-1}}\cdots e^{i\theta_1P_1}$ (eq. (2.2)). `angleLaw T` is the Haar probability on $\mathbb T^T$ (Paulis fixed); `rotLaw n T` is the joint law of the Paulis and angles.
--
--   **Greedy selector** (Section 3.2, p. 8): $W_0=\{0\}$; for $j=1,\dots,T$, $a_j=\mathbf 1\{\|\mathrm{Proj}_{W_{j-1}}X_j(\theta)\|_2^2\le 1/(32T)\}$ and $W_j=W_{j-1}+\mathrm{span}\{a_jX_j(\theta)\}$; projections are orthogonal in $\mathfrak g_n$ (computed in the orthonormal Pauli coordinates). Indices are 0-based in Lean.
-- source:
--   Zhi Li, One Gate at a Time: Complexity Growth in Random Quantum Circuits, arXiv:2609.17457v1, Section 2.1, p. 4; eq. (2.2), p. 5; Section 3.2, p. 8

import Mathlib
import Definitions.hex_d8.hex_17.Def_OneGateComplexity_Qubits

open Matrix MeasureTheory

namespace OneGateComplexity

/-!
# Random Pauli rotations and the greedy selector

arXiv:2609.17457v1, Section 2.1 (p. 4), eq. (2.2) (p. 5) and Section 3.2 (p. 8).

* One step `(P, θ)`: `P ∈ p°_n`, `θ ∈ 𝕋 = ℝ/(2πℤ)`, the rotation `e^{iθP} = cos θ · I + i sin θ · P`
  (`P² = I`). For a path `ω = ((P_1, θ_1), …, (P_T, θ_T))`,
  `U(θ) = e^{iθ_T P_T} ⋯ e^{iθ_1 P_1}` and `X_j(θ) = U_{<j}(θ)† P_j U_{<j}(θ)` (eq. (2.2)).
* Laws: `angleLaw T` is the Haar probability on `𝕋^T` (Paulis fixed, Section 3.1); `rotLaw n T`
  draws `P_j` uniformly from `p°_n` and `θ_j` uniformly from `𝕋`, all independent.
* Greedy selector (Section 3.2): `W_0 = {0}`; `a_j = 1` iff `‖Proj_{W_{j−1}} X_j(θ)‖₂² ≤ 1/(32T)`;
  `W_j = W_{j−1} + span{a_j X_j(θ)}`; orthogonal projections in `g_n`, computed in the orthonormal
  Pauli coordinates (an isometry `g_n ≅ ℝ^{p°_n}`). Indices are 0-based in Lean.
-/

/-- The one-step Pauli rotation `e^{iθP} = cos θ · I + i sin θ · P` (`P² = I` for a Pauli string). -/
noncomputable def rot {n : ℕ} (P : PauliStr n) (θ : Angle) : Mat n :=
  ((Real.Angle.cos θ : ℝ) : ℂ) • (1 : Mat n) + (Complex.I * ((Real.Angle.sin θ : ℝ) : ℂ)) • pauliMat P

/-- The rotation of one step `(P, θ)`. -/
noncomputable def rotStep {n : ℕ} (s : NIPauli n × Angle) : Mat n := rot s.1.1 s.2

/-- `U(θ) = e^{iθ_T P_T} ⋯ e^{iθ_1 P_1}` for the path `ω j = (P_{j+1}, θ_{j+1})`. -/
noncomputable def rotU {n T : ℕ} (ω : Fin T → NIPauli n × Angle) : Mat n :=
  prefixProd rotStep ω T

/-- `X_j(θ) = U_{<j}(θ)† P_j U_{<j}(θ)` (eq. (2.2)), 0-based: `U_{<j}` is the product of the steps
with index `< j`. It does not depend on `θ_j`. -/
noncomputable def Xrot {n T : ℕ} (ω : Fin T → NIPauli n × Angle) (j : Fin T) : Mat n :=
  (prefixProd rotStep ω j)ᴴ * pauliMat (ω j).1.1 * prefixProd rotStep ω j

/-- The path with fixed Paulis `P` and angles `θ`. -/
def withAngles {n T : ℕ} (P : Fin T → NIPauli n) (θ : Fin T → Angle) : Fin T → NIPauli n × Angle :=
  fun j => (P j, θ j)

/-- Haar (uniform) probability on the torus `𝕋^T`. -/
noncomputable def angleLaw (T : ℕ) : Measure (Fin T → Angle) :=
  Measure.pi fun _ => angleUnif

/-- Law of the random Pauli rotation path: `P_j` uniform on `p°_n`, `θ_j` uniform on `𝕋`, all
independent. -/
noncomputable def rotLaw (n T : ℕ) : Measure (Fin T → NIPauli n × Angle) :=
  Measure.pi fun _ => (ProbabilityTheory.uniformOn (Set.univ : Set (NIPauli n))).prod angleUnif

/-- `g_n` with its inner product, in Pauli coordinates (`‖X‖₂² = Σ_P (coord X P)²` on `g_n`). -/
abbrev GVec (n : ℕ) := EuclideanSpace ℝ (NIPauli n)

/-- The vector of `A ∈ g_n` in `GVec n`. -/
noncomputable def gvec {n : ℕ} (A : Mat n) : GVec n := WithLp.toLp 2 (coord A)

/-- The greedy subspaces `W_0 = {0}`, `W_{j+1} = W_j + span{a_j x_j}` with
`a_j = 1 ⇔ ‖Proj_{W_j} x_j‖² ≤ 1/(32T)` (0-based `j`; the paper's `W_{j−1}` before step `j`). -/
noncomputable def greedySpan {n : ℕ} (T : ℕ) (x : ℕ → GVec n) : ℕ → Submodule ℝ (GVec n)
  | 0 => ⊥
  | j + 1 =>
    if ‖(greedySpan T x j).starProjection (x j)‖ ^ 2 ≤ 1 / (32 * (T : ℝ)) then
      greedySpan T x j ⊔ Submodule.span ℝ {x j}
    else greedySpan T x j

/-- The greedy selector `a_j = 1{‖Proj_{W_{j−1}} x_j‖₂² ≤ 1/(32T)}` (0-based `j`). -/
noncomputable def greedySel {n : ℕ} (T : ℕ) (x : ℕ → GVec n) (j : ℕ) : Bool := by
  classical
  exact decide (‖(greedySpan T x j).starProjection (x j)‖ ^ 2 ≤ 1 / (32 * (T : ℝ)))

/-- The greedy selection of Section 3.2 for the random Pauli rotation path `ω`:
`a_j(θ) = greedySel T (X_·(θ)) j`. -/
noncomputable def greedyRot {n T : ℕ} (ω : Fin T → NIPauli n × Angle) (j : Fin T) : Bool :=
  greedySel T (fun i => if h : i < T then gvec (Xrot ω ⟨i, h⟩) else 0) j

end OneGateComplexity


