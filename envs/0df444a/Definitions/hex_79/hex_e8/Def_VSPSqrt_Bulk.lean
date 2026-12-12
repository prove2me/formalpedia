-- Prove2me | Definitions.hex_79.hex_e8.Def_VSPSqrt_Bulk
-- name    : VSPSqrt_Bulk
-- status  : Definition
-- author  : @Chengu Wang
-- created : 2026-12-12T19:37:26.865206+00:00
-- url     : https://prove2.me/theorems/79e88eda-b768-5288-9ddb-bbdbaac804c7
-- title:
--   Sub-Gaussian bulks: constants $B_1,R$, Wick tensors $M_r(\varphi)$, $\Theta_k(p)$ and the mixed chaos $U^L_{m,c}$
-- statement:
--   Throughout Section 7, $W=\mathbb R^N$ and $\varphi$ is a **bulk density**: a measurable density with respect to $\gamma_N$, with $\varphi\le e^\sigma$ almost everywhere, such that $\varphi\gamma_N$ is $\mathrm{SG}(B_1)$. Here
--   $$B_1=5,\qquad R=\max\{2(B_1+1),128\}.$$
--
--   Let $Y\sim\varphi\gamma_N$ and $Z\sim\gamma_N$ be independent, and $w=Y+iZ$.
--
--   1. The **Wick tensor** of order $r$ is $M_r(\varphi)=\mathbb Ew^{\otimes r}$.
--   2. For a complex tensor $x$ of order $k$ with $\|x\|_{\rm HS}\le1$, put $a_x(w)=\langle x,w^{\otimes k}\rangle$. Then
--   $$\Theta_k(p)=\sup_{\|x\|\le1}\|a_x\|_{L^p(Y,Z)}\in[0,\infty].$$
--   3. For a complex-linear $L:\mathbb C^D\to\mathbb C^N$, $G\sim\mathrm{GOE}(N)$ and an independent $g\sim\gamma_D$, the **mixed chaos** is
--   $$U^L_{m,c}(\varphi)=\bigl\langle M_{2m+c}(\varphi),\ \mathcal J_m\mathrm{He}^{\rm GOE}_m(G)\otimes L^{\otimes c}\mathrm{He}_c(g)\bigr\rangle .$$
--   The first $2m$ slots pair with the matrix part and the last $c$ slots with the vector part.
--
--   These enter Lemma 4.3 through Proposition 7.5.
--
--   **Formalization Note.**
--   - The abstract Euclidean spaces $W$ and $\mathcal H$ are taken to be $\mathbb R^N$ and $\mathbb R^D$.
--   - $\Theta_k(p)$ is valued in $[0,\infty]$, to avoid junk suprema.
-- source:
--   C. Wang, "Tight Bounds on the Randomized Communication Complexity of Vector-in-Subspace", arXiv:2610.30052 (2026), https://arxiv.org/abs/2610.30052, Section 2.1, p. 5 (B_1 = 5); Section 7, Setting, pp. 20–21 (M_r(φ), a_x, Θ_k(p), R); Section 7, Mixed chaos, p. 22 (U^L_{m,c})

import Mathlib
import Definitions.hex_5e.hex_ee.Def_VSPSqrt_Tensor

/-!
# Polynomial moments of sub-Gaussian components: Wick tensors and mixed chaos

Source: C. Wang, *Tight Bounds on the Randomized Communication Complexity of
Vector-in-Subspace*, Section 7 (Setting; `M_r(φ)`, `a_x`, `Θ_k(p)`, `R`; mixed chaos
`U^L_{m,c}`).

`W = ℝ^N`. The density `φ` is relative to `γ_N`; `Y ∼ φ γ_N` and `Z ∼ γ_N` are independent
and `w = Y + iZ`.
-/

namespace VSPSqrt

open MeasureTheory ProbabilityTheory Complex
open scoped ENNReal

/-- The sub-Gaussian constant `B_1 = 5`. -/
def B1 : ℝ := 5

/-- `R = max{2(B_1 + 1), 128}`. -/
noncomputable def Rconst : ℝ := max (2 * (B1 + 1)) 128

/-- The Setting of Section 7: `φ` is a probability density on `ℝ^N` relative to `γ_N`,
`φ ≤ e^σ` almost everywhere, and the law `φ γ_N` is `SG(B_1)`. -/
def IsBulkDensity (N : ℕ) (φ : Vec N → ℝ) (σ : ℝ) : Prop :=
  Measurable φ ∧ (∀ x, 0 ≤ φ x) ∧ ∫ x, φ x ∂(gaussVec N) = 1 ∧
    (∀ᵐ x ∂(gaussVec N), φ x ≤ Real.exp σ) ∧
    IsSG ((gaussVec N).withDensity (fun x => ENNReal.ofReal (φ x))) B1

/-- The joint law of `(Y, Z)`: `Y ∼ φ γ_N` and `Z ∼ γ_N` independent. -/
noncomputable def bulkPair (N : ℕ) (φ : Vec N → ℝ) : Measure (Vec N × Vec N) :=
  ((gaussVec N).withDensity (fun x => ENNReal.ofReal (φ x))).prod (gaussVec N)

/-- The Wick tensor `M_r(φ) = 𝔼 w^{⊗ r}` (`w = Y + iZ`), in coordinates. -/
noncomputable def wick (N r : ℕ) (φ : Vec N → ℝ) : (Fin r → Fin N) → ℂ :=
  fun idx => ∫ q, ∏ j, ((q.1 (idx j) : ℂ) + I * (q.2 (idx j) : ℂ)) ∂(bulkPair N φ)

/-- `Θ_k(p) = sup { ‖a_x(w)‖_{L^p} : x ∈ (ℂ^N)^{⊗ k}, ‖x‖ ≤ 1 }` with
`a_x(w) = ⟨x, w^{⊗ k}⟩` (bilinear pairing, Hilbert–Schmidt norm on `x`). -/
noncomputable def theta (N k : ℕ) (φ : Vec N → ℝ) (p : ℝ) : ℝ≥0∞ :=
  ⨆ (x : (Fin k → Fin N) → ℂ) (_ : ∑ idx, ‖x idx‖ ^ 2 ≤ 1),
    eLpNorm (fun q : Vec N × Vec N => cTensorEval x q.1 q.2) (ENNReal.ofReal p) (bulkPair N φ)

/-- The matrix entries `L_{i a} = (L e_a)_i` of a complex-linear map `L : ℂ^D → ℂ^N`. -/
noncomputable def linEntry {N D : ℕ} (L : EuclideanSpace ℂ (Fin D) →L[ℂ] EuclideanSpace ℂ (Fin N))
    (i : Fin N) (a : Fin D) : ℂ :=
  L (EuclideanSpace.single a 1) i

/-- `L^{⊗ c} He_c(g)` for `g ∈ ℝ^D`, in coordinates. -/
noncomputable def linPowHermite {N D : ℕ}
    (L : EuclideanSpace ℂ (Fin D) →L[ℂ] EuclideanSpace ℂ (Fin N)) (c : ℕ) (g : Vec D)
    (i : Fin c → Fin N) : ℂ :=
  ∑ a : Fin c → Fin D, (∏ t, linEntry L (i t) (a t)) * hermiteTensor D c g a

/-- The mixed chaos
`U^L_{m,c}(φ) = ⟨M_r(φ), 𝓙_m He_m^{GOE}(G) ⊗ L^{⊗ c} He_c(g)⟩` with `r = 2m + c`:
the first `2m` slots of `M_r` are paired with `𝓙_m He_m^{GOE}(G)` and the last `c` slots with
`L^{⊗ c} He_c(g)`, for `G ∈ Sym(ℝ^N)` and `g ∈ ℝ^D`. -/
noncomputable def mixedChaos {N D : ℕ} (φ : Vec N → ℝ)
    (L : EuclideanSpace ℂ (Fin D) →L[ℂ] EuclideanSpace ℂ (Fin N)) (m c : ℕ)
    (G : Mat N) (g : Vec D) : ℂ :=
  ∑ idx : Fin (2 * m + c) → Fin N,
    wick N (2 * m + c) φ idx *
      Jsym N m (goeHermiteTensor N m G) (fun t => idx (Fin.castAdd c t)) *
      linPowHermite L c g (fun t => idx (Fin.natAdd (2 * m) t))

end VSPSqrt


