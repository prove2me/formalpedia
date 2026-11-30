-- Prove2me | Definitions.hex_21.hex_ab.Def_HitRunGaps_Spectral_KV_Cert
-- name    : HitRunGaps_Spectral_KV_Cert
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T22:56:25.624022+00:00
-- url     : https://prove2.me/theorems/21ab9d41-93a1-5864-bccf-a7f37c7fdd4e
-- title:
--   Dual divergence certificates on a domain
-- statement:
--   Let $K\subset\mathbb R^n$ and write $L^2(K)$ for square-integrable functions with respect to Lebesgue measure on $K$.
--
--   1. A matrix field $U=(U_{ij})\in L^2(K)^{n\times n}$ is a **limit of test Jacobians** (`TestGradLimit`) if there are smooth vector fields $\varphi^{(k)}=(\varphi^{(k)}_1,\dots,\varphi^{(k)}_n)$, each component compactly supported in $K$, with $\partial_j\varphi^{(k)}_i\to U_{ij}$ in $L^2(K)$ for all $i,j$. Equivalently $U$ lies in the $L^2$-closure of the Jacobians of $C_c^\infty(K;\mathbb R^n)$, i.e. $U=\nabla u$ for $u\in H^1_0(K;\mathbb R^n)$.
--   2. $\|U\|_F^2=\sum_{i,j}\|U_{ij}\|_2^2$ (`frob`), $\operatorname{tr}U=\sum_i U_{ii}$ (`tr`), and the antisymmetric part is $(U_{ij}-U_{ji})_{ij}$ (`skew`).
--   3. For constants $A,B$, the **certificate bound** `CertBound K A B` holds if every $f\in L^2(K)$ with $\int_K f\,dx=0$ admits such a $U$ with
--   $$\|f\|_2^2\le A\,\langle f,\operatorname{tr}U\rangle,\qquad \|U\|_F^2\le B\,\langle f,\operatorname{tr}U\rangle,\qquad \|\operatorname{tr}U\|_2^2\le\|U\|_F^2 .$$
--   4. `gaugeAt K c y` is the Minkowski gauge $\|y-c\|_{K-c}=\inf\{t>0: y-c\in t(K-c)\}$.
--
--   The certificate bound is the dual form of the Babuška–Aziz inequality used in Section 2 of Kook–Vempala: taking $u$ with $\operatorname{div}u=f$ and $\|\nabla u\|_2^2\le C_{BA}\|f\|_2^2$ gives `CertBound K C_BA 1`. Lower bounds on the spectral gaps of Hit-and-Run and Coordinate Hit-and-Run follow from it by the dual-certificate argument.
-- source:
--   Kook–Vempala, Spectral Gaps of Hit-and-Run and Coordinate Hit-and-Run (STOC 2027 submission #207), §1.2.2 and §2, pp. 5–9; Lemma 1.3 and Appendix B.

import Definitions.hex_30.hex_0e.Def_HitRunGaps_Spectral_Samplers

open MeasureTheory Filter
open scoped Topology
noncomputable section

namespace HitRunGaps.Spectral.KV

/-- `U` is an `L²(K)`-limit of Jacobian matrices `(∂ⱼ φᵢ)ᵢⱼ` of smooth vector fields that are
compactly supported in `K`. -/
def TestGradLimit {n : ℕ} {K : Set (Space n)} (U : Fin n → Fin n → L2 K) : Prop :=
  ∃ φ : ℕ → Fin n → Space n → ℝ,
    (∀ k i, HunterPDE.Shared.IsTestFunction K (φ k i)) ∧
    ∀ i j, Tendsto (fun k => eLpNorm
      (fun x => HunterPDE.Shared.partialDeriv (φ k i) j x - U i j x) 2 (volume.restrict K))
      atTop (𝓝 0)

/-- Squared Frobenius norm `∑ᵢⱼ ‖Uᵢⱼ‖²` of a matrix of `L²(K)` functions. -/
def frob {n : ℕ} {K : Set (Space n)} (U : Fin n → Fin n → L2 K) : ℝ :=
  ∑ i, ∑ j, ‖U i j‖ ^ 2

/-- Pointwise trace `∑ᵢ Uᵢᵢ`. -/
def tr {n : ℕ} {K : Set (Space n)} (U : Fin n → Fin n → L2 K) : L2 K :=
  ∑ i, U i i

/-- Antisymmetric part `Uᵢⱼ - Uⱼᵢ`. -/
def skew {n : ℕ} {K : Set (Space n)} (U : Fin n → Fin n → L2 K) : Fin n → Fin n → L2 K :=
  fun i j => U i j - U j i

/-- Dual certificates for the divergence equation: every centered `f ∈ L²(K)` admits a
matrix field `U` in the `L²`-closure of test Jacobians with
`‖f‖² ≤ A ⟨f, tr U⟩`, `‖U‖_F² ≤ B ⟨f, tr U⟩` and `‖tr U‖² ≤ ‖U‖_F²`. -/
def CertBound {n : ℕ} (K : Set (Space n)) (A B : ℝ) : Prop :=
  ∀ f : L2 K, centered f → ∃ U : Fin n → Fin n → L2 K, TestGradLimit U ∧
    ‖f‖ ^ 2 ≤ A * inner ℝ f (tr U) ∧ frob U ≤ B * inner ℝ f (tr U) ∧
    ‖tr U‖ ^ 2 ≤ frob U

/-- The Minkowski gauge of `K` centered at `c`, evaluated at `y`. -/
def gaugeAt {n : ℕ} (K : Set (Space n)) (c y : Space n) : ℝ :=
  gauge ((fun x => x - c) '' K) (y - c)

end HitRunGaps.Spectral.KV


