-- Prove2me | Definitions.hex_7f.hex_c1.Def_SymBreakQGT_MetricQGT
-- name    : SymBreakQGT_MetricQGT
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T11:55:30.863928+00:00
-- url     : https://prove2.me/theorems/7fc1abf6-6550-546c-90b5-7923a238fcb0
-- title:
--   f_q quadratic form with the Moore–Penrose convention, f_q-QFI, metric adjusted QGT Q^q (regularized closed form), unitary-orbit tangents, lift (D.1)-(D.4)
-- statement:
--   # f_q quadratic form, f_q-QFI and the metric adjusted QGT family Q^q
--
--   Yamaguchi–Tajima, arXiv:2609.11926v3, Eqs. (4)-(13) (pp. 3-4) and SM Appendix A
--   (Eqs. (A.6)-(A.11), (A.28), (A.33)-(A.36), (A.47); SM pp. 2-5, PDF 12-15) and Eqs. (D.1)-(D.5)
--   (SM pp. 21-22, PDF 31-32).
--
--   Eigen-decompositions `ρ = Σ_k μ_k |k⟩⟨k|` use Mathlib's eigenvector basis of the Hermitian
--   matrix `ρ`; every quantity below is independent of that choice.
--
--   * `mfq q x y = q x + (1 − q) y` — the boundary-extended `m_{f_q}(x, y)` of (A.6) for
--     `f_q(t) = (1 − q) + q t` (`c₀ = 1 − q`, `c_∞ = q`); `J^{f_q}_ρ(A) = qρA + (1 − q)Aρ` (A.47).
--   * `fqForm q ρ A B = ⟨A, B⟩_{f_q,ρ} = Σ_{m_{f_q}(μ_k,μ_l) > 0} conj⟨k|A|l⟩ ⟨k|B|l⟩ / m_{f_q}(μ_k, μ_l)`
--     (A.9), the Moore–Penrose convention; `‖A‖²_{f_q,ρ} = fqForm q ρ A A` (A.10).
--   * `JfqPinv q ρ A = (J^{f_q}_ρ)⁺ A` (the generalized logarithmic derivative when `A = ∂_iρ`).
--   * `fqQFI q ρ T` — the f_q-QFI matrix `(F^{f_q}_ρ)_{ij} = ⟨T_i, T_j⟩_{f_q,ρ}` (A.11), (5) of a model
--     whose tangents at `ρ` are `T_i = ∂_iρ`.
--   * `QGT q ρ T` — the metric adjusted QGT `Q^q_ρ` for `q ∈ [0, 1]`, by the regularized closed form
--     (A.35): `q Q + (1 − q) Qᵀ + q(1 − q) Σ_{μ_k,μ_l > 0} …`, which equals `q(1 − q) F^{f_q}_ρ` (10)
--     for `q ∈ (0, 1)` and is the continuous extension (A.36) at `q = 0, 1`.
--   * `supportProj ρ = Π_ρ`, the projector onto the support of `ρ`.
--   * `familyTangent ρθ θ₀ i = ∂_{θ_i} ρ_θ |_{θ₀}` for a family `θ ↦ ρ_θ` on `ℝ^p`.
--   * `orbitTangent I U ρ v` — the tangent at `g = e` of the unitary orbit `g ↦ 𝒰_g(ρ)` along the
--     tangent vector `v ∈ T_eG` (Eq. (7): `i[X_v, ρ]`); for a basis `b` of `T_eG`,
--     `QGTU I U ρ b q = Q^q_ρ` of the unitary model and `fqQFIU I U ρ b q = F^{f_q}_ρ` (8).
--   * `generator I U v = −i dU_e(v)` — the infinitesimal generator `X_v` (p. 3), for `U(e) = I`.
--   * `liftRep U g = U(g)^{⊗d} / det U(g)` (D.1) and `QGTLift I U ρ b q = (1/d) Q^q_{ρ^{⊗d}, Ũ}` (D.4).
--
--   **Formalization Note.** The paper parametrizes `g(θ) = exp(i Σ θ_i A_i)` with a basis `{A_i}` of
--   the Lie algebra; its tangent at `θ = 0` along `e_i` is a basis vector of `T_eG`, and every basis
--   of `T_eG` arises this way. The tensors are therefore taken with respect to an arbitrary basis
--   `b` of the model space `E = T_eG` and the derivative `mfderiv` at `e`. The orbit map
--   `g ↦ U(g) ρ U(g)†` does not see the projective phase.
-- source:
--   K. Yamaguchi, H. Tajima, Quantifying Symmetry Breaking with Metric Adjusted Quantum Geometric Tensors, arXiv:2609.11926v3, Eqs. (4)-(13), pp. 3-4; Appendix A, SM pp. 2-5; Eqs. (D.1)-(D.5), SM pp. 21-22

import Mathlib
import Definitions.hex_fc.hex_7d.Def_SymBreakQGT_Basic

/-!
# f_q quadratic form, f_q-QFI and the metric adjusted QGT family Q^q

Yamaguchi–Tajima, arXiv:2609.11926v3, Eqs. (4)-(13) (pp. 3-4) and SM Appendix A
(Eqs. (A.6)-(A.11), (A.28), (A.33)-(A.36), (A.47); SM pp. 2-5, PDF 12-15) and Eqs. (D.1)-(D.5)
(SM pp. 21-22, PDF 31-32).

Eigen-decompositions `ρ = Σ_k μ_k |k⟩⟨k|` use Mathlib's eigenvector basis of the Hermitian
matrix `ρ`; every quantity below is independent of that choice.

* `mfq q x y = q x + (1 − q) y` — the boundary-extended `m_{f_q}(x, y)` of (A.6) for
  `f_q(t) = (1 − q) + q t` (`c₀ = 1 − q`, `c_∞ = q`); `J^{f_q}_ρ(A) = qρA + (1 − q)Aρ` (A.47).
* `fqForm q ρ A B = ⟨A, B⟩_{f_q,ρ} = Σ_{m_{f_q}(μ_k,μ_l) > 0} conj⟨k|A|l⟩ ⟨k|B|l⟩ / m_{f_q}(μ_k, μ_l)`
  (A.9), the Moore–Penrose convention; `‖A‖²_{f_q,ρ} = fqForm q ρ A A` (A.10).
* `JfqPinv q ρ A = (J^{f_q}_ρ)⁺ A` (the generalized logarithmic derivative when `A = ∂_iρ`).
* `fqQFI q ρ T` — the f_q-QFI matrix `(F^{f_q}_ρ)_{ij} = ⟨T_i, T_j⟩_{f_q,ρ}` (A.11), (5) of a model
  whose tangents at `ρ` are `T_i = ∂_iρ`.
* `QGT q ρ T` — the metric adjusted QGT `Q^q_ρ` for `q ∈ [0, 1]`, by the regularized closed form
  (A.35): `q Q + (1 − q) Qᵀ + q(1 − q) Σ_{μ_k,μ_l > 0} …`, which equals `q(1 − q) F^{f_q}_ρ` (10)
  for `q ∈ (0, 1)` and is the continuous extension (A.36) at `q = 0, 1`.
* `supportProj ρ = Π_ρ`, the projector onto the support of `ρ`.
* `familyTangent ρθ θ₀ i = ∂_{θ_i} ρ_θ |_{θ₀}` for a family `θ ↦ ρ_θ` on `ℝ^p`.
* `orbitTangent I U ρ v` — the tangent at `g = e` of the unitary orbit `g ↦ 𝒰_g(ρ)` along the
  tangent vector `v ∈ T_eG` (Eq. (7): `i[X_v, ρ]`); for a basis `b` of `T_eG`,
  `QGTU I U ρ b q = Q^q_ρ` of the unitary model and `fqQFIU I U ρ b q = F^{f_q}_ρ` (8).
* `generator I U v = −i dU_e(v)` — the infinitesimal generator `X_v` (p. 3), for `U(e) = I`.
* `liftRep U g = U(g)^{⊗d} / det U(g)` (D.1) and `QGTLift I U ρ b q = (1/d) Q^q_{ρ^{⊗d}, Ũ}` (D.4).

**Formalization Note.** The paper parametrizes `g(θ) = exp(i Σ θ_i A_i)` with a basis `{A_i}` of
the Lie algebra; its tangent at `θ = 0` along `e_i` is a basis vector of `T_eG`, and every basis
of `T_eG` arises this way. The tensors are therefore taken with respect to an arbitrary basis
`b` of the model space `E = T_eG` and the derivative `mfderiv` at `e`. The orbit map
`g ↦ U(g) ρ U(g)†` does not see the projective phase.
-/

noncomputable section

open Matrix
open scoped ComplexOrder Manifold

namespace SymBreakQGT

variable {d : Type} [Fintype d] [DecidableEq d]

/-- `m_{f_q}(x, y) = q x + (1 − q) y` (A.6) with `f_q(t) = (1 − q) + q t`. -/
def mfq (q x y : ℝ) : ℝ := q * x + (1 - q) * y

/-- The matrix element `⟨k|A|l⟩` in the eigenbasis of the Hermitian matrix `ρ`. -/
def eigEntry {ρ : Matrix d d ℂ} (hρ : ρ.IsHermitian) (A : Matrix d d ℂ) (k l : d) : ℂ :=
  star (hρ.eigenvectorBasis k).ofLp ⬝ᵥ (A *ᵥ (hρ.eigenvectorBasis l).ofLp)

/-- The sesquilinear form `⟨A, B⟩_{f_q,ρ} = ⟨A, (J^{f_q}_ρ)⁺ B⟩` (A.9) with the Moore–Penrose
inverse: the sum over eigen-pairs with `m_{f_q}(μ_k, μ_l) > 0`. (`0` if `ρ` is not Hermitian.) -/
def fqForm (q : ℝ) (ρ A B : Matrix d d ℂ) : ℂ :=
  if hρ : ρ.IsHermitian then
    ∑ k, ∑ l,
      if 0 < mfq q (hρ.eigenvalues k) (hρ.eigenvalues l) then
        star (eigEntry hρ A k l) * eigEntry hρ B k l /
          (mfq q (hρ.eigenvalues k) (hρ.eigenvalues l) : ℂ)
      else 0
  else 0

/-- The rank-one operator `|u⟩⟨v|`. -/
def ketbra (u v : d → ℂ) : Matrix d d ℂ := Matrix.of fun i j => u i * star (v j)

/-- The Moore–Penrose inverse `(J^{f_q}_ρ)⁺ A`, `J^{f_q}_ρ(A) = qρA + (1 − q)Aρ` (A.47):
in the eigenbasis, `⟨k|A|l⟩ ↦ ⟨k|A|l⟩ / m_{f_q}(μ_k, μ_l)` where `m_{f_q} > 0`, and `0` elsewhere. -/
def JfqPinv (q : ℝ) (ρ A : Matrix d d ℂ) : Matrix d d ℂ :=
  if hρ : ρ.IsHermitian then
    ∑ k, ∑ l,
      (if 0 < mfq q (hρ.eigenvalues k) (hρ.eigenvalues l) then
        eigEntry hρ A k l / (mfq q (hρ.eigenvalues k) (hρ.eigenvalues l) : ℂ) else 0) •
        ketbra (hρ.eigenvectorBasis k).ofLp (hρ.eigenvectorBasis l).ofLp
  else 0

/-- The f_q-QFI matrix `(F^{f_q}_ρ)_{ij} = ⟨T_i, T_j⟩_{f_q,ρ}` (A.11), (5), of a model with tangents
`T_i = ∂_iρ` at `ρ`. -/
def fqQFI {ι : Type*} (q : ℝ) (ρ : Matrix d d ℂ) (T : ι → Matrix d d ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun i j => fqForm q ρ (T i) (T j)

/-- The weight of the eigen-pair `(k, l)` in the regularized closed form (A.35) of `Q^q_ρ`:
`q/μ_l` if `μ_k = 0 < μ_l`; `(1 − q)/μ_k` if `μ_l = 0 < μ_k`;
`q(1 − q)/((1 − q)μ_l + qμ_k)` if both are positive; `0` if both vanish. -/
def qgtWeight (q μk μl : ℝ) : ℝ :=
  if 0 < μk then
    (if 0 < μl then q * (1 - q) / mfq q μk μl else (1 - q) / μk)
  else
    (if 0 < μl then q / μl else 0)

/-- The metric adjusted QGT `Q^q_ρ` (q ∈ [0, 1]) of a model with tangents `T_i = ∂_iρ`, by the
regularized closed form (A.35):
`(Q^q_ρ)_{ij} = Σ_{k,l} w_q(μ_k, μ_l) conj⟨k|T_i|l⟩ ⟨k|T_j|l⟩`, which is `q(1 − q)(F^{f_q}_ρ)_{ij}` for
`q ∈ (0, 1)` (10), (A.28) and its continuous extension (A.36) at `q = 0, 1`. -/
def QGT {ι : Type*} (q : ℝ) (ρ : Matrix d d ℂ) (T : ι → Matrix d d ℂ) : Matrix ι ι ℂ :=
  if hρ : ρ.IsHermitian then
    Matrix.of fun i j => ∑ k, ∑ l,
      (qgtWeight q (hρ.eigenvalues k) (hρ.eigenvalues l) : ℂ) *
        (star (eigEntry hρ (T i) k l) * eigEntry hρ (T j) k l)
  else 0

/-- The projector `Π_ρ` onto the support of `ρ`: `Σ_{μ_k > 0} |k⟩⟨k|` (`0` if `ρ` is not Hermitian). -/
def supportProj (ρ : Matrix d d ℂ) : Matrix d d ℂ :=
  if hρ : ρ.IsHermitian then
    ∑ k, if 0 < hρ.eigenvalues k then
      ketbra (hρ.eigenvectorBasis k).ofLp (hρ.eigenvectorBasis k).ofLp else 0
  else 0

/-- The partial derivative `∂_{θ_i} ρ_θ |_{θ = θ₀}` of a family `θ ↦ ρ_θ` on `ℝ^ι`. -/
def familyTangent {ι : Type*} [Fintype ι] [DecidableEq ι] (ρθ : (ι → ℝ) → Matrix d d ℂ)
    (θ₀ : ι → ℝ) (i : ι) : Matrix d d ℂ :=
  Matrix.of (fderiv ℝ (fun θ (i j : d) => ρθ θ i j) θ₀ (Pi.single i 1))

section LieGroup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Hm : Type*} [TopologicalSpace Hm]
  (I : ModelWithCorners ℝ E Hm) {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace Hm G]

/-- The tangent at `g = e` of the unitary orbit `g ↦ 𝒰_g(ρ) = U(g) ρ U(g)†` along `v ∈ T_eG`
(Eq. (7): `i[X_v, ρ]` when `U(e) = I`). -/
def orbitTangent (U : G → Matrix d d ℂ) (ρ : Matrix d d ℂ) (v : E) : Matrix d d ℂ :=
  Matrix.of (mfderiv I 𝓘(ℝ, d → d → ℂ) (fun g (i j : d) => conjAct U g ρ i j) 1 v)

/-- The metric adjusted QGT `Q^q_ρ` of the unitary model `θ ↦ 𝒰_{g(θ)}(ρ)` in the basis `b` of
`T_eG` (Eqs. (7), (8), (10), (12)). -/
def QGTU {ι : Type*} (U : G → Matrix d d ℂ) (ρ : Matrix d d ℂ) (b : Module.Basis ι ℝ E)
    (q : ℝ) : Matrix ι ι ℂ :=
  QGT q ρ (fun i => orbitTangent I U ρ (b i))

/-- The f_q-QFI `F^{f_q}_ρ` of the unitary model in the basis `b` of `T_eG` (Eq. (8)). -/
def fqQFIU {ι : Type*} (U : G → Matrix d d ℂ) (ρ : Matrix d d ℂ) (b : Module.Basis ι ℝ E)
    (q : ℝ) : Matrix ι ι ℂ :=
  fqQFI q ρ (fun i => orbitTangent I U ρ (b i))

/-- The infinitesimal generator `X_v = −i ∂_v U(g)|_{g = e}` (p. 3) of a representation with
`U(e) = I`. -/
def generator (U : G → Matrix d d ℂ) (v : E) : Matrix d d ℂ :=
  (-Complex.I) • Matrix.of (mfderiv I 𝓘(ℝ, d → d → ℂ) (fun g (i j : d) => U g i j) 1 v)

/-- The lift `Ũ(g) = U(g)^{⊗d} / det U(g)` of a projective representation on `ℂ^d`, `d = |d|`
(Eq. (D.1)); it acts on `(ℂ^d)^{⊗d}`. -/
def liftRep (U : G → Matrix d d ℂ) (g : G) :
    Matrix (Fin (Fintype.card d) → d) (Fin (Fintype.card d) → d) ℂ :=
  (U g).det⁻¹ • ShadowTomography.UpperBound.tensorPow (U g) (Fintype.card d)

/-- `Q^q_{ρ,U} = (1/d) Q^q_{ρ^{⊗d}, Ũ}` (Eq. (D.4)) for a continuous projective representation. -/
def QGTLift {ι : Type*} (U : G → Matrix d d ℂ) (ρ : Matrix d d ℂ) (b : Module.Basis ι ℝ E)
    (q : ℝ) : Matrix ι ι ℂ :=
  ((Fintype.card d : ℂ)⁻¹) • QGTU I (liftRep U) (ShadowTomography.UpperBound.tensorPow ρ (Fintype.card d)) b q

end LieGroup

end SymBreakQGT


