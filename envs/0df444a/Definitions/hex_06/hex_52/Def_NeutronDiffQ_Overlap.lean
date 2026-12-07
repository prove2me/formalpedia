-- Prove2me | Definitions.hex_06.hex_52.Def_NeutronDiffQ_Overlap
-- name    : NeutronDiffQ_Overlap
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:15:59.14172+00:00
-- url     : https://prove2.me/theorems/0652eb75-60f9-5876-b6e3-b6edc14798be
-- title:
--   Objects of Theorem 14: $s$, top eigenvectors $u_h$, $\hat v_h$, $\theta$, $\theta_h$
-- statement:
--   Let $h=1/n$ and $N=(n-1)^3$. The **uniform superposition** is $s=N^{-1/2}\sum_i|i\rangle$. A vector $u_h\neq0$ is a **top eigenvector** if $(L_h+A_h)^{-1}C_hu_h=k_hu_h$ where $k_h$ is the largest real eigenvalue of $(L_h+A_h)^{-1}C_h$. Then
--   $$\hat v_h=\frac{C_h^{1/2}u_h}{\|C_h^{1/2}u_h\|},$$
--   with $C_h^{1/2}$ the positive semidefinite square root. With $f=\nu\Sigma_f$, for an eigenfunction $\phi$ of Problem 2 and the finite element function $\phi_h=\sum_m(u_h)_m\varphi_m$,
--   $$\theta=\frac{\|\sqrt f\,\phi\|_{L^1(\Omega)}}{\|\sqrt f\,\phi\|_{L^2(\Omega)}}\ \ \text{(E1)},\qquad \theta_h=\frac{\int_\Omega\sqrt f\,\phi_h}{\|\sqrt f\,\phi_h\|_{L^2(\Omega)}} .$$
--
--   These quantities measure the overlap of the uniform initial state with the principal eigenvector used by phase estimation.
--
--   **Formalization Note** $C_h^{1/2}$ is computed by the Hermitian functional calculus with $\sqrt{\cdot}$ ($C_h$ is symmetric positive semidefinite). Norms are Lebesgue norms on $(0,1)^3$.
-- source:
--   Childs, Johnston, Kiedrowski, Vempati, Yu, Quantum Algorithms for Heterogeneous PDEs: The Neutron Diffusion Eigenvalue Problem, arXiv:2604.05098v2, Theorem 14, p. 48; proof of Theorem 14, p. 49

import Mathlib
import Definitions.hex_6b.hex_42.Def_NeutronDiffQ_FEM

open MeasureTheory
open scoped Matrix

/-!
The objects of Theorem 14 and Lemmas 29-30 of arXiv:2604.05098v2 (Appendix E, pp. 48-49): the
uniform superposition `s`, the top eigenvectors `u_h` of `(L_h + A_h)⁻¹ C_h`, the normalized
vector `v̂_h = C_h^{1/2} u_h / ‖C_h^{1/2} u_h‖`, and the overlaps `θ`, `θ_h`.
-/

namespace NeutronDiffQ

open Classical in
/-- The principal square root `M^{1/2}` of a real symmetric matrix (via the Hermitian functional
calculus; for a positive semidefinite matrix it is the unique PSD square root). Junk `0` for a
non-symmetric matrix (never used: `C` is symmetric). -/
noncomputable def msqrt {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) :
    Matrix ι ι ℝ :=
  if h : M.IsHermitian then h.cfc Real.sqrt else 0

/-- The Euclidean norm `‖v‖₂` of a vector. -/
noncomputable def vnorm {ι : Type*} [Fintype ι] (v : ι → ℝ) : ℝ := Real.sqrt (∑ i, v i ^ 2)

/-- The uniform superposition `s = N^{-1/2} Σ_i |i⟩` over the `N = (1/h − 1)³` mesh nodes. -/
noncomputable def uniformVec (n : ℕ) : Node 3 n → ℝ :=
  fun _ => 1 / Real.sqrt (Fintype.card (Node 3 n))

/-- `(L_h + A_h)⁻¹ C_h`, `h = 1/n`. -/
noncomputable def invLAC (data : NeutronData) (n : ℕ) : Matrix (Node 3 n) (Node 3 n) ℝ :=
  (stiffMat data n + absorbMat data n)⁻¹ * fissionMat data n

/-- `u` is an eigenvector of `(L_h + A_h)⁻¹ C_h` for its maximum (real) eigenvalue `k`. -/
def IsTopEigvec (data : NeutronData) (n : ℕ) (u : Node 3 n → ℝ) (k : ℝ) : Prop :=
  u ≠ 0 ∧ invLAC data n *ᵥ u = k • u ∧
    IsGreatest {k' | ∃ v : Node 3 n → ℝ, v ≠ 0 ∧ invLAC data n *ᵥ v = k' • v} k

/-- `v̂_h = C_h^{1/2} u / ‖C_h^{1/2} u‖`. -/
noncomputable def vhat (data : NeutronData) (n : ℕ) (u : Node 3 n → ℝ) : Node 3 n → ℝ :=
  (vnorm (msqrt (fissionMat data n) *ᵥ u))⁻¹ • (msqrt (fissionMat data n) *ᵥ u)

/-- **(E1)**: `θ = ‖√f ϕ‖_{L¹(Ω)} / ‖√f ϕ‖_{L²(Ω)}` with `f = νΣf`. -/
noncomputable def thetaCont (data : NeutronData) (ϕ : E3 → ℝ) : ℝ :=
  (eLpNorm (fun x => Real.sqrt (data.nuSf x) * ϕ x) 1 (volume.restrict Omega)).toReal /
    (eLpNorm (fun x => Real.sqrt (data.nuSf x) * ϕ x) 2 (volume.restrict Omega)).toReal

/-- `θ_h = ∫_Ω √f ϕ_h / ‖√f ϕ_h‖_{L²(Ω)}` (proof of Theorem 14, p. 49), where
`ϕ_h = Σ_m u_m φ_m` is the finite element function of the coefficient vector `u`. -/
noncomputable def thetaH (data : NeutronData) (n : ℕ) (u : Node 3 n → ℝ) : ℝ :=
  (∫ x in Omega, Real.sqrt (data.nuSf x) * feFun n u x) /
    (eLpNorm (fun x => Real.sqrt (data.nuSf x) * feFun n u x) 2 (volume.restrict Omega)).toReal

end NeutronDiffQ


