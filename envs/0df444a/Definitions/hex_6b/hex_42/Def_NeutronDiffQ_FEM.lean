-- Prove2me | Definitions.hex_6b.hex_42.Def_NeutronDiffQ_FEM
-- name    : NeutronDiffQ_FEM
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:15:00.749702+00:00
-- url     : https://prove2.me/theorems/6b422079-a276-55b7-a267-e0ffc036b43e
-- title:
--   Hat functions, $V^h_0$, the matrices $M^{(d)},P^{(d)},L,A,C$ and Problems 3-4
-- statement:
--   Fix $h=1/n$ with $n\in\mathbb N$. **Nodal basis** (Definition 4). For a node $r_m=mh$ the 1D hat function is $\varphi_m(r)=\max(0,1-|r/h-m|)$, equal to $(r-r_{m-1})/h$ on $[r_{m-1},r_m]$, $(r_{m+1}-r)/h$ on $[r_m,r_{m+1}]$ and $0$ otherwise (15). In dimension $d$, $\varphi_{\mathbf m}(\mathbf r)=\prod_i\varphi_{m_i}(r_i)$ (16) for interior nodes $\mathbf m\in\{1,\dots,n-1\}^d$.
--
--   **Finite element space** (14). $V^h_0$ is the set of $f\in H^1_0(\Omega)$ whose restriction to every mesh cube $c_{pqr}$ is trilinear (in $\mathrm{span}\{1,x,y,z,xy,xz,yz,xyz\}$). Problem 3: $(\lambda_h,\phi_h)$ is an eigenpair if $\phi_h\in V^h_0$, $\phi_h\ne0$ and $a(\phi_h,\psi_h)=\lambda_h b(\phi_h,\psi_h)$ for all $\psi_h\in V^h_0$.
--
--   **Matrices** (Definitions 5-6, Problem 4). The mass matrix and Laplacian on $[0,1]^d$,
--   $$M^{(d)}_{\mathbf m,\mathbf m'}=\int_{[0,1]^d}\varphi_{\mathbf m}\varphi_{\mathbf m'},\qquad P^{(d)}_{\mathbf m,\mathbf m'}=\int_{[0,1]^d}\nabla\varphi_{\mathbf m}\cdot\nabla\varphi_{\mathbf m'},$$
--   and the $N\times N$ matrices ($N=(n-1)^3$)
--   $$L_{\mathbf m\mathbf m'}=\int_\Omega D\,\nabla\varphi_{\mathbf m}\cdot\nabla\varphi_{\mathbf m'},\quad A_{\mathbf m\mathbf m'}=\int_\Omega\Sigma_a\varphi_{\mathbf m}\varphi_{\mathbf m'},\quad C_{\mathbf m\mathbf m'}=\int_\Omega\nu\Sigma_f\varphi_{\mathbf m}\varphi_{\mathbf m'}.$$
--   The eigenvalues of Problem 4 are the $\lambda_h$ with $(L+A)u=\lambda_h Cu$ for some $u\in\mathbb R^N$, $u\neq0$. For a symmetric matrix, $\lambda_{\min},\lambda_{\max}$ are its extreme eigenvalues and $\kappa=\lambda_{\max}/\lambda_{\min}$.
--
--   **Admissible meshes** (Section III.B). $h=1/n$ is admissible if every mesh cell lies in one material region, i.e. $D,\Sigma_a,\nu\Sigma_f$ are constant on the interior of every cube. The set $B_0$ (proof of Theorem 4) consists of the interior nodes all of whose incident cubes have $\nu\Sigma_f=0$; $B_1$ is the rest. The element mass matrix of a cube $t$ of side $h$ is $M^t_{s,s'}=\int_t\varphi^t_s\varphi^t_{s'}$ (37) for the 8 trilinear Lagrange functions $\varphi^t_s$ of $t$.
--
--   **Formalization Note** Nodes are stored 0-based ($m\in$ `Fin (n-1)` is node $m+1$). Gradients are weak gradients (equal a.e. to the classical ones for these piecewise multilinear functions). $\lambda_{\min}$, $\lambda_{\max}$ are the infimum and supremum of the real spectrum, which for a symmetric matrix is its set of eigenvalues. The value of a coefficient on a cube is read at the cube's centre. Problem 3 and Problem 4 print "there exists $\phi_h$ / $u_h$" without "nonzero"; the eigenvector is required to be nonzero, as eigenvectors are.
-- source:
--   Childs, Johnston, Kiedrowski, Vempati, Yu, Quantum Algorithms for Heterogeneous PDEs: The Neutron Diffusion Eigenvalue Problem, arXiv:2604.05098v2, Definition 4 and (14), p. 9; Problems 3-4, p. 10; Definitions 5-6, p. 11; Section III.B, p. 7; Theorem 4 proof, p. 14; (37), p. 13

import Mathlib
import Definitions.hex_d5.hex_fe.Def_NeutronDiffQ_Data

open MeasureTheory
open scoped Matrix

/-!
The uniform finite element scheme of arXiv:2604.05098v2, Section IV.B-C (pp. 9-14):

* the 1D hat functions (15) and the `d`-dimensional nodal basis (16) for `h = 1/n` (Definition 4);
* the mesh cubes `c_pqr`, the space `V^h_0` of (14), and the Galerkin eigenproblem (Problem 3);
* the mass matrices `M^(d)` and Laplacians `P^(d)` (Definitions 5, 6) and the matrices `L, A, C`
  of Problem 4 with its eigenvalues;
* extreme eigenvalues and the condition number of a symmetric matrix;
* admissible meshes (each cell inside one material region, Section III.B, p. 7), cell values,
  the node set `B0` of the proof of Theorem 4, and the element mass matrix `M^t` of Lemma 5.

Throughout, the mesh size is `h = 1/n` with `n ∈ ℕ`, and the interior nodes are indexed
0-based: node `m : Fin (n-1)` is the paper's node `m + 1`, at position `(m+1)h`.
-/

namespace NeutronDiffQ

/-- The 1D hat function (15) of node `m` for mesh size `h = 1/n`:
`φ_m(r) = max(0, 1 - |n r - m|)`, i.e. `(r - r_{m-1})/h` on `[r_{m-1}, r_m]`,
`(r_{m+1} - r)/h` on `[r_m, r_{m+1}]`, and `0` otherwise, with `r_m = m h`. -/
noncomputable def hat (n m : ℕ) (r : ℝ) : ℝ := max 0 (1 - |(n : ℝ) * r - m|)

/-- Interior nodes of the uniform mesh of `[0,1]^d` with `h = 1/n`: `(n-1)^d` of them, a node
being a multi-index with entries in `{1, …, n-1}` (stored 0-based). -/
abbrev Node (d n : ℕ) := Fin d → Fin (n - 1)

/-- The nodal basis function (16): `φ_m(r) = ∏_{i} φ_{m_i}(r_i)`. -/
noncomputable def nodal (d n : ℕ) (m : Node d n) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∏ i, hat n ((m i : ℕ) + 1) (x i)

/-- The finite element function `Σ_m u_m φ_m` with coefficient vector `u ∈ ℝ^N` (3D). -/
noncomputable def feFun (n : ℕ) (u : Node 3 n → ℝ) (x : E3) : ℝ := ∑ m, u m * nodal 3 n m x

/-- The weak partial derivative on `(0,1)^d`. -/
noncomputable def wpartialD (d : ℕ) (i : Fin d) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    EuclideanSpace ℝ (Fin d) → ℝ :=
  HunterPDE.Shared.weakDeriv (openUnitCube d) (Pi.single i 1 : Fin d → ℕ) f

/-- **Definition 5** (p. 11): the `d`-dimensional mass matrix
`M^(d)_{m,m'} = ∫_{[0,1]^d} φ_m φ_{m'} dx` (used for `d = 1, 3`). -/
noncomputable def massMat (d n : ℕ) : Matrix (Node d n) (Node d n) ℝ :=
  fun m m' => ∫ x in openUnitCube d, nodal d n m x * nodal d n m' x

/-- **Definition 6** (p. 11): the `d`-dimensional Laplacian
`P^(d)_{m,m'} = ∫_{[0,1]^d} ∇φ_m · ∇φ_{m'} dx` (weak gradients; used for `d = 1, 3`). -/
noncomputable def lapMat (d n : ℕ) : Matrix (Node d n) (Node d n) ℝ :=
  fun m m' => ∫ x in openUnitCube d,
    ∑ i, wpartialD d i (nodal d n m) x * wpartialD d i (nodal d n m') x

/-- The matrix `L` of Problem 4 (20): `L_{m,m'} = ∫_Ω D ∇φ_m · ∇φ_{m'} dx`. -/
noncomputable def stiffMat (data : NeutronData) (n : ℕ) : Matrix (Node 3 n) (Node 3 n) ℝ :=
  fun m m' => ∫ x in Omega, data.D x * gradDot (nodal 3 n m) (nodal 3 n m') x

/-- The matrix `A` of Problem 4 (20): `A_{m,m'} = ∫_Ω Σa φ_m φ_{m'} dx`. -/
noncomputable def absorbMat (data : NeutronData) (n : ℕ) : Matrix (Node 3 n) (Node 3 n) ℝ :=
  fun m m' => ∫ x in Omega, data.Sa x * nodal 3 n m x * nodal 3 n m' x

/-- The matrix `C` of Problem 4 (20): `C_{m,m'} = ∫_Ω νΣf φ_m φ_{m'} dx`. -/
noncomputable def fissionMat (data : NeutronData) (n : ℕ) : Matrix (Node 3 n) (Node 3 n) ℝ :=
  fun m m' => ∫ x in Omega, data.nuSf x * nodal 3 n m x * nodal 3 n m' x

/-- **Problem 4** (p. 10): the eigenvalues `λ_h` of the discrete generalized eigenproblem
`(L + A) u = λ_h C u` with `u ∈ ℝ^N`, `u ≠ 0`. -/
def discreteEigenvalues (data : NeutronData) (n : ℕ) : Set ℝ :=
  {lam | ∃ u : Node 3 n → ℝ, u ≠ 0 ∧
    (stiffMat data n + absorbMat data n) *ᵥ u = lam • (fissionMat data n *ᵥ u)}

/-- The closed mesh cube `c_p = ∏ᵢ [p_i h, (p_i+1) h]` (the paper's `c_pqr` with 1-based
indices `p+1`), `h = 1/n`. -/
def closedCell (n : ℕ) (p : Fin 3 → Fin n) : Set E3 :=
  {x | ∀ i, (p i : ℝ) / n ≤ x i ∧ x i ≤ ((p i : ℝ) + 1) / n}

/-- The open mesh cube (interior of `c_p`). -/
def openCell (n : ℕ) (p : Fin 3 → Fin n) : Set E3 :=
  {x | ∀ i, (p i : ℝ) / n < x i ∧ x i < ((p i : ℝ) + 1) / n}

/-- **`V^h_0`** (14), `h = 1/n`: the functions of `H¹₀(Ω)` whose restriction to every mesh cube
is trilinear, i.e. in `span{1, x, y, z, xy, xz, yz, xyz}` (13) (this span is invariant under the
translations `F_pqr`, so `Q1(c_pqr)` is the same span in the global coordinates). -/
def FESpace (n : ℕ) : Set (E3 → ℝ) :=
  {f | H10 f ∧ ∀ p : Fin 3 → Fin n, ∃ c : (Fin 3 → Fin 2) → ℝ,
    ∀ x ∈ closedCell n p, f x = ∑ s, c s * ∏ i, (x i) ^ (s i : ℕ)}

/-- **Problem 3** (p. 10): `(λ_h, ϕ_h)` is an eigenpair of the finite element problem if
`ϕ_h ∈ V^h_0`, `ϕ_h ≠ 0` and `a(ϕ_h, ψ_h) = λ_h b(ϕ_h, ψ_h)` for all `ψ_h ∈ V^h_0`. -/
def IsFEEigenpair (data : NeutronData) (n : ℕ) (lam : ℝ) (ϕ : E3 → ℝ) : Prop :=
  ϕ ∈ FESpace n ∧ ¬ (ϕ =ᵐ[volume.restrict Omega] 0) ∧
    ∀ ψ ∈ FESpace n, aForm data ϕ ψ = lam * bForm data ϕ ψ

section Spectrum

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The minimum eigenvalue of a real square matrix: the least element of its real spectrum
(used for symmetric matrices, whose real spectrum is the set of their eigenvalues). -/
noncomputable def eigMin (M : Matrix ι ι ℝ) : ℝ := sInf (spectrum ℝ M)

/-- The maximum eigenvalue of a real square matrix (symmetric in every use). -/
noncomputable def eigMax (M : Matrix ι ι ℝ) : ℝ := sSup (spectrum ℝ M)

/-- The condition number `κ = λmax / λmin` (used for symmetric positive definite matrices). -/
noncomputable def condNum (M : Matrix ι ι ℝ) : ℝ := eigMax M / eigMin M

end Spectrum

/-- The value of a coefficient on the mesh cube `c_p`, read at its centre (on an admissible mesh
the coefficient is constant on the open cube). -/
noncomputable def cellValue (f : E3 → ℝ) (n : ℕ) (p : Fin 3 → Fin n) : ℝ :=
  f (WithLp.toLp 2 fun i => ((p i : ℝ) + 1 / 2) / n)

/-- **Admissible mesh** (Section III.B, p. 7: "each cell contains only one material region"):
`h = 1/n` with `n ≥ 1`, and `D`, `Σa`, `νΣf` are constant on the interior of every mesh cube. -/
def IsAdmissible (data : NeutronData) (n : ℕ) : Prop :=
  1 ≤ n ∧ ∀ p : Fin 3 → Fin n, ∀ x ∈ openCell n p, ∀ y ∈ openCell n p,
    data.D x = data.D y ∧ data.Sa x = data.Sa y ∧ data.nuSf x = data.nuSf y

/-- Node `m` (at `(m+1)h`) is incident to mesh cube `c_p` (it is one of its 8 corners). -/
def Incident {n : ℕ} (m : Node 3 n) (p : Fin 3 → Fin n) : Prop :=
  ∀ i, (p i : ℕ) = m i ∨ (p i : ℕ) = (m i : ℕ) + 1

open Classical in
/-- The set `B0` of the proof of Theorem 4 (p. 14): interior nodes all of whose incident mesh
cubes have `νΣf = 0`. Its complement is `B1`. -/
noncomputable def zeroFissionNodes (data : NeutronData) (n : ℕ) : Finset (Node 3 n) :=
  Finset.univ.filter fun m => ∀ p, Incident m p → cellValue data.nuSf n p = 0

/-- The restriction of `C` to the nodes of `B1` (the complement of `B0`). -/
noncomputable def fissionBlockB1 (data : NeutronData) (n : ℕ) :
    Matrix {m // m ∉ zeroFissionNodes data n} {m // m ∉ zeroFissionNodes data n} ℝ :=
  (fissionMat data n).submatrix Subtype.val Subtype.val

/-- The local 1D basis functions on the cell `[a, a+h]`: index `0` is the function equal to `1`
at `a` and `0` at `a+h`, index `1` the reverse (the paper's indices 1 and 2). -/
noncomputable def localHat (a h : ℝ) (s : Fin 2) (t : ℝ) : ℝ :=
  if s = 0 then (a + h - t) / h else (t - a) / h

/-- **The element mass matrix `M^t`** (37), Lemma 5 (p. 13), for the cube `t = ∏ᵢ [aᵢ, aᵢ + h]`:
`M^t_{s,s'} = ∫_t φ^t_s φ^t_{s'} dx`, where `φ^t_s(x) = ∏ᵢ localHat aᵢ h sᵢ xᵢ`, `s ∈ {0,1}³`
(the paper's `ijk ∈ {1,2}³`). -/
noncomputable def elemMass (a : Fin 3 → ℝ) (h : ℝ) :
    Matrix (Fin 3 → Fin 2) (Fin 3 → Fin 2) ℝ :=
  fun s s' => ∫ x in {x : E3 | ∀ i, a i ≤ x i ∧ x i ≤ a i + h},
    (∏ i, localHat (a i) h (s i) (x i)) * ∏ i, localHat (a i) h (s' i) (x i)

end NeutronDiffQ


