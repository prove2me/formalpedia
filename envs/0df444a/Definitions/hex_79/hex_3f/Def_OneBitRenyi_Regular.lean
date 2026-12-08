-- Prove2me | Definitions.hex_79.hex_3f.Def_OneBitRenyi_Regular
-- name    : OneBitRenyi_Regular
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:19:48.465858+00:00
-- url     : https://prove2.me/theorems/793f7055-4cb8-51e1-aa1e-7d68991be258
-- title:
--   Left regular representation on $\ell^2(G)$, strong convergence (Definition 3.4), the radii $\Gamma_{r,d}$, $\Gamma_n$, $\Gamma_\infty$, and realification
-- statement:
--   For a discrete group $G$, $\lambda_G(g)\delta_h=\delta_{gh}$ on $\ell^2(G)$, and $\lambda_G(z)=\sum_gc_g\lambda_G(g)$ for $z=\sum c_gg\in\mathbb C[G]$. Matrices $\rho_n(g)\in U(m_n)$ **strongly converge** to $\lambda_G$ if $\|\rho_n(z)\|\to\|\lambda_G(z)\|$ for every $z\in\mathbb C[G]$, with $\rho_n(z)=\sum_gc_g\rho_n(g)$. Random representations on probability spaces $(\Omega_n,P_n)$ strongly converge **in probability** if, for every fixed $z$ and $\delta>0$, $P_n(|\|\rho_n(z)\|-\|\lambda_G(z)\||>\delta)\to0$ (Definition 3.4). Further,
--
--   $$
--   \Gamma_{r,d}=\sup_{A}\Big\|\sum_{s,t\in S}a_{s,t}\lambda_{r,d}(s^{-1}t)\Big\|\quad(58),\qquad
--   \Gamma_n=\sup_A\Big\|\sum_{i,j}a_{ij}\pi_n(s_i^{-1}s_j)\Big\|,\quad \Gamma_\infty=\sup_A\Big\|\sum_{i,j}a_{ij}\lambda_G(s_i^{-1}s_j)\Big\|\quad(76),(77),
--   $$
--
--   over admissible $A$ (Hermitian, traceless, $\|A\|_{HS}=1$). The realification of $U\in M_m(\mathbb C)$ is $U^R=\begin{pmatrix}\Re U&-\Im U\\ \Im U&\Re U\end{pmatrix}$.
--
--   **Formalization Note** $\ell^2(G)$ is `lp (fun _ ↦ ℂ) 2` and $\mathbb C[G]$ is `G →₀ ℂ`. The predicates are stated for families of matrices; the theorems require separately that they come from unitary or orthogonal representations. A real orthogonal representation is tested through its complexification. Probabilities of events are outer measures. ℓ²(G) and λ_G duplicate `DerandSq.L2`/`DerandSq.leftReg`, which are not yet published.
-- source:
--   G. Zhen, C. Zhu, R. Chen, X. Wang, Almost One Bit Violation of Minimum-Output Rényi Entropy Additivity Simultaneously at All Orders, arXiv:2609.18747v1, Section 3.2, pp. 7–8; Definition 3.4, p. 8; Lemma 3.7, p. 9; Section 5, p. 17, Eq. (58); Section 6.1, p. 21, Eqs. (76)–(77)

import Mathlib
import Definitions.hex_ef.hex_7b.Def_OneBitRenyi_Renyi
import Definitions.hex_b9.hex_dd.Def_OneBitRenyi_Radius
import Definitions.hex_26.hex_d3.Def_OneBitRenyi_Model

open Matrix MeasureTheory Filter Topology
open scoped ComplexOrder

/-!
# The left regular representation, strong convergence (Definition 3.4), the regular radius
# `Γ_{r,d}`, the radii `Γ_n`, `Γ_∞`, and realification

arXiv:2609.18747v1, Section 3.2, p. 7 (`λ_G`), p. 8 (`λ_G(f)`); Definition 3.4, p. 8;
Lemma 3.7, p. 9 (realification); Section 5, p. 17, Eqs. (58)–(59); Section 6.1, p. 21,
Eqs. (76)–(77).

* `ℓ²(G) = lp (fun _ : G ↦ ℂ) 2`; `λ_G(g) δ_h = δ_{gh}`, i.e. `(λ_G(g) f)(h) = f(g⁻¹ h)`.
* An element `z = Σ c_g g ∈ C[G]` is a finitely supported `c : G →₀ ℂ`; `λ_G(z) = Σ c_g λ_G(g)` and,
  for a family of matrices `ρ(g)`, `ρ(z) = Σ c_g ρ(g)`. Norms are operator norms.
* Strong convergence of `ρ_n` to `λ_G`: `‖ρ_n(z)‖ → ‖λ_G(z)‖` for every `z ∈ C[G]`; in probability:
  for every fixed `z` the convergence holds in probability. The predicate is stated for families of
  matrices; the statements require `ρ_n` to be unitary (or real orthogonal) representations
  separately. A real orthogonal representation is viewed in `U(m)` through `cplx`.
* `Γ_{r,d} = sup_{A admissible} ‖Σ_{s,t ∈ S} a_{s,t} λ_{r,d}(s⁻¹ t)‖` (58), with `A` indexed by `S`.
-/

namespace OneBitRenyi

noncomputable section

/-- `ℓ²(G)`, the square-summable complex functions on a discrete group. -/
abbrev L2 (Γ : Type*) := lp (fun _ : Γ => ℂ) 2

/-- The left regular representation `λ_G(g) δ_h = δ_{gh}`, i.e. `(λ_G(g) f)(h) = f(g⁻¹ h)` (p. 7). -/
def leftReg {Γ : Type*} [Group Γ] (g : Γ) : L2 Γ →L[ℂ] L2 Γ :=
  LinearMap.mkContinuous
    { toFun := fun f => ⟨fun h => f (g⁻¹ * h), by
        have hf := (lp.memℓp f)
        rw [memℓp_gen_iff (by norm_num)] at hf
        show Memℓp (fun h : Γ => f (g⁻¹ * h)) 2
        rw [memℓp_gen_iff (by norm_num)]
        exact (Equiv.mulLeft g⁻¹).summable_iff.mpr hf⟩
      map_add' := fun f f' => by ext h; rfl
      map_smul' := fun c f => by ext h; rfl }
    1
    (by
      intro f
      rw [one_mul]
      apply le_of_eq
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [lp.norm_eq_tsum_rpow (by norm_num), lp.norm_eq_tsum_rpow (by norm_num)]
      congr 1
      exact (Equiv.mulLeft g⁻¹).tsum_eq (fun h => ‖f h‖ ^ (2 : ENNReal).toReal))

/-- `λ_G(z) = Σ_g c_g λ_G(g)` for `z = Σ c_g g ∈ C[G]` (p. 8). -/
def regOp {Γ : Type*} [Group Γ] (z : Γ →₀ ℂ) : L2 Γ →L[ℂ] L2 Γ :=
  z.sum fun g c => c • leftReg g

/-- `ρ(z) = Σ_g c_g ρ(g)` (Definition 3.4). -/
def repOp {Γ ι : Type*} (ρ : Γ → Matrix ι ι ℂ) (z : Γ →₀ ℂ) : Matrix ι ι ℂ :=
  z.sum fun g c => c • ρ g

/-- Definition 3.4: `ρ_n` strongly converges to the left regular representation `λ_G`. -/
def StronglyConverges {Γ : Type*} [Group Γ] {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    [∀ n, DecidableEq (ι n)] (ρ : ∀ n, Γ → Matrix (ι n) (ι n) ℂ) : Prop :=
  ∀ z : Γ →₀ ℂ, Tendsto (fun n => opNorm (repOp (ρ n) z)) atTop (𝓝 ‖regOp z‖)

/-- Definition 3.4, random version: the random family `ω ↦ ρ_n(ω)` on probability spaces
`(Ω_n, P_n)` strongly converges in probability to `λ_G`: for every fixed `z ∈ C[G]` and `δ > 0`,
`P_n(|‖ρ_n(z)‖ − ‖λ_G(z)‖| > δ) → 0` (outer measure of the event). -/
def StronglyConvergesInProb {Γ : Type*} [Group Γ] {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    [∀ n, DecidableEq (ι n)] {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) (ρ : ∀ n, Ω n → Γ → Matrix (ι n) (ι n) ℂ) : Prop :=
  ∀ z : Γ →₀ ℂ, ∀ δ : ℝ, 0 < δ →
    Tendsto (fun n => P n {ω | δ < |opNorm (repOp (ρ n ω) z) - ‖regOp z‖|}) atTop (𝓝 0)

/-- `Γ_n = sup_{A admissible} ‖Σ_{i,j} a_ij ρ(s_i⁻¹ s_j)‖` for a fixed tuple `s_1, …, s_K` (Eq. (76)). -/
def gammaRep {Γ ι : Type*} [Group Γ] [Fintype ι] [DecidableEq ι] {K : ℕ}
    (ρ : Γ → Matrix ι ι ℂ) (s : Fin K → Γ) : ℝ :=
  sSup ((fun A : Matrix (Fin K) (Fin K) ℂ => opNorm (∑ i, ∑ j, A i j • ρ ((s i)⁻¹ * s j))) ''
    {A | Admissible A})

/-- `Γ_∞ = sup_{A admissible} ‖Σ_{i,j} a_ij λ_G(s_i⁻¹ s_j)‖` (Eq. (77)). -/
def gammaReg {Γ : Type*} [Group Γ] {K : ℕ} (s : Fin K → Γ) : ℝ :=
  sSup ((fun A : Matrix (Fin K) (Fin K) ℂ => ‖∑ i, ∑ j, A i j • leftReg ((s i)⁻¹ * s j)‖) ''
    {A | Admissible A})

/-- The regular radius `Γ_{r,d} = sup_{A admissible} ‖Σ_{s,t ∈ S} a_{s,t} λ_{r,d}(s⁻¹ t)‖` (Eq. (58)). -/
def GammaRD (r d : ℕ) : ℝ :=
  sSup ((fun A : Matrix (S r d) (S r d) ℂ =>
      ‖∑ s, ∑ t, A s t • leftReg (((s : G r d))⁻¹ * (t : G r d))‖) '' {A | Admissible A})

/-- The realification `ρ^R = [[Re ρ, −Im ρ], [Im ρ, Re ρ]]` of a complex matrix (Lemma 3.7). -/
def realify {ι : Type*} (U : Matrix ι ι ℂ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  Matrix.fromBlocks (U.map Complex.re) (-(U.map Complex.im)) (U.map Complex.im) (U.map Complex.re)

end

end OneBitRenyi


