-- Prove2me | Definitions.hex_39.hex_41.Def_SuperaddPerm_SupportPoly
-- name    : SuperaddPerm_SupportPoly
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:37:46.441258+00:00
-- url     : https://prove2.me/theorems/39416d97-1430-5d06-8765-6cd8c9a6058c
-- title:
--   Support polynomials $p_A$, $q_A$ and the coefficients $C_{\xi,\eta}(A)$ (Section 4.1)
-- statement:
--   With $E_0=(\mathbb C^k\otimes\mathbb C^k)\otimes(\mathbb C^m\otimes\mathbb C^m)\otimes\mathbb C^\ell$ (Eq. (136)), $Q=I_{k^2}\otimes(p_q\otimes I_m)\otimes I_\ell$, $G=\operatorname{Ran}Q$, $r_0=\dim G=k^2qm\ell$ (Eq. (137)), $V_\xi=\Pi_\xi\otimes R_\xi$ (Eq. (138)), $\hat A=((A\otimes I_k)\otimes I_{m^2})\otimes I_\ell$ (Eq. (139)) and $C_{\xi,\eta}(A)=QV_\xi^*\hat AV_\eta Q|_G\in M_{r_0}$ (Eq. (140)):
--
--   $$p_A(Z)=\sum_{\xi,\eta\in\Theta}C_{\xi,\eta}(A)\otimes Z_\xi^{-1}Z_\eta=\sum_{|w|\le2}A_w(A)\otimes Z_w,\qquad A_w(A)=\sum_{\mathrm{red}(z_\xi^{-1}z_\eta)=w}C_{\xi,\eta}(A)$$
--
--   (Eqs. (142)-(143)) and $q_A=p_A+I_G\otimes Z_e$ (Eq. (151)).
--
--   **Formalization Note** $G$ is indexed by the coordinate vectors of $E_0$ whose first $m$-index is $<q$ (a basis of $\operatorname{Ran}Q$), so $M_{r_0}$ is the matrix algebra over that index set. $p_A$ is the sum of the monomials $C_{\xi,\eta}(A)\otimes Z_{z_\xi^{-1}z_\eta}$; the coefficient of $p_A$ at a reduced word $w$ is $A_w(A)$.
-- source:
--   B. Lovitz and P. Wu, arXiv:2608.25961v2, Section 4.1, Eqs. (136)-(143), (151), pp. 21-23

import Definitions.hex_c5.hex_d4.Def_SuperaddPerm_GroupPoly

/-!
# Support polynomials `p_A`, `q_A` (Section 4.1)

B. Lovitz and P. Wu, arXiv:2608.25961v2, Section 4.1, pp. 21-23, (136)-(152).

* `E₀ = (ℂ^k ⊗ ℂ^k) ⊗ (ℂ^m ⊗ ℂ^m) ⊗ ℂ^ℓ` (136), index `E0 k m ℓ`;
* `Q = I_{k²} ⊗ (p_q ⊗ I_m) ⊗ I_ℓ`, `G = Ran Q`, `r₀ = dim G = k²qmℓ` (137): `G` is spanned by the
  coordinate vectors whose first `m`-index is `< q`, index `Gidx k m q ℓ`;
* `V_ξ = Π_ξ ⊗ R_ξ` (138), `Â = ((A ⊗ I_k) ⊗ I_{m²}) ⊗ I_ℓ` (139),
  `C_{ξ,η}(A) = Q V_ξ* Â V_η Q|_G` (140);
* `p_A(Z) = ∑_{ξ,η} C_{ξ,η}(A) ⊗ Z_ξ⁻¹ Z_η` (143), whose coefficient at a reduced word `w` is
  `A_w(A) = ∑_{red(z_ξ⁻¹ z_η) = w} C_{ξ,η}(A)` (142), and `q_A = p_A + I_G ⊗ Z_e` (151);
* the unitary `D(W) = ∑_ξ V_ξ ⊗ W_ξ` for a unitary tuple `W` (p. 23).
-/

noncomputable section

namespace SuperaddPerm

open Matrix

/-- The index of `E₀ = (ℂ^k ⊗ ℂ^k) ⊗ (ℂ^m ⊗ ℂ^m) ⊗ ℂ^ℓ` (p. 21, (136)). -/
abbrev E0 (k m ℓ : ℕ) := Fin k × Fin k × Fin m × Fin m × Fin ℓ

/-- The coordinates spanning `G = Ran Q`, `Q = I_{k²} ⊗ (p_q ⊗ I_m) ⊗ I_ℓ` (p. 21, (137)): the
first `m`-index lies in `{0, …, q − 1}`. `|Gidx| = k²qmℓ = r₀` when `q ≤ m`. -/
abbrev Gidx (k m q ℓ : ℕ) := {x : E0 k m ℓ // x.2.2.1.val < q}

variable {k m ℓ : ℕ}

/-- `V_ξ = Π_ξ ⊗ R_ξ ∈ B(E₀)`, `Π_ξ = |ξ⟩⟨ξ|` (p. 21, (138)). -/
def Vmat (R : Theta k m → Matrix (Fin ℓ) (Fin ℓ) ℂ) (ξ : Theta k m) :
    Matrix (E0 k m ℓ) (E0 k m ℓ) ℂ :=
  fun x y => bellProj ξ x.1 x.2.1 x.2.2.1 x.2.2.2.1 y.1 y.2.1 y.2.2.1 y.2.2.2.1 *
    R ξ x.2.2.2.2 y.2.2.2.2

/-- `Â = ((A ⊗ I_k) ⊗ I_{m²}) ⊗ I_ℓ ∈ B(E₀)` (p. 21, (139)). -/
def Ahat (m ℓ : ℕ) {k : ℕ} (A : Matrix (Fin k) (Fin k) ℂ) : Matrix (E0 k m ℓ) (E0 k m ℓ) ℂ :=
  fun x y => if x.2 = y.2 then A x.1 y.1 else 0

/-- `C_{ξ,η}(A) = Q V_ξ* Â V_η Q|_G ∈ B(G) ≅ M_{r₀}` (p. 21, (140)). -/
def Ccoef (q : ℕ) (R : Theta k m → Matrix (Fin ℓ) (Fin ℓ) ℂ) (ξ η : Theta k m)
    (A : Matrix (Fin k) (Fin k) ℂ) : Matrix (Gidx k m q ℓ) (Gidx k m q ℓ) ℂ :=
  fun g g' => ((Vmat R ξ)ᴴ * Ahat m ℓ A * Vmat R η) g.1 g'.1

/-- The support polynomial `p_A(Z) = ∑_{ξ,η ∈ Θ} C_{ξ,η}(A) ⊗ Z_ξ⁻¹ Z_η ∈ M_{r₀} ⊙ ℂ[F_Θ]`
(p. 22, (143)); its coefficient at the reduced word `w` is `A_w(A)` of (142). -/
def pA (q : ℕ) (R : Theta k m → Matrix (Fin ℓ) (Fin ℓ) ℂ) (A : Matrix (Fin k) (Fin k) ℂ) :
    GPoly (Gidx k m q ℓ) (Theta k m) :=
  ∑ ξ : Theta k m, ∑ η : Theta k m,
    Finsupp.single ((FreeGroup.of ξ)⁻¹ * FreeGroup.of η) (Ccoef q R ξ η A)

/-- The positive shift `q_A(Z) = p_A(Z) + I_G ⊗ Z_e` (p. 23, (151)). -/
def qA (q : ℕ) (R : Theta k m → Matrix (Fin ℓ) (Fin ℓ) ℂ) (A : Matrix (Fin k) (Fin k) ℂ) :
    GPoly (Gidx k m q ℓ) (Theta k m) :=
  pA q R A + Finsupp.single 1 1

end SuperaddPerm


