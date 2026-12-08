-- Prove2me | Definitions.hex_96.hex_de.Def_ChainMapGadgets_LogicalAction
-- name    : ChainMapGadgets_LogicalAction
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T03:27:57.729485+00:00
-- url     : https://prove2.me/theorems/96de7509-5cc9-529f-b17d-04693bfe89bb
-- title:
--   Logical bases, induced logical actions $\Gamma_Z,\Gamma_X$, $\Omega$, targeted families (42), $\Gamma_{AB}$ and (92)
-- statement:
--   **Logical bases.** The rows of $L_Z\in\mathbb F_2^{k\times n}$ represent a basis of $H_1(Q)$: each row is a cycle, the rows and the boundaries span the cycles, and no nontrivial combination of rows is a boundary. Likewise the rows of $L_X\in\mathbb F_2^{k\times n}$ represent a basis of $H^1(Q)=\ker H_Z/\operatorname{im}H_X^{\mathsf T}$. $\Omega_Q:=L_X^Q(L_Z^Q)^{\mathsf T}$.
--
--   **Induced logical actions.** For $\gamma_1\in\mathbb F_2^{n_A\times n_B}$, $\Gamma_Z(\gamma_1)\in\mathbb F_2^{k_A\times k_B}$ is the matrix with $\gamma_1(L_Z^B)^{\mathsf T}=\partial_2^A\beta_Z+(L_Z^A)^{\mathsf T}\Gamma_Z(\gamma_1)$ for some $\beta_Z\in\mathbb F_2^{r_Z^A\times k_B}$ (32), and $\Gamma_X(\gamma_1)\in\mathbb F_2^{k_B\times k_A}$ the matrix with $\gamma_1^{\mathsf T}(L_X^A)^{\mathsf T}=(\partial_1^B)^{\mathsf T}\beta_X+(L_X^B)^{\mathsf T}\Gamma_X(\gamma_1)$ for some $\beta_X\in\mathbb F_2^{r_X^B\times k_A}$ (33). For $\gamma_1\in\mathrm{Hom}_1(B,A)$ and logical bases, these matrices exist and are unique; the definition picks such a solution when one exists (and is $0$ otherwise, a value never used under the hypotheses of the theorems). $\Gamma(\gamma_1):=(\Gamma_Z(\gamma_1),\Gamma_X(\gamma_1))$ (40).
--
--   **Targeted families.** For linear $\mathcal T:\mathbb F_2^{k_A\times k_B}\oplus\mathbb F_2^{k_B\times k_A}\to\mathbb F_2^t$ and $b\in\mathbb F_2^t$: $\mathrm{Hom}_1(B,A)|_{(\mathcal T,b)}=\{\gamma_1\in\mathrm{Hom}_1(B,A)\mid\mathcal T(\Gamma(\gamma_1))=b\}$ (42). $\Gamma_{AB}(\zeta_1):=L_X^A\zeta_1(L_X^B)^{\mathsf T}$ (89) and, for linear $\mathcal T_{\mathrm{CZ}}:\mathbb F_2^{k_A\times k_B}\to\mathbb F_2^t$, $\mathrm{Diag}_1(B,A)|_{(\mathcal T_{\mathrm{CZ}},b)}=\{\zeta_1\in\mathrm{Diag}_1(B,A)\mid\mathcal T_{\mathrm{CZ}}(\Gamma_{AB}(\zeta_1))=b\}$ (92).
-- source:
--   Benhemou and Berthusen, Automated logical Clifford gadgets for heterogeneous architectures via chain maps, arXiv:2607.02482v1, Section 2.1, p. 4; Section 4.2, Eqs. (32)-(35), p. 8-9; Section 5.1, Eqs. (40)-(42), p. 10; Appendix B.3, Eqs. (89)-(92), p. 32

import Mathlib
import Definitions.hex_fa.hex_b5.Def_ChainMapGadgets_ChainMap

set_option autoImplicit false

open Matrix

namespace ChainMapGadgets

/-! Logical representatives and induced logical actions (arXiv:2607.02482v1, Section 2.1 p. 4,
Section 4.2 Eqs. (32)-(35) pp. 8-9, Section 5.1 Eqs. (40)-(42) p. 10, Appendix B.3
Eqs. (89)-(92) p. 32). -/

/-- "The rows of `LZ ∈ 𝔽₂^{k × n}` are representatives of a basis of `H₁(Q) = ker ∂₁ / im ∂₂`":
every row is a cycle, the rows together with the boundaries span the cycles, and no nontrivial
`𝔽₂`-combination of the rows is a boundary. -/
def IsZLogicalBasis (Q : CSSCode) {k : ℕ} (LZ : Matrix (Fin k) (Fin Q.n) (ZMod 2)) : Prop :=
  (∀ i, LZ i ∈ Q.cycles) ∧
    Q.boundaries ⊔ Submodule.span (ZMod 2) (Set.range fun i => LZ i) = Q.cycles ∧
    ∀ c : Fin k → ZMod 2, (∑ i, c i • LZ i) ∈ Q.boundaries → c = 0

/-- "The rows of `LX ∈ 𝔽₂^{k × n}` are representatives of a basis of
`H¹(Q) = ker ∂₂ᵀ / im ∂₁ᵀ`" (Eq. (83)): every row lies in `ker H_Z`, the rows together with
`im H_Xᵀ` span `ker H_Z`, and no nontrivial combination of the rows lies in `im H_Xᵀ`. -/
def IsXLogicalBasis (Q : CSSCode) {k : ℕ} (LX : Matrix (Fin k) (Fin Q.n) (ZMod 2)) : Prop :=
  (∀ i, LX i ∈ Q.cocycles) ∧
    Q.coboundaries ⊔ Submodule.span (ZMod 2) (Set.range fun i => LX i) = Q.cocycles ∧
    ∀ c : Fin k → ZMod 2, (∑ i, c i • LX i) ∈ Q.coboundaries → c = 0

/-- The pairing matrix `Ω_Q := L_X^Q (L_Z^Q)ᵀ` (Proposition 4.1, p. 9). -/
def Omega (Q : CSSCode) {k : ℕ} (LX LZ : Matrix (Fin k) (Fin Q.n) (ZMod 2)) :
    Matrix (Fin k) (Fin k) (ZMod 2) :=
  LX * LZᵀ

/-- The induced logical Z-action `Γ_Z(γ₁) ∈ 𝔽₂^{k_A × k_B}` (Eq. (32), p. 8): the matrix with
`γ₁ (L_Z^B)ᵀ = ∂₂^A β_Z + (L_Z^A)ᵀ Γ_Z(γ₁)` for some `β_Z ∈ 𝔽₂^{r_Z^A × k_B}` (`∂₂^A = (H_Z^A)ᵀ`).
When `γ₁ ∈ Hom₁(B, A)` and the rows of `L_Z^A`, `L_Z^B` represent bases of `H₁`, such a matrix
exists and is unique, and this is it; otherwise the value `0` is a junk value. -/
noncomputable def GammaZ (B A : CSSCode) {kA kB : ℕ}
    (LZA : Matrix (Fin kA) (Fin A.n) (ZMod 2)) (LZB : Matrix (Fin kB) (Fin B.n) (ZMod 2))
    (γ1 : Matrix (Fin A.n) (Fin B.n) (ZMod 2)) : Matrix (Fin kA) (Fin kB) (ZMod 2) := by
  classical
  exact
    if h : ∃ (G : Matrix (Fin kA) (Fin kB) (ZMod 2)) (β : Matrix (Fin A.rZ) (Fin kB) (ZMod 2)),
        γ1 * LZBᵀ = A.HZᵀ * β + LZAᵀ * G then h.choose else 0

/-- The induced logical X-action `Γ_X(γ₁) ∈ 𝔽₂^{k_B × k_A}` (Eq. (33), p. 9): the matrix with
`γ₁ᵀ (L_X^A)ᵀ = (∂₁^B)ᵀ β_X + (L_X^B)ᵀ Γ_X(γ₁)` for some `β_X ∈ 𝔽₂^{r_X^B × k_A}`
(`∂₁^B = H_X^B`). When `γ₁ ∈ Hom₁(B, A)` and the rows of `L_X^A`, `L_X^B` represent bases of `H¹`,
such a matrix exists and is unique, and this is it; otherwise the value `0` is a junk value. -/
noncomputable def GammaX (B A : CSSCode) {kA kB : ℕ}
    (LXA : Matrix (Fin kA) (Fin A.n) (ZMod 2)) (LXB : Matrix (Fin kB) (Fin B.n) (ZMod 2))
    (γ1 : Matrix (Fin A.n) (Fin B.n) (ZMod 2)) : Matrix (Fin kB) (Fin kA) (ZMod 2) := by
  classical
  exact
    if h : ∃ (G : Matrix (Fin kB) (Fin kA) (ZMod 2)) (β : Matrix (Fin B.rX) (Fin kA) (ZMod 2)),
        γ1ᵀ * LXAᵀ = B.HXᵀ * β + LXBᵀ * G then h.choose else 0

/-- The logical action map `Γ(γ₁) := (Γ_Z(γ₁), Γ_X(γ₁))` (Eq. (40), p. 10). -/
noncomputable def logicalAction (B A : CSSCode) {kA kB : ℕ}
    (LZA LXA : Matrix (Fin kA) (Fin A.n) (ZMod 2)) (LZB LXB : Matrix (Fin kB) (Fin B.n) (ZMod 2))
    (γ1 : Matrix (Fin A.n) (Fin B.n) (ZMod 2)) :
    Matrix (Fin kA) (Fin kB) (ZMod 2) × Matrix (Fin kB) (Fin kA) (ZMod 2) :=
  (GammaZ B A LZA LZB γ1, GammaX B A LXA LXB γ1)

/-- The logically targeted family `Hom₁(B, A)|_(𝒯, b) := {γ₁ ∈ Hom₁(B, A) | 𝒯(Γ_Z(γ₁), Γ_X(γ₁)) = b}`
(Eq. (42), p. 10), for a linear `𝒯 : 𝔽₂^{k_A × k_B} ⊕ 𝔽₂^{k_B × k_A} → 𝔽₂^t` (Eq. (41)) and
`b ∈ 𝔽₂^t`. -/
noncomputable def targetedFamily (B A : CSSCode) {kA kB t : ℕ}
    (LZA LXA : Matrix (Fin kA) (Fin A.n) (ZMod 2)) (LZB LXB : Matrix (Fin kB) (Fin B.n) (ZMod 2))
    (T : (Matrix (Fin kA) (Fin kB) (ZMod 2) × Matrix (Fin kB) (Fin kA) (ZMod 2)) →ₗ[ZMod 2]
      (Fin t → ZMod 2))
    (b : Fin t → ZMod 2) : Set (Matrix (Fin A.n) (Fin B.n) (ZMod 2)) :=
  {γ1 | γ1 ∈ Hom1 B A ∧ T (logicalAction B A LZA LXA LZB LXB γ1) = b}

/-- The logical CZ matrix `Γ_AB(ζ₁) := L_X^A ζ₁ (L_X^B)ᵀ ∈ 𝔽₂^{k_A × k_B}` (Eq. (89), p. 32). -/
def GammaAB {nA nB kA kB : ℕ} (LXA : Matrix (Fin kA) (Fin nA) (ZMod 2))
    (LXB : Matrix (Fin kB) (Fin nB) (ZMod 2)) (ζ1 : Matrix (Fin nA) (Fin nB) (ZMod 2)) :
    Matrix (Fin kA) (Fin kB) (ZMod 2) :=
  LXA * ζ1 * LXBᵀ

/-- The logically targeted diagonal family
`Diag₁(B, A)|_(𝒯_CZ, b) := {ζ₁ ∈ Diag₁(B, A) | 𝒯_CZ(Γ_AB(ζ₁)) = b}` (Eq. (92), p. 32), for a linear
`𝒯_CZ : 𝔽₂^{k_A × k_B} → 𝔽₂^t` (Eq. (91)) and `b ∈ 𝔽₂^t`. -/
def targetedDiagFamily (B A : CSSCode) {kA kB t : ℕ}
    (LXA : Matrix (Fin kA) (Fin A.n) (ZMod 2)) (LXB : Matrix (Fin kB) (Fin B.n) (ZMod 2))
    (TCZ : Matrix (Fin kA) (Fin kB) (ZMod 2) →ₗ[ZMod 2] (Fin t → ZMod 2))
    (b : Fin t → ZMod 2) : Set (Matrix (Fin A.n) (Fin B.n) (ZMod 2)) :=
  {ζ1 | ζ1 ∈ Diag1 B A ∧ TCZ (GammaAB LXA LXB ζ1) = b}

end ChainMapGadgets


