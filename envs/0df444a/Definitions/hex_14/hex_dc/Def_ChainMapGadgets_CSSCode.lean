-- Prove2me | Definitions.hex_14.hex_dc.Def_ChainMapGadgets_CSSCode
-- name    : ChainMapGadgets_CSSCode
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T02:55:28.873875+00:00
-- url     : https://prove2.me/theorems/14dc58c2-08a9-58ed-92d2-bd5dc31e49d9
-- title:
--   CSS codes as $\mathbb F_2$ chain complexes, (co)cycles, (co)boundaries, $H_1$, $H^1$ and the dual-reversed complex
-- statement:
--   A **CSS code** $Q$ is given by sizes $n$ (data qubits), $r_X$ (X-checks), $r_Z$ (Z-checks), all natural numbers (zero allowed), and binary parity-check matrices $H_X\in\mathbb F_2^{r_X\times n}$, $H_Z\in\mathbb F_2^{r_Z\times n}$ with $H_XH_Z^{\mathsf T}=0$. It is the chain complex $C_2=\mathbb F_2^{r_Z}\xrightarrow{\partial_2=H_Z^{\mathsf T}}C_1=\mathbb F_2^{n}\xrightarrow{\partial_1=H_X}C_0=\mathbb F_2^{r_X}$ with $\partial_1\partial_2=0$.
--
--   Inside $C_1$: the **cycles** $Z_1=\ker\partial_1=\ker H_X$, the **boundaries** $B_1=\operatorname{im}\partial_2=\operatorname{im}H_Z^{\mathsf T}$, the **cocycles** $\ker\partial_2^{\mathsf T}=\ker H_Z$ and the **coboundaries** $\operatorname{im}\partial_1^{\mathsf T}=\operatorname{im}H_X^{\mathsf T}$. The homology is $H_1(Q)=\ker\partial_1/\operatorname{im}\partial_2$ (Eq. (2)) and the cohomology $H^1(Q)=\ker\partial_2^{\mathsf T}/\operatorname{im}\partial_1^{\mathsf T}$ (Eq. (83)), both as quotient vector spaces.
--
--   The **dual-reversed complex** $Q^\vee:(C_0)^*\xrightarrow{\partial_1^{\mathsf T}}(C_1)^*\xrightarrow{\partial_2^{\mathsf T}}(C_2)^*$ (Eq. (75)) is, through the computational bases, again a CSS code: $n$ qubits, $r_Z$ X-checks with matrix $H_Z$ and $r_X$ Z-checks with matrix $H_X$.
-- source:
--   Benhemou and Berthusen, Automated logical Clifford gadgets for heterogeneous architectures via chain maps, arXiv:2607.02482v1, Section 2.1, Eqs. (1)-(2), p. 3-4; Appendix B.1, Eqs. (75), (83), p. 31

import Mathlib

set_option autoImplicit false

open Matrix

namespace ChainMapGadgets

/-- A CSS code as a length-3 chain complex over `𝔽₂` (arXiv:2607.02482v1, Section 2.1,
Eqs. (1)-(2), pp. 3-4): `C₂ = 𝔽₂^{r_Z} --∂₂ = H_Zᵀ--> C₁ = 𝔽₂^n --∂₁ = H_X--> C₀ = 𝔽₂^{r_X}`
with `∂₁ ∂₂ = H_X H_Zᵀ = 0`. Here `rX`, `rZ` are the numbers of X- and Z-checks (rows of
`HX`, `HZ`); all sizes may be zero. -/
structure CSSCode where
  /-- number of data qubits, `dim C₁` -/
  n : ℕ
  /-- number of X-checks, `dim C₀` -/
  rX : ℕ
  /-- number of Z-checks, `dim C₂` -/
  rZ : ℕ
  /-- X parity-check matrix, `∂₁ = H_X` -/
  HX : Matrix (Fin rX) (Fin n) (ZMod 2)
  /-- Z parity-check matrix, `∂₂ = H_Zᵀ` -/
  HZ : Matrix (Fin rZ) (Fin n) (ZMod 2)
  /-- CSS orthogonality `H_X H_Zᵀ = 0`, i.e. `∂₁ ∂₂ = 0` -/
  orth : HX * HZᵀ = 0

namespace CSSCode

variable (Q : CSSCode)

/-- Cycles `Z₁ = ker ∂₁ = ker H_X ⊆ C₁`. -/
def cycles : Submodule (ZMod 2) (Fin Q.n → ZMod 2) :=
  LinearMap.ker (Matrix.mulVecLin Q.HX)

/-- Boundaries `B₁ = im ∂₂ = im H_Zᵀ ⊆ C₁`. -/
def boundaries : Submodule (ZMod 2) (Fin Q.n → ZMod 2) :=
  LinearMap.range (Matrix.mulVecLin Q.HZᵀ)

/-- Cocycles `ker ∂₂ᵀ = ker H_Z ⊆ C₁` (Appendix B.1, Eq. (83)). -/
def cocycles : Submodule (ZMod 2) (Fin Q.n → ZMod 2) :=
  LinearMap.ker (Matrix.mulVecLin Q.HZ)

/-- Coboundaries `im ∂₁ᵀ = im H_Xᵀ ⊆ C₁` (Appendix B.1, Eq. (83)). -/
def coboundaries : Submodule (ZMod 2) (Fin Q.n → ZMod 2) :=
  LinearMap.range (Matrix.mulVecLin Q.HXᵀ)

/-- Homology `H₁ = ker ∂₁ / im ∂₂` (Eq. (2)), as the quotient of the cycles by the boundaries
(pulled back into the cycles). -/
abbrev H1 : Type :=
  Q.cycles ⧸ (Q.boundaries.comap Q.cycles.subtype)

/-- Cohomology `H¹ = ker ∂₂ᵀ / im ∂₁ᵀ` (Eq. (83)). -/
abbrev H1co : Type :=
  Q.cocycles ⧸ (Q.coboundaries.comap Q.cocycles.subtype)

/-- The dual-reversed complex `B^∨ : (C₀)* --∂₁ᵀ--> (C₁)* --∂₂ᵀ--> (C₂)*` (Eq. (75)), written as a
CSS code through the computational bases: its `∂₂` is `H_Xᵀ` and its `∂₁` is `H_Z`, so its
Z-check matrix is `H_X` and its X-check matrix is `H_Z`. -/
def dual : CSSCode where
  n := Q.n
  rX := Q.rZ
  rZ := Q.rX
  HX := Q.HZ
  HZ := Q.HX
  orth := by
    have h : (Q.HX * Q.HZᵀ)ᵀ = (0 : Matrix (Fin Q.rX) (Fin Q.rZ) (ZMod 2))ᵀ := by rw [Q.orth]
    rwa [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] at h

end CSSCode

end ChainMapGadgets


