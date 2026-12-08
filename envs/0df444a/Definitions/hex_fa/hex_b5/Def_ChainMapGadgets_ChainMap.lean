-- Prove2me | Definitions.hex_fa.hex_b5.Def_ChainMapGadgets_ChainMap
-- name    : ChainMapGadgets_ChainMap
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T03:25:24.793423+00:00
-- url     : https://prove2.me/theorems/fab526c4-e899-589a-9357-72f6afa592a5
-- title:
--   Chain maps $\mathrm{Hom}_{\mathrm{Ch}}(B,A)$, $\mathrm{Hom}_1(B,A)$, diagonal chain maps $\mathrm{Diag}_{\mathrm{Ch}}(B,A)$, $\mathrm{Diag}_1(B,A)$
-- statement:
--   For CSS codes $A$, $B$, $\mathrm{Hom}_{\mathrm{Ch}}(B,A)$ is the $\mathbb F_2$-subspace of $\mathbb F_2^{r_Z^A\times r_Z^B}\oplus\mathbb F_2^{n_A\times n_B}\oplus\mathbb F_2^{r_X^A\times r_X^B}$ of triples $(\gamma_2,\gamma_1,\gamma_0)$ with
--   $$(H_Z^A)^{\mathsf T}\gamma_2=\gamma_1(H_Z^B)^{\mathsf T},\qquad H_X^A\gamma_1=\gamma_0H_X^B\qquad(6),$$
--   i.e. $\partial_2^A\gamma_2=\gamma_1\partial_2^B$ and $\partial_1^A\gamma_1=\gamma_0\partial_1^B$: the chain maps $B_\bullet\to A_\bullet$. $\mathrm{Hom}_1(B,A)=\{\gamma_1\mid\exists\gamma_2,\gamma_0,\ (\gamma_2,\gamma_1,\gamma_0)\in\mathrm{Hom}_{\mathrm{Ch}}(B,A)\}$ (Eq. (8)), the image under the projection to the middle component.
--
--   Diagonal chain maps: $\mathrm{Diag}_{\mathrm{Ch}}(B,A):=\mathrm{Hom}_{\mathrm{Ch}}(B^\vee,A)$ (Definition B.1), triples $(\zeta_2,\zeta_1,\zeta_0)$ with $\zeta_2\in\mathbb F_2^{r_Z^A\times r_X^B}$, $\zeta_1\in\mathbb F_2^{n_A\times n_B}$, $\zeta_0\in\mathbb F_2^{r_X^A\times r_Z^B}$ and $(H_Z^A)^{\mathsf T}\zeta_2=\zeta_1(H_X^B)^{\mathsf T}$, $H_X^A\zeta_1=\zeta_0H_Z^B$ (Eq. (80)); $\mathrm{Diag}_1(B,A)=\mathrm{Hom}_1(B^\vee,A)$ (Eq. (79)).
-- source:
--   Benhemou and Berthusen, Automated logical Clifford gadgets for heterogeneous architectures via chain maps, arXiv:2607.02482v1, Section 2.2, Eqs. (3)-(8), p. 4-5; Definition B.1, Eqs. (76)-(80), p. 31

import Mathlib
import Definitions.hex_14.hex_dc.Def_ChainMapGadgets_CSSCode

set_option autoImplicit false

open Matrix

namespace ChainMapGadgets

/-- The space `Hom_Ch(B, A)` of chain maps `γ = (γ₂, γ₁, γ₀) : B• → A•` between two CSS codes
(arXiv:2607.02482v1, Section 2.2, Eqs. (3)-(6) and p. 5): the `𝔽₂`-submodule of
`𝔽₂^{r_Z^A × r_Z^B} ⊕ 𝔽₂^{n_A × n_B} ⊕ 𝔽₂^{r_X^A × r_X^B}` of triples satisfying
`(H_Z^A)ᵀ γ₂ = γ₁ (H_Z^B)ᵀ` and `H_X^A γ₁ = γ₀ H_X^B` (Eq. (6)), i.e. `∂₂^A γ₂ = γ₁ ∂₂^B` and
`∂₁^A γ₁ = γ₀ ∂₁^B` (Eq. (4)). -/
def HomCh (B A : CSSCode) :
    Submodule (ZMod 2)
      (Matrix (Fin A.rZ) (Fin B.rZ) (ZMod 2) × Matrix (Fin A.n) (Fin B.n) (ZMod 2) ×
        Matrix (Fin A.rX) (Fin B.rX) (ZMod 2)) where
  carrier := {γ | A.HZᵀ * γ.1 = γ.2.1 * B.HZᵀ ∧ A.HX * γ.2.1 = γ.2.2 * B.HX}
  add_mem' := by
    rintro ⟨a2, a1, a0⟩ ⟨b2, b1, b0⟩ ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨?_, ?_⟩
    · simp only [Prod.fst_add, Prod.snd_add] at *
      rw [Matrix.mul_add, Matrix.add_mul, ha, hb]
    · simp only [Prod.fst_add, Prod.snd_add] at *
      rw [Matrix.mul_add, Matrix.add_mul, ha', hb']
  zero_mem' := by
    refine ⟨?_, ?_⟩ <;> simp
  smul_mem' := by
    rintro c ⟨a2, a1, a0⟩ ⟨ha, ha'⟩
    refine ⟨?_, ?_⟩
    · simp only [Prod.smul_fst, Prod.smul_snd] at *
      rw [Matrix.mul_smul, Matrix.smul_mul, ha]
    · simp only [Prod.smul_fst, Prod.smul_snd] at *
      rw [Matrix.mul_smul, Matrix.smul_mul, ha']

/-- The degree-1 hom-space `Hom₁(B, A)` (Eq. (8), p. 5): the middle components `γ₁` of chain
maps, i.e. the image of `Hom_Ch(B, A)` under the projection `(γ₂, γ₁, γ₀) ↦ γ₁`;
`γ₁ ∈ Hom₁(B, A)` iff `∃ γ₂ γ₀, (γ₂, γ₁, γ₀) ∈ Hom_Ch(B, A)`. -/
def Hom1 (B A : CSSCode) : Submodule (ZMod 2) (Matrix (Fin A.n) (Fin B.n) (ZMod 2)) :=
  (HomCh B A).map
    ((LinearMap.fst (ZMod 2) (Matrix (Fin A.n) (Fin B.n) (ZMod 2))
        (Matrix (Fin A.rX) (Fin B.rX) (ZMod 2))).comp
      (LinearMap.snd (ZMod 2) (Matrix (Fin A.rZ) (Fin B.rZ) (ZMod 2))
        (Matrix (Fin A.n) (Fin B.n) (ZMod 2) × Matrix (Fin A.rX) (Fin B.rX) (ZMod 2))))

/-- Diagonal chain maps `Diag_Ch(B, A) := Hom_Ch(B^∨, A)` (Definition B.1, Eq. (76), p. 31),
with `B^∨` the dual-reversed complex (Eq. (75)). An element is `(ζ₂, ζ₁, ζ₀)` with
`ζ₂ ∈ 𝔽₂^{r_Z^A × r_X^B}`, `ζ₁ ∈ 𝔽₂^{n_A × n_B}`, `ζ₀ ∈ 𝔽₂^{r_X^A × r_Z^B}` (Eq. (77)) satisfying
`(H_Z^A)ᵀ ζ₂ = ζ₁ (H_X^B)ᵀ` and `H_X^A ζ₁ = ζ₀ H_Z^B` (Eq. (80)). -/
def DiagCh (B A : CSSCode) :
    Submodule (ZMod 2)
      (Matrix (Fin A.rZ) (Fin B.rX) (ZMod 2) × Matrix (Fin A.n) (Fin B.n) (ZMod 2) ×
        Matrix (Fin A.rX) (Fin B.rZ) (ZMod 2)) :=
  HomCh B.dual A

/-- `Diag₁(B, A)` (Eq. (79), p. 31): the middle components `ζ₁ ∈ 𝔽₂^{n_A × n_B}` of diagonal chain
maps, i.e. `Hom₁(B^∨, A)`. -/
def Diag1 (B A : CSSCode) : Submodule (ZMod 2) (Matrix (Fin A.n) (Fin B.n) (ZMod 2)) :=
  Hom1 B.dual A

end ChainMapGadgets


