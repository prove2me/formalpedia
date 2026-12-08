-- Prove2me | Definitions.hex_e1.hex_74.Def_BipartiteQS_Horn_Basic
-- name    : BipartiteQS_Horn_Basic
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T14:23:28.234253+00:00
-- url     : https://prove2.me/theorems/e1748569-6249-58a8-a4a9-b837ca3ed3e5
-- title:
--   The Littlewood–Richardson coefficient $c^\lambda_{\mu\nu}$ (as the multiplicity of $V_\mu\otimes V_\nu$ in $V_\lambda\downarrow_{S_{k_1}\times S_{k_2}}$) and the spectrum of a Hermitian operator
-- statement:
--   Definitions for Christandl, The Structure of Bipartite Quantum States (arXiv:quant-ph/0604183v1), §2.2.3 and §2.3.5.
--
--   - `BipartiteQS.Semigroup.youngEmb k₁ k₂` (imported from the shared module `BipartiteQS.Semigroup.Coefficients`, not redefined here): the embedding of $S_{k_1}\times S_{k_2}$ into $S_{k_1+k_2}$, with $S_{k_1}$ permuting $\{0,\dots,k_1-1\}$ and $S_{k_2}$ permuting $\{k_1,\dots,k_1+k_2-1\}$.
--   - `lrHom µ ν λ`: the space $\hom_{S_{k_1}\times S_{k_2}}(V_\lambda\downarrow, V_\mu\otimes V_\nu)$ of linear maps from the Specht module $V_\lambda$ of $S_{k_1+k_2}$ to $V_\mu\otimes V_\nu$ that intertwine the restricted action of $S_{k_1}\times S_{k_2}$ with $(\sigma,\tau)\mapsto V_\mu(\sigma)\otimes V_\nu(\tau)$.
--   - `lrCoeff µ ν λ`: the Littlewood–Richardson coefficient $c^\lambda_{\mu\nu}$ for Young frames $\mu\vdash(k_1,d)$, $\nu\vdash(k_2,d)$, $\lambda\vdash(k_1+k_2,d)$, the multiplicity of $V_\mu\otimes V_\nu$ in $V_\lambda\downarrow^{S_{k_1+k_2}}_{S_{k_1}\times S_{k_2}}$ (eq. (2.11)), computed as the dimension of `lrHom µ ν λ` (Schur's lemma). The thesis derives (2.11) from its first definition (2.10), the multiplicity of $U_\lambda$ in $U_\mu\otimes U_\nu$ for $U(d)$.
--   - `IsHermSpectrumOf A r`: $r\in\mathbb R^d$ is nonincreasing and $A=U\,\mathrm{diag}(r)\,U^\dagger$ for a unitary $U$; that is, $A$ is Hermitian and $\operatorname{Spec}A=r$ (eigenvalues with multiplicity, in nonincreasing order), as in Horn's problem (Problem 3).
-- source:
--   Christandl, The Structure of Bipartite Quantum States (2006), arXiv:quant-ph/0604183v1, (2.10)–(2.11), pp. 37–38; Problem 3, p. 39

import Mathlib
import Definitions.hex_ef.hex_da.Def_KWSpectrum_Estimator_Model
import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information
import Definitions.hex_86.hex_cb.Def_BipartiteQS_Semigroup_Coefficients

set_option autoImplicit false

/-!
# The Littlewood–Richardson coefficient `c^λ_{µν}` and spectra of Hermitian operators

Christandl, *The Structure of Bipartite Quantum States* (PhD thesis, 2006),
arXiv:quant-ph/0604183v1, §2.2.3, (2.10)–(2.15), pp. 37–38 (Littlewood–Richardson
coefficients); Problem 3 (Horn's problem), p. 39; §2.3.5, pp. 62–70.

Conventions.
* Young frames `λ ⊢ (k, d)` (`k` boxes, at most `d` rows) are the published
  `QAlgorithms.Schur.Partition d k`; the row lengths `λ_1 ≥ … ≥ λ_d` (zero-padded) are
  `λ.val.rowLen i`, `i : Fin d` (row `0` in Lean is the thesis's row `1`). The normalised frame
  `λ̄ = λ / |λ| ∈ ℝ^d` is the published `KWSpectrum.Estimator.youngFrac`.
* The Specht module `V_λ` of `S_k` is the published `QAlgorithms.Schur.spechtSpace λ` (the left
  ideal of the Young symmetriser in the regular representation) with the action
  `QAlgorithms.Schur.spechtRepresentation λ`.
* `S_{k₁} × S_{k₂} ⊂ S_{k₁+k₂}` is embedded as the permutations preserving `{0, …, k₁-1}` and
  `{k₁, …, k₁+k₂-1}` (`youngEmb`).
* The **Littlewood–Richardson coefficient** `c^λ_{µν}` for `µ ⊢ (k₁, d)`, `ν ⊢ (k₂, d)`,
  `λ ⊢ (k₁ + k₂, d)` is the multiplicity of `V_µ ⊗ V_ν` in `V_λ ↓^{S_{k₁+k₂}}_{S_{k₁} × S_{k₂}}`
  (2.11), p. 38, computed as `dim hom_{S_{k₁}×S_{k₂}}(V_λ↓, V_µ ⊗ V_ν)` (Schur's lemma, Theorem
  2.6). The thesis shows in (2.12)–(2.14) that (2.11) agrees with its first definition (2.10), the
  multiplicity of `U_λ` in `U_µ ⊗ U_ν` for `U(d)`.
* `Spec A` of a Hermitian operator on `ℂ^d` is the vector of its eigenvalues, with multiplicity,
  in nonincreasing order (`IsHermSpectrumOf`); for density operators the published
  `KWSpectrum.Estimator.IsSpectrumOf` is used (it adds that the vector is a probability vector).
-/

namespace BipartiteQS.Horn

open scoped TensorProduct
open QAlgorithms QAlgorithms.Schur

noncomputable section

/-- The space `hom_{S_{k₁}×S_{k₂}}(V_λ↓, V_µ ⊗ V_ν)` of linear maps from the Specht module `V_λ`
of `S_{k₁+k₂}`, restricted to `S_{k₁} × S_{k₂}`, to the outer tensor product `V_µ ⊗ V_ν`
(`(σ, τ) ↦ V_µ(σ) ⊗ V_ν(τ)`) that commute with the action of `S_{k₁} × S_{k₂}`. -/
def lrHom {d k₁ k₂ : ℕ} (mu : Partition d k₁) (nu : Partition d k₂)
    (la : Partition d (k₁ + k₂)) :
    Submodule ℂ (spechtSpace la →ₗ[ℂ] spechtSpace mu ⊗[ℂ] spechtSpace nu) where
  carrier := {T | ∀ g : Equiv.Perm (Fin k₁) × Equiv.Perm (Fin k₂),
    T ∘ₗ spechtRepresentation la (BipartiteQS.Semigroup.youngEmb k₁ k₂ g) =
      TensorProduct.map (spechtRepresentation mu g.1) (spechtRepresentation nu g.2) ∘ₗ T}
  zero_mem' := by
    intro g
    simp
  add_mem' := by
    intro S T hS hT g
    simp only [Set.mem_ofPred_eq] at hS hT
    rw [LinearMap.add_comp, LinearMap.comp_add, hS g, hT g]
  smul_mem' := by
    intro c T hT g
    simp only [Set.mem_ofPred_eq] at hT
    rw [LinearMap.smul_comp, LinearMap.comp_smul, hT g]

/-- The **Littlewood–Richardson coefficient** `c^λ_{µν}` ((2.10)–(2.11), pp. 37–38) for
`µ ⊢ (k₁, d)`, `ν ⊢ (k₂, d)`, `λ ⊢ (k₁ + k₂, d)`: the multiplicity of `V_µ ⊗ V_ν` in
`V_λ ↓^{S_{k₁+k₂}}_{S_{k₁}×S_{k₂}}`, computed as `dim hom_{S_{k₁}×S_{k₂}}(V_λ↓, V_µ ⊗ V_ν)`. -/
def lrCoeff {d k₁ k₂ : ℕ} (mu : Partition d k₁) (nu : Partition d k₂)
    (la : Partition d (k₁ + k₂)) : ℕ :=
  Module.finrank ℂ (lrHom mu nu la)

/-- `Spec A = r` for an operator `A` on `ℂ^d` (Problem 3, p. 39): `r` is nonincreasing and
`A = U diag(r) U†` for a unitary `U`, i.e. `A` is Hermitian and `r` lists its eigenvalues with
multiplicity in nonincreasing order. -/
def IsHermSpectrumOf {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (r : Fin d → ℝ) : Prop :=
  Antitone r ∧ ∃ U ∈ Matrix.unitaryGroup (Fin d) ℂ,
    A = U * Matrix.diagonal (fun j => (r j : ℂ)) * star U

/-! ### Sanity checks -/

example : BipartiteQS.Semigroup.youngEmb 0 0 1 = 1 := map_one _

example {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (r : Fin d → ℝ) (h : IsHermSpectrumOf A r) :
    Antitone r := h.1

end

end BipartiteQS.Horn


