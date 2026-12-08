-- Prove2me | Definitions.hex_87.hex_29.Def_WernerNondistill_MapForm
-- name    : WernerNondistill_MapForm
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T08:38:13.921607+00:00
-- url     : https://prove2.me/theorems/87291c84-b374-5311-9474-b8f68b8200cf
-- title:
--   The maps $\Phi_{\alpha,d}(X)=\mathrm{Tr}(X)I_d+\alpha X$ and tensor powers $\Phi^{\otimes k}$ of linear maps on matrices
-- statement:
--   For real $\alpha$ and $d\in\mathbb N$, $\Phi_{\alpha,d}:M_d(\mathbb C)\to M_d(\mathbb C)$, $\Phi_{\alpha,d}(X)=\mathrm{Tr}(X)I_d+\alpha X$ (19); $\Phi_d=\Phi_{-1/2,d}$ (21). For a linear map $\Phi:M_\iota\to M_{\iota'}$, its $k$-fold tensor power $\Phi^{\otimes k}:M_{\iota^k}\to M_{\iota'^k}$ is the linear map with
--   $$\Phi^{\otimes k}(E_{a_1b_1}\otimes\cdots\otimes E_{a_kb_k})=\Phi(E_{a_1b_1})\otimes\cdots\otimes\Phi(E_{a_kb_k})$$
--   on product matrix units.
--
--   **Formalization Note.** $(\mathbb C^d)^{\otimes k}$ has basis `Fin k → Fin d`; $\Phi^{\otimes k}(X)=\sum_{a,b}X_{ab}\bigotimes_i\Phi(E_{a_ib_i})$, built as a sum of rank-one linear maps. The closed form $\sum_J\alpha^{k-|J|}\mathrm{Tr}_J(X)\otimes I$ is not used as a definition.
-- source:
--   Bharti, Gajjala, Haug, Two-copy nondistillability of Werner states: sharp partial-trace inequalities and finite-copy extensions, arXiv:2607.24479v1, Sec. 3.1, p. 5

import Mathlib

/-!
# The maps `Φ_{α,d}` and tensor powers of linear maps on matrices

Bharti, Gajjala, Haug, arXiv:2607.24479v1, Sec. 3.1, p. 5:

* "For `α ∈ ℝ`, define `Φ_{α,d} : M_d(ℂ) → M_d(ℂ)`, `Φ_{α,d}(X) = Tr(X) I_d + αX` (19)."
* "`Φ_d := Φ_{−1/2,d}`, `Φ_d(X) = Tr(X) I_d − ½X` (21)."
* `Φ^{⊗k}_{α,d}` is the `k`-fold tensor power of the linear map `Φ_{α,d}`.

**Encoding.** `M_d(ℂ)` is `Matrix (Fin d) (Fin d) ℂ`; `(ℂ^d)^{⊗k}` has basis `Fin k → Fin d`. The
tensor power `Φ^{⊗k}` of a linear map `Φ : M_ι → M_ι'` is the unique linear map with
`Φ^{⊗k}(E_{a_1 b_1} ⊗ ⋯ ⊗ E_{a_k b_k}) = Φ(E_{a_1 b_1}) ⊗ ⋯ ⊗ Φ(E_{a_k b_k})` on product matrix units;
it is written as `X ↦ ∑_{a,b} X_{ab} ⊗_i Φ(E_{a_i b_i})`. 2-positivity is the published
`EquivPosMaps.TwoPositive.KPositive 2` (positivity of `id_{M_2} ⊗ Φ` on all PSD inputs).
-/

open Matrix

namespace WernerNondistill

/-- `Φ_{α,d}(X) = Tr(X) I_d + αX` (Eq. (19)), a complex-linear map on `M_d(ℂ)`, for every real `α`. -/
def phiMap (α : ℝ) (d : ℕ) : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ where
  toFun X := X.trace • (1 : Matrix (Fin d) (Fin d) ℂ) + (α : ℂ) • X
  map_add' X Y := by
    simp only [Matrix.trace_add, add_smul, smul_add]
    abel
  map_smul' c X := by
    simp only [Matrix.trace_smul, smul_eq_mul, mul_smul, smul_add, RingHom.id_apply]
    rw [smul_comm (α : ℂ) c X]

/-- The `k`-fold tensor power `Φ^{⊗k}` of a linear map `Φ : M_ι(ℂ) → M_ι'(ℂ)`, acting on
`M_{ι^k}(ℂ)` (basis `Fin k → ι`): `Φ^{⊗k}(X) = ∑_{a,b} X_{ab} ⊗_{i} Φ(E_{a_i b_i})`, i.e. the linear
extension of `Φ^{⊗k}(⊗_i E_{a_i b_i}) = ⊗_i Φ(E_{a_i b_i})`. -/
noncomputable def tensorPowMap {ι ι' : Type*} [Fintype ι] [DecidableEq ι]
    (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι' ι' ℂ) (k : ℕ) :
    Matrix (Fin k → ι) (Fin k → ι) ℂ →ₗ[ℂ] Matrix (Fin k → ι') (Fin k → ι') ℂ :=
  ∑ a : Fin k → ι, ∑ b : Fin k → ι,
    (Matrix.entryLinearMap ℂ ℂ a b).smulRight
      (Matrix.of fun x y => ∏ i, Φ (Matrix.single (a i) (b i) 1) (x i) (y i))

end WernerNondistill


