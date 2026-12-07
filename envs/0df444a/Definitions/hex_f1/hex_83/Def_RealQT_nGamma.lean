-- Prove2me | Definitions.hex_f1.hex_83.Def_RealQT_nGamma
-- name    : RealQT_nGamma
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:24:07.856485+00:00
-- url     : https://prove2.me/theorems/f1837d8f-628a-523e-bd84-8002feaa8b4f
-- title:
--   The $n$-fold standard mapping $\bar\Gamma^{(n)}$
-- statement:
--   For an $n$-partite complex matrix $A\in\bigotimes_{i=1}^n\mathbb C^{d_i\times d_i}$ ($d=\prod_i d_i$), the **$n$-fold standard mapping** (Definition A.5) is
--
--   $$
--   \bar\Gamma^{(n)}\{A\}\cong\bar I^{(n)}\otimes_K\operatorname{Re}(A)+\bar J^{(n)}\otimes_K\operatorname{Im}(A)\in\bigotimes_{i=1}^n\mathbb R^{2d_i\times 2d_i},
--   $$
--
--   where $\cong$ moves the $n$ phase-carrying $\mathbb R^2$ factors to the left. Two layouts are provided:
--
--   1. the **phase-left** layout $(\mathbb R^2)^{\otimes n}\otimes\mathbb C^{d}$-indexed matrix $\bar I^{(n)}\otimes\operatorname{Re}A+\bar J^{(n)}\otimes\operatorname{Im}A$;
--   2. the **party-wise** layout $\bigotimes_{i\in F}\mathbb R^{2d_i}$ for a finite ordered set of parties $F$, obtained from the first by the explicit reordering that sends the $k$-th phase factor to the $k$-th party; in this layout also $\bar I^{(|F|)}\otimes\mathbb 1_d$ is provided.
--
--   $\bar\Gamma^{(n)}$ is the multipartite embedding whose images compose by the R-product (Proposition A.10).
--
--   **Formalization Note** In the phase-left layout rows are indexed by $\{0,1\}^n\times\iota$ for any finite $\iota$ (the joint complex space). The party-wise layout indexes $\mathbb R^{2d_i}$ by $\{0,1\}\times\kappa_i$; by Corollary B.5 the order in which phase factors are assigned to parties does not affect $\bar I^{(n)},\bar J^{(n)}$.
-- source:
--   Hoffreumon & Woods, Quantum theory based on real numbers cannot be experimentally falsified, arXiv:2603.19208v1, S.I. A, Definition A.5 (eq. (24)), p. 26 (PDF p. 26)

import Mathlib
import Definitions.hex_fb.hex_a3.Def_RealQT_Ibar

open scoped Kronecker

namespace RealQT

/-!
# The n-fold standard mapping `Γ̄⁽ⁿ⁾` (Definition A.5) and its party-wise layout

T. Hoffreumon and M. P. Woods, *Quantum theory based on real numbers cannot be experimentally
falsified*, arXiv:2603.19208v1, Supplementary Information A, Definition A.5 (eq. (24)), p. 26.

`Γ̄⁽ⁿ⁾ : ⊗ᵢ ℂ^{dᵢ×dᵢ} → ⊗ᵢ ℝ^{2dᵢ×2dᵢ}`, `Γ̄⁽ⁿ⁾{A} ≅ Ī⁽ⁿ⁾ ⊗ Re A + J̄⁽ⁿ⁾ ⊗ Im A`, where `≅` moves
the `n` phase-carrying `ℝ²` factors to the left.

**Formalization Note.**
* `nGamma n A` is the right-hand side in the *phase-left* layout: rows and columns indexed by
  `(Fin n → Fin 2) × ι`, where `ι` indexes the complex space (`d = ∏ᵢ dᵢ = |ι|`).
* The *party-wise* layout `⊗ᵢ ℝ^{2dᵢ}` of the source is `∀ i : F, Fin 2 × κ i` for a finite
  linearly ordered set of parties `F` with local complex spaces `κ i`. `pwEquiv F κ` is the explicit
  reordering `(ℝ²)^{⊗|F|} ⊗ (⊗ᵢ ℂ^{dᵢ}) ≅ ⊗ᵢ (ℝ² ⊗ ℂ^{dᵢ})` that sends the `k`-th fold to the
  `k`-th party in increasing order, and `nGammaPW A` is `Γ̄⁽|F|⁾{A}` in that layout.
* `IbarPW F κ` is `Ī⁽|F|⁾ ⊗ 1_d` in the party-wise layout (`= nGammaPW 1`, eq. (25b)).
-/

/-- The n-fold standard mapping in the phase-left layout, `Ī⁽ⁿ⁾ ⊗ Re A + J̄⁽ⁿ⁾ ⊗ Im A`
(Definition A.5, eq. (24)). -/
noncomputable def nGamma (n : ℕ) {ι : Type*} (A : Matrix ι ι ℂ) :
    Matrix ((Fin n → Fin 2) × ι) ((Fin n → Fin 2) × ι) ℝ :=
  Ibar n ⊗ₖ A.map Complex.re + Jbar n ⊗ₖ A.map Complex.im

/-- Regrouping the fold coordinates with the parties: `(F → Fin 2) × (∀ i, κ i) ≃ ∀ i, Fin 2 × κ i`. -/
def phaseSplit (F : Type*) (κ : F → Type*) : (F → Fin 2) × (∀ i, κ i) ≃ ∀ i, Fin 2 × κ i where
  toFun p i := (p.1 i, p.2 i)
  invFun q := (fun i => (q i).1, fun i => (q i).2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The explicit reordering from the phase-left layout of `Γ̄⁽|F|⁾` to the party-wise layout
`⊗_{i ∈ F} ℝ^{2dᵢ}`; the `k`-th fold goes to the `k`-th party of `F` in increasing order. -/
noncomputable def pwEquiv (F : Type*) [Fintype F] [LinearOrder F] (κ : F → Type*) :
    (Fin (Fintype.card F) → Fin 2) × (∀ i, κ i) ≃ ∀ i, Fin 2 × κ i :=
  ((Equiv.arrowCongr (orderEnum F) (Equiv.refl (Fin 2))).prodCongr (Equiv.refl _)).trans
    (phaseSplit F κ)

/-- `Γ̄⁽|F|⁾{A}` in the party-wise layout `⊗_{i ∈ F} ℝ^{2dᵢ×2dᵢ}`. -/
noncomputable def nGammaPW {F : Type*} [Fintype F] [LinearOrder F] {κ : F → Type*}
    (A : Matrix (∀ i, κ i) (∀ i, κ i) ℂ) : Matrix (∀ i, Fin 2 × κ i) (∀ i, Fin 2 × κ i) ℝ :=
  Matrix.reindex (pwEquiv F κ) (pwEquiv F κ) (nGamma (Fintype.card F) A)

/-- `Ī⁽|F|⁾ ⊗ 1_d` in the party-wise layout. -/
noncomputable def IbarPW (F : Type*) [Fintype F] [LinearOrder F] (κ : F → Type*)
    [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] :
    Matrix (∀ i, Fin 2 × κ i) (∀ i, Fin 2 × κ i) ℝ :=
  Matrix.reindex (pwEquiv F κ) (pwEquiv F κ) (Ibar (Fintype.card F) ⊗ₖ (1 : Matrix (∀ i, κ i) (∀ i, κ i) ℝ))

end RealQT


