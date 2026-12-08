-- Prove2me | Definitions.hex_2d.hex_5e.Def_RennerSymIndep_Twirl
-- name    : RennerSymIndep_Twirl
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:38:28.558486+00:00
-- url     : https://prove2.me/theorems/2d5e53cd-4a89-56a0-8815-61042f0c86d8
-- title:
--   Tensor powers $U^{\otimes n}$ and the normalised Haar measure on $\mathcal U(\mathcal H)$
-- statement:
--   Let $\mathcal H=\mathbb C^I$ and $\mathcal U(\mathcal H)$ the group of unitary $I\times I$ matrices.
--
--   - $U^{\otimes n}$ acts on $\mathcal H^{\otimes n}$ by $U^{\otimes n}(\varphi_1\otimes\cdots\otimes\varphi_n)=U\varphi_1\otimes\cdots\otimes U\varphi_n$, i.e. it is the matrix $(x,y)\mapsto\prod_iU(x_i,y_i)$.
--   - A measure $\mu$ on $\mathcal U(\mathcal H)$ is the **normalised Haar measure** when it is a left-invariant probability measure; the theorems equip $\mathcal U(\mathcal H)$ with a Borel $\sigma$-algebra.
--
--   **Formalization Note** On the compact metrizable group $\mathcal U(\mathcal H)$ every finite Borel measure is regular, so the left-invariant Borel probability measure is unique: it is the paper's $dU$ (Lemma 4, p. 6).
-- source:
--   R. Renner, Symmetry implies independence, arXiv:quant-ph/0703069v1, Lemma 4, p. 6; Appendix B, p. 7

import Mathlib

set_option autoImplicit false

open scoped Matrix ComplexOrder
open MeasureTheory

/-!
# Tensor powers `U^{⊗n}` and the normalised Haar measure on `U(H)`

Objects of Lemma 4 of *Symmetry implies independence* (R. Renner, arXiv:quant-ph/0703069v1,
p. 6). `H = ℂ^I`, `U(H) = Matrix.unitaryGroup I ℂ` (the unitary `I × I` matrices, with the
subspace topology of the matrices).

* `tensorPow U n = U^{⊗n}` on `H^{⊗n} = EuclideanSpace ℂ (Fin n → I)`:
  `U^{⊗n}(φ₁ ⊗ ⋯ ⊗ φₙ) = Uφ₁ ⊗ ⋯ ⊗ Uφₙ`, i.e. the matrix `(x, y) ↦ ∏ᵢ U(xᵢ, yᵢ)`.
* `IsNormalizedHaar μ`: `μ` is a left-invariant probability measure on `U(H)` (with a Borel
  σ-algebra, which the theorems require through `BorelSpace`). On the compact metrizable group
  `U(H)` this is the normalised Haar measure `dU` (the unique left-invariant Borel probability
  measure).
-/

noncomputable section

namespace RennerSymIndep

/-- The tensor power `U^{⊗n}` of a matrix `U` on `ℂ^I`, acting on
`H^{⊗n} = EuclideanSpace ℂ (Fin n → I)`: entry `(x, y)` is `∏ᵢ U(xᵢ, yᵢ)`. -/
def tensorPow {I : Type*} (U : Matrix I I ℂ) (n : ℕ) : Matrix (Fin n → I) (Fin n → I) ℂ :=
  fun x y => ∏ i, U (x i) (y i)

/-- The normalised Haar measure on the unitary group `U(H)`, `H = ℂ^I`: a left-invariant
probability measure (`μ(univ) = 1` and `μ (V • E) = μ E`). -/
def IsNormalizedHaar {I : Type*} [Fintype I] [DecidableEq I]
    [MeasurableSpace (Matrix.unitaryGroup I ℂ)] (μ : Measure (Matrix.unitaryGroup I ℂ)) : Prop :=
  IsProbabilityMeasure μ ∧ μ.IsMulLeftInvariant

end RennerSymIndep


