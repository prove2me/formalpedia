-- Prove2me | Definitions.hex_7c.hex_db.Def_QED_E003_TrinomialModel
-- name    : QED_E003_TrinomialModel
-- status  : Definition
-- author  : @nirsi_math
-- created : 2026-11-29T00:31:47.591247+00:00
-- url     : https://prove2.me/theorems/7cdbfe94-5c16-5f1f-924a-6522433ad564
-- title:
--   QED-E003 trinomial quotient normal form
-- statement:
--   `HasTrinomialModelWith F n α` records that the Keller map $F : \mathbb{C}^3 \to \mathbb{C}^3$ has a quotient cover in trinomial normal form of degree $n$. There are algebraically independent elements $P,Q$ in the base field $L = \mathbb{C}(F_1,F_2,F_3)$, and an element $T$ transcendental over the subfield $\mathbb{C}(P,Q)$ such that $L = \mathbb{C}(P,Q,T)$. The primitive element $\alpha$ of the source field $K = \mathbb{C}(x_1,x_2,x_3)$ over $L$ has minimal polynomial
--
--   $$X^n - PX + Q,$$
--
--   and $[K:L]=n$. Equivalently, the generic fibre of $F$ is the curve $\alpha^n - P\alpha + Q = 0$, and the third target coordinate contributes only a purely transcendental extension. This packages the normal form produced by the one-variable construction of the Jacobian-counterexample literature, separating the construction of the map from the computation of its monodromy.
-- source:
--   Normal form extracted from the general one-variable construction in algal/jacobianfun, RESEARCH.md, Sections 3 and 5 (https://raw.githubusercontent.com/algal/jacobianfun/main/RESEARCH.md), together with the QED-E003 statement file.

import Mathlib
import Definitions.hex_12.hex_61.Def_QED_E003

/-! QED-E003: a trinomial normal form for the quotient cover.

The construction behind `OpenProblems.QEDE003.claim` produces, for every
degree `n ≥ 3`, a Keller map whose quotient cover is the generic trinomial

`X ^ n - P * X + Q`

over the rational function field `ℂ(P,Q)`.  The base field of the map is a
purely transcendental extension of `ℂ(P,Q)` (adjoining the third target
coordinate), so the trinomial remains the minimal polynomial after that
extension.  The predicate below records exactly this normal form. -/

namespace OpenProblems.QEDE003
noncomputable section

/-- `F` has a trinomial quotient model of degree `n` with primitive element `α`:
there are algebraically independent `P,Q` generating a subfield `L₀` of the
base field, and a transcendental `T` with `baseField F = L₀(T)`, such that
`minpoly (baseField F) α = X ^ n - P * X + Q` and the extension has degree `n`. -/
def HasTrinomialModelWith (F : Fin 3 → Poly3) (n : ℕ) (α : K3) : Prop :=
  ∃ (P Q T : baseField F),
    Module.finrank (baseField F) K3 = n ∧
    (minpoly (baseField F) α).natDegree = n ∧
    (minpoly (baseField F) α) =
      Polynomial.X ^ n - Polynomial.C P * Polynomial.X + Polynomial.C Q ∧
    AlgebraicIndependent ℂ ![P, Q] ∧
    Transcendental (IntermediateField.adjoin ℂ (Set.range ![P, Q])) T ∧
    IntermediateField.adjoin ℂ (Set.range ![P, Q] ∪ {T}) = ⊤

end
end OpenProblems.QEDE003


