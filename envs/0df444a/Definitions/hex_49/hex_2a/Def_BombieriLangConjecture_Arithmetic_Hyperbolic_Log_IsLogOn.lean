-- Prove2me | Definitions.hex_49.hex_2a.Def_BombieriLangConjecture_Arithmetic_Hyperbolic_Log_IsLogOn
-- name    : BombieriLangConjecture_Arithmetic_Hyperbolic_Log_IsLogOn
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:42:55.295161+00:00
-- url     : https://prove2.me/theorems/492a6369-0201-5fd5-b052-8dd90d37eb46
-- title:
--   Logarithmic form regular on a valuation ring
-- statement:
--   A predicate saying a pluriform is a finite combination of wedge products of differentials of units-like elements, with coefficients in a valuation ring, compatible with the boundary condition.
-- source:
--   alpo.ge/statements_only, BombieriLangConjecture.lean:196

import Mathlib
import Definitions.hex_47.hex_6b.Def_BombieriLangConjecture_Arithmetic_Hyperbolic_Log_OffBoundary
import Definitions.hex_96.hex_95.Def_Common_Arithmetic_VojtaInequality_SchemeSetting_PluriForm

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace BombieriLangConjecture
noncomputable section
open MvPolynomial Filter CategoryTheory AlgebraicGeometry
namespace Arithmetic.Hyperbolic.Log
variable {k K : Type} [Field k] [Field K] [Algebra k K] {n N s : ℕ}

def IsLogOn (g : Fin s → MvPolynomial (Fin N) k) (d : ℕ) (x : Fin N → K) (O : ValuationSubring K) {p m : ℕ}
    (ω : Common.Arithmetic.VojtaInequality.SchemeSetting.PluriForm k K p m) : Prop := ∃ (t : ℕ) (c : Fin t → K) (z : Fin t → Fin m → Fin p → K), (∀ a, c a ∈ O) ∧
  (∀ a e i, z a e i ≠ 0 ∧ (OffBoundary g d x O → O.valuation (z a e i) = 1)) ∧
    ω = ∑ a, (c a / ∏ e, ∏ i, z a e i) • (PiTensorProduct.tprod K fun e => Common.Arithmetic.VojtaInequality.SchemeSetting.wedgeD k p (z a e) : Common.Arithmetic.VojtaInequality.SchemeSetting.PluriForm k K p m)


