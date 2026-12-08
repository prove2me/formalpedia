-- Prove2me | Definitions.hex_f4.hex_d2.Def_Common_Arithmetic_VojtaInequality_SchemeSetting_IsRegularOn
-- name    : Common_Arithmetic_VojtaInequality_SchemeSetting_IsRegularOn
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:41:10.623354+00:00
-- url     : https://prove2.me/theorems/f4d22170-4ee5-5383-97a7-614ea2110aaf
-- title:
--   Regularity of a pluriform on a set
-- statement:
--   Holds when a pluriform is a finite sum of coefficients times tensor products of wedges of differentials, all with data in a given set.
-- source:
--   alpo.ge/statements_only, BombieriLangConjecture.lean:79 (identical copy shared by BombieriLangConjecture.lean, BombieriLangHeights.lean, BombieriLangHypersurface.lean)

import Mathlib
import Definitions.hex_96.hex_95.Def_Common_Arithmetic_VojtaInequality_SchemeSetting_PluriForm

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace Common
namespace Arithmetic.VojtaInequality.SchemeSetting
open MvPolynomial
variable (k : Type) {K : Type} [Field k] [Field K] [Algebra k K]

def IsRegularOn (n m : ℕ) (S : Set K) (ω : PluriForm k K n m) : Prop :=
  ∃ (t : ℕ) (c : Fin t → K) (z : Fin t → Fin m → Fin n → K), (∀ a, c a ∈ S) ∧
    (∀ a e i, z a e i ∈ S) ∧
      ω = ∑ a, c a • (PiTensorProduct.tprod K fun e => wedgeD k n (z a e) : PluriForm k K n m)


