-- Prove2me | Definitions.hex_0f.hex_7c.Def_Common_Arithmetic_VojtaInequality_SchemeSetting_BigDivisorial
-- name    : Common_Arithmetic_VojtaInequality_SchemeSetting_BigDivisorial
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:43:52.455514+00:00
-- url     : https://prove2.me/theorems/0f7c0958-e000-54ce-804e-a4eac9d36c2d
-- title:
--   Big divisorial family of forms
-- statement:
--   A predicate that forms built from functions times a power of a wedge of differentials have independent ratios and are regular on all divisorial valuation rings.
-- source:
--   alpo.ge/statements_only, BombieriLangConjecture.lean:132 (identical copy shared by BombieriLangConjecture.lean, BombieriLangHypersurface.lean)

import Mathlib
import Definitions.hex_18.hex_23.Def_Common_Arithmetic_VojtaInequality_SchemeSetting_IndependentRatios
import Definitions.hex_e7.hex_0f.Def_Common_Arithmetic_VojtaInequality_SchemeSetting_IsDivisorial
import Definitions.hex_f4.hex_d2.Def_Common_Arithmetic_VojtaInequality_SchemeSetting_IsRegularOn

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace Common
noncomputable section
namespace Arithmetic.VojtaInequality.SchemeSetting
open NumberField Module MvPolynomial

def BigDivisorial (k : Type) {K : Type} [Field k] [Field K] [Algebra k K] (m : ℕ) {n : ℕ} (t : Fin n → K)
    (f : Fin (n + 1) → K) : Prop :=
  let ω : Fin (n + 1) → PluriForm k K n m := fun i =>
    f i • (PiTensorProduct.tprod K fun _ : Fin m => wedgeD k n t : PluriForm k K n m)
  IndependentRatios k n m ω ∧ ∀ i (O : ValuationSubring K), IsDivisorial k n O → IsRegularOn k n m (O : Set K) (ω i)


