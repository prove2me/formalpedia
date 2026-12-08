-- Prove2me | Definitions.hex_d4.hex_9c.Def_BombieriLangConjecture_Arithmetic_VojtaInequality_SchemeSetting_indeterminateValues
-- name    : BombieriLangConjecture_Arithmetic_VojtaInequality_SchemeSetting_indeterminateValues
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:52:36.224767+00:00
-- url     : https://prove2.me/theorems/d49cc527-fdb1-5d9a-8607-478304c58112
-- title:
--   Indeterminate values for a projective variety
-- statement:
--   The tuple in the function field consisting of a constant $\theta$ and the ratios of coordinates to a chosen coordinate.
-- source:
--   alpo.ge/statements_only, BombieriLangConjecture.lean:118

import Mathlib
import Definitions.hex_0e.hex_fa.Def_BombieriLangConjecture_Arithmetic_VojtaInequality_SchemeSetting_BombieriLang

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace BombieriLangConjecture
noncomputable section
namespace Arithmetic.VojtaInequality.SchemeSetting
open NumberField Module MvPolynomial

def indeterminateValues {k : Type} [Field k] (V : ProjVariety k) (θ : k) {b : Fin (V.M + 1)} (hb : X b ∉ V.ideal) :
    Option (Fin (V.M + 1)) → V.functionField := fun o => o.elim (algebraMap k _ θ) fun i =>
  ⟨V.coord i / V.coord b, IntermediateField.subset_adjoin _ _ ⟨i, b, hb, rfl⟩⟩


