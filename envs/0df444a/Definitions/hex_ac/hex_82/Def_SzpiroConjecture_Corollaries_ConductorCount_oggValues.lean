-- Prove2me | Definitions.hex_ac.hex_82.Def_SzpiroConjecture_Corollaries_ConductorCount_oggValues
-- name    : SzpiroConjecture_Corollaries_ConductorCount_oggValues
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:46:48.34457+00:00
-- url     : https://prove2.me/theorems/ac82a644-1f7c-57a9-849b-b6521dad6102
-- title:
--   Candidate conductor exponent values
-- statement:
--   The set of natural numbers $f$ arising from integral models in Tate form with $f$ plus the component count equal to the discriminant valuation plus one.
-- source:
--   alpo.ge/statements_only, SzpiroConjecture.lean:151

import Mathlib
import Definitions.hex_4e.hex_70.Def_Common_Corollaries_ConductorCount_IsModelOf
import Definitions.hex_ac.hex_16.Def_Common_Corollaries_ConductorCount_KodairaSymbol_componentCount
import Definitions.hex_c0.hex_c7.Def_SzpiroConjecture_Corollaries_ConductorCount_IsTateForm

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace SzpiroConjecture
namespace Corollaries.ConductorCount
open WeierstrassCurve
variable {p : ℕ} [Fact p.Prime]

def oggValues (E : WeierstrassCurve ℚ_[p]) : Set ℕ :=
  {f | ∃ (W : WeierstrassCurve ℤ_[p]) (κ : Common.Corollaries.ConductorCount.KodairaSymbol), Common.Corollaries.ConductorCount.IsModelOf W E ∧ IsTateForm W κ ∧
    f + κ.componentCount = W.Δ.valuation + 1}


