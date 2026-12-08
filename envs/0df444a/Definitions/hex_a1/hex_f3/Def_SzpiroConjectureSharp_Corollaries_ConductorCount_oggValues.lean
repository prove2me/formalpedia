-- Prove2me | Definitions.hex_a1.hex_f3.Def_SzpiroConjectureSharp_Corollaries_ConductorCount_oggValues
-- name    : SzpiroConjectureSharp_Corollaries_ConductorCount_oggValues
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:46:51.402146+00:00
-- url     : https://prove2.me/theorems/a1f341fa-1ae4-52e0-a7d2-e704fcd7122d
-- title:
--   Candidate conductor exponent values (sharp version)
-- statement:
--   The set of natural numbers $f$ arising from integral models in Tate form with $f$ plus the component count equal to the discriminant valuation plus one.
-- source:
--   alpo.ge/statements_only, SzpiroConjectureSharp.lean:192

import Mathlib
import Definitions.hex_4e.hex_70.Def_Common_Corollaries_ConductorCount_IsModelOf
import Definitions.hex_ac.hex_16.Def_Common_Corollaries_ConductorCount_KodairaSymbol_componentCount
import Definitions.hex_14.hex_8d.Def_SzpiroConjectureSharp_Corollaries_ConductorCount_IsTateForm

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace SzpiroConjectureSharp
namespace Corollaries.ConductorCount
open WeierstrassCurve
variable {p : ℕ} [Fact p.Prime]

def oggValues (E : WeierstrassCurve ℚ_[p]) : Set ℕ :=
  {f | ∃ (W : WeierstrassCurve ℤ_[p]) (κ : Common.Corollaries.ConductorCount.KodairaSymbol), Common.Corollaries.ConductorCount.IsModelOf W E ∧ IsTateForm W κ ∧
    f + κ.componentCount = W.Δ.valuation + 1}


