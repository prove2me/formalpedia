-- Prove2me | Definitions.hex_90.hex_21.Def_FueterPolyaExplicit_Statement_v2
-- name    : FueterPolyaExplicit_Statement_v2
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:39:33.410545+00:00
-- url     : https://prove2.me/theorems/90213e40-1236-5ad9-b889-29eab6d36f5f
-- title:
--   Fueter-Polya explicit statement
-- statement:
--   The statement that injectivity holds from the explicit value 421.
-- source:
--   alpo.ge/statements_only, FueterPolyaExplicit.lean:16

import Mathlib
import Definitions.hex_0b.hex_b0.Def_FueterPolyaExplicit_Arithmetic_Deduction_RationalValues_InjectiveFrom_v2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace FueterPolyaExplicit

def Statement : Prop :=
  Arithmetic.Deduction.RationalValues.InjectiveFrom 421


