-- Prove2me | Definitions.hex_14.hex_8d.Def_SzpiroConjectureSharp_Corollaries_ConductorCount_IsTateForm
-- name    : SzpiroConjectureSharp_Corollaries_ConductorCount_IsTateForm
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:44:19.418426+00:00
-- url     : https://prove2.me/theorems/148d37b1-e5ca-5d7e-8334-c6ec8d861111
-- title:
--   Tate form for a Kodaira symbol (sharp version)
-- statement:
--   A predicate saying a Weierstrass curve over $\mathbb{Z}_p$ satisfies the divisibility conditions of Tate's algorithm for a given Kodaira symbol.
-- source:
--   alpo.ge/statements_only, SzpiroConjectureSharp.lean:176

import Mathlib
import Definitions.hex_fe.hex_ab.Def_Common_Corollaries_ConductorCount_HasCuspAtOrigin
import Definitions.hex_f9.hex_cc.Def_Common_Corollaries_ConductorCount_HasStarOrders
import Definitions.hex_5e.hex_7d.Def_Common_Corollaries_ConductorCount_KodairaSymbol
import Definitions.hex_66.hex_bd.Def_SzpiroConjectureSharp_Corollaries_ConductorCount_SatisfiesStarCondition
import Definitions.hex_ec.hex_00.Def_SzpiroConjectureSharp_Corollaries_ConductorCount_cubicDisc

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace SzpiroConjectureSharp
namespace Corollaries.ConductorCount
open WeierstrassCurve
variable {p : ℕ} [Fact p.Prime]

def IsTateForm (W : WeierstrassCurve ℤ_[p]) : Common.Corollaries.ConductorCount.KodairaSymbol → Prop
  | .typeI n => (p : ℤ_[p]) ^ n ∣ W.Δ ∧ ¬ (p : ℤ_[p]) ^ (n + 1) ∣ W.Δ ∧
      (n = 0 ∨ ¬ (p : ℤ_[p]) ∣ W.c₄)
  | .typeII => Common.Corollaries.ConductorCount.HasCuspAtOrigin W ∧ ¬ (p : ℤ_[p]) ^ 2 ∣ W.a₆
  | .typeIII => Common.Corollaries.ConductorCount.HasCuspAtOrigin W ∧ (p : ℤ_[p]) ^ 2 ∣ W.a₆ ∧ ¬ (p : ℤ_[p]) ^ 3 ∣ W.b₈
  | .typeIV => Common.Corollaries.ConductorCount.HasCuspAtOrigin W ∧ (p : ℤ_[p]) ^ 2 ∣ W.a₆ ∧ (p : ℤ_[p]) ^ 3 ∣ W.b₈ ∧
      ¬ (p : ℤ_[p]) ^ 3 ∣ W.b₆
  | .typeIStar 0 => Common.Corollaries.ConductorCount.HasCoefficientOrders W 1 1 2 2 3 ∧ ¬ (p : ℤ_[p]) ^ 7 ∣ cubicDisc W
  | .typeIStar (n + 1) => Common.Corollaries.ConductorCount.HasStarOrders W (n + 1) ∧ SatisfiesStarCondition W (n + 1)
  | .typeIVStar => Common.Corollaries.ConductorCount.HasCoefficientOrders W 1 2 2 3 4 ∧ ¬ (p : ℤ_[p]) ^ 5 ∣ W.b₆
  | .typeIIIStar => Common.Corollaries.ConductorCount.HasCoefficientOrders W 1 2 3 3 5 ∧ ¬ (p : ℤ_[p]) ^ 4 ∣ W.a₄
  | .typeIIStar => Common.Corollaries.ConductorCount.HasCoefficientOrders W 1 2 3 4 5 ∧ ¬ (p : ℤ_[p]) ^ 6 ∣ W.a₆


