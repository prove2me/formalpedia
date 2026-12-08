-- Prove2me | Definitions.hex_8b.hex_4e.Def_UniformBombieriLang_DynamicalSetting_Irred_v2
-- name    : UniformBombieriLang_DynamicalSetting_Irred_v2
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:42:00.147949+00:00
-- url     : https://prove2.me/theorems/8b4e29df-fa25-560c-bcb0-c51abb8c86e0
-- title:
--   Irreducible closed subset
-- statement:
--   A predicate saying $Z$ is closed in $U$, nonempty, and whenever a product of polynomials vanishes on $Z$, one of the factors does.
-- source:
--   alpo.ge/statements_only, UniformBombieriLang.lean:21

import Mathlib
import Definitions.hex_81.hex_0b.Def_UniformBombieriLang_DynamicalSetting_Closed_v2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace UniformBombieriLang
noncomputable section
namespace DynamicalSetting
open MvPolynomial Filter Topology
section basics
variable {k : Type} [Field k] {ι : Type}

def Irred (U Z : Set (ι → k)) : Prop :=
  Closed U Z ∧ Z.Nonempty ∧ ∀ A B : MvPolynomial ι k, (∀ x ∈ Z, eval x (A * B) = 0) →
    (∀ x ∈ Z, eval x A = 0) ∨ ∀ x ∈ Z, eval x B = 0


