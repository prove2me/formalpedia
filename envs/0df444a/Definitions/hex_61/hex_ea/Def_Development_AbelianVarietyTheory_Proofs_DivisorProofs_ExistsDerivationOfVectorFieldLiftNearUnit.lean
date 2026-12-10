-- Prove2me | Definitions.hex_61.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDerivationOfVectorFieldLiftNearUnit
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDerivationOfVectorFieldLiftNearUnit
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-10T14:39:49.893279+00:00
-- url     : https://prove2.me/theorems/61eaa021-219d-5925-a13f-5ae9f51e76fb
-- title:
--   Exists Derivation Of Vector Field Lift Near Unit
-- statement:
--   Definitions and structural lemmas for Exists Derivation Of Vector Field Lift Near Unit, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDerivationOfVectorFieldLiftNearUnit.lean

import Mathlib
import Definitions.hex_b6.hex_da.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDefect
import Definitions.hex_56.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntDerApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry IsLocalRing
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv)
open GlobalTheory.LogKS (IsField)
open GlobalTheory.Heat GlobalTheory.FormalOrigin
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.Heat
end GlobalTheory.Heat
namespace GlobalTheory.Heat
end GlobalTheory.Heat


