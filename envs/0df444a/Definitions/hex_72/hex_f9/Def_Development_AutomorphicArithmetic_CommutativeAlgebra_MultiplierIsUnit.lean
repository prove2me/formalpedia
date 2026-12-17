-- Prove2me | Definitions.hex_72.hex_f9.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_MultiplierIsUnit
-- name    : Development_AutomorphicArithmetic_CommutativeAlgebra_MultiplierIsUnit
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T10:43:37.189588+00:00
-- url     : https://prove2.me/theorems/72f94acb-be97-5b6f-8356-b70f22d8b034
-- title:
--   Multiplier Is Unit
-- statement:
--   Definitions and structural lemmas for Multiplier Is Unit, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/MultiplierIsUnit.lean

import Mathlib
import Definitions.hex_ef.hex_f4.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IntegralStructures_GeometricFlagBases_FinModel
import Definitions.hex_1c.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntAfIntCast
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.UPel.HT GlobalTheory.LKTrip GlobalTheory.LKMid GlobalTheory.LKGeo GlobalTheory.LKRes GlobalTheory.LKGeo.MultScale
open UpperTheory.Gal.Int.Geo
open scoped TensorProduct
namespace UpperTheory.MultiplicativeUnitDivisibility
variable {p : ℕ} [Fact p.Prime]
end UpperTheory.MultiplicativeUnitDivisibility


