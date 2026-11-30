-- Prove2me | Definitions.hex_15.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_T2SpaceAfP
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_T2SpaceAfP
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T20:50:23.208301+00:00
-- url     : https://prove2.me/theorems/155b8bb7-5c64-5432-b40b-fd6cb073b5af
-- title:
--   T2 Space Af P
-- statement:
--   Definitions and structural lemmas for T2 Space Af P, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/T2SpaceAfP.lean

import Mathlib
import Definitions.hex_ef.hex_68.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RealPointsToUnitaryGroupVal
import Definitions.hex_e8.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_T2SpaceTensorRatFiniteAlgebraModuleTopology
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.LKTrip GlobalTheory.HTBetti GlobalTheory.Kg IsDedekindDomain
open scoped TensorProduct Matrix.Norms.L2Operator RestrictedProduct
noncomputable section
open Topology
namespace GlobalTheory.GfTop
section UPts
open GlobalTheory.LKTrip
variable {C : Type} [Ring C] [Algebra ℚ C] [Module.Finite ℚ C] (star : C →+* Cᵐᵒᵖ)
end UPts
end GlobalTheory.GfTop
namespace GlobalTheory.GfTop
open GlobalTheory.LKTrip IsDedekindDomain
section AfP
variable (p : ℕ)
end AfP
open GlobalTheory.HTBetti
end GlobalTheory.GfTop


