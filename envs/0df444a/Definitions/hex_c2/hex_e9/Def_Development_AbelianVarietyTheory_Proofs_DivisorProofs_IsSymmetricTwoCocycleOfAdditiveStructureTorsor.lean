-- Prove2me | Definitions.hex_c2.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSymmetricTwoCocycleOfAdditiveStructureTorsor
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSymmetricTwoCocycleOfAdditiveStructureTorsor
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-10T11:28:30.060502+00:00
-- url     : https://prove2.me/theorems/c2e9572c-77d0-52db-8064-69ba88b0057e
-- title:
--   Is Symmetric Two Cocycle Of Additive Structure Torsor
-- statement:
--   Definitions and structural lemmas for Is Symmetric Two Cocycle Of Additive Structure Torsor, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsSymmetricTwoCocycleOfAdditiveStructureTorsor.lean

import Mathlib
import Definitions.hex_7c.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDatNeZero
import Definitions.hex_5d.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NaturalPointwiseCochainConstOfGlobalSectionsBaseStatement
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_30.hex_c8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbelianSchemeGerms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct WithConv
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap epsR IsTangent IsGrpPullback)
open ReciprocityTheory.ChartRestriction.G.Semi (IsAbelianScheme LB RigLB CubicalStr Theta thφ thε thK x3)
open GlobalTheory GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.PDiv GlobalTheory.PtExt
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
namespace GlobalTheory.PtExt
end GlobalTheory.PtExt


