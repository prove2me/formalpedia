-- Prove2me | Definitions.hex_02.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompleteDvrAlgClosedResidueInjectiveLocal
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompleteDvrAlgClosedResidueInjectiveLocal
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-18T00:22:22.175866+00:00
-- url     : https://prove2.me/theorems/023fdfa2-1aaf-5e84-a7a3-dcd0fee44e26
-- title:
--   Exists Complete Dvr Alg Closed Residue Injective Local
-- statement:
--   Definitions and structural lemmas for Exists Complete Dvr Alg Closed Residue Injective Local, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCompleteDvrAlgClosedResidueInjectiveLocal.lean

import Mathlib
import Definitions.hex_5a.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidCoords
import Definitions.hex_87.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsProperRestrictOfPsiUnitOn
import Definitions.hex_21.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RangeAlgebraMapEqIInfDiscreteValuationSubring
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.UChart GlobalTheory.UCanon
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.CompleteClosedDvr
end GlobalTheory.CompleteClosedDvr


