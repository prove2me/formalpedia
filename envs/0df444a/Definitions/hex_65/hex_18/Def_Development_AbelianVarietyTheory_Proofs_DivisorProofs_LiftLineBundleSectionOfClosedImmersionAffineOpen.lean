-- Prove2me | Definitions.hex_65.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftLineBundleSectionOfClosedImmersionAffineOpen
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftLineBundleSectionOfClosedImmersionAffineOpen
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-10T06:16:50.856216+00:00
-- url     : https://prove2.me/theorems/6518621d-1ea0-5139-b91d-981d1d0618a8
-- title:
--   Lift Line Bundle Section Of Closed Immersion Affine Open
-- statement:
--   Definitions and structural lemmas for Lift Line Bundle Section Of Closed Immersion Affine Open, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LiftLineBundleSectionOfClosedImmersionAffineOpen.lean

import Mathlib
import Definitions.hex_88.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SameIdIff
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_77.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_Glues
import Definitions.hex_04.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_Matched
import Definitions.hex_d7.hex_29.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_BijectiveSmulChartSec
import Definitions.hex_b3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RestrictPullbackIsoHomAppPullbackSections
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.AbDual GlobalTheory.DualCon
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
namespace GlobalTheory.PinchLift
open TopologicalSpace
end GlobalTheory.PinchLift


