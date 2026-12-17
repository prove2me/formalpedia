-- Prove2me | Definitions.hex_98.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatAtIffOfSpecializes
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatAtIffOfSpecializes
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T09:54:00.347156+00:00
-- url     : https://prove2.me/theorems/9874f8de-2709-5efe-a0c4-ea8970614cc9
-- title:
--   Lat At Iff Of Specializes
-- statement:
--   Definitions and structural lemmas for Lat At Iff Of Specializes, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatAtIffOfSpecializes.lean

import Mathlib
import Definitions.hex_b2.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTorPartTorusExtension
import Definitions.hex_35.hex_0e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsToricRankOne
import Definitions.hex_9a.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsoFreePerpLabelKernelWeights
import Definitions.hex_07.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSemiAbelianOfIsGrpPullbackSquare
import Definitions.hex_2d.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTraitSpreadingTorusPartOfSpecialisationStatement
import Definitions.hex_1c.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitTorusPartGenericFibreClosedFibreDvrStatement
import Definitions.hex_39.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusCompatOfCompatOverFieldStatement
import Definitions.hex_8d.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusCompatOfCompatClosedPointStatement
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH
open scoped CategoryTheory.Obj
open GlobalTheory.Poinc GlobalTheory.TorusPart
open Classical
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.Poinc.FibLat
open GlobalTheory.SplitTorus (torusMap bcMap)
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {M : RatModel o Ω} {G : Over M.Z} [GrpObj G]
  {I T : Type} {f : I → (G ⟶ G)} {gγ : T → (Over.mk M.pt ⟶ G)} {ζ : oˣ} {L : ℕ}
end GlobalTheory.Poinc.FibLat


