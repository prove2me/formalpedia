-- Prove2me | Definitions.hex_d4.hex_69.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormalModelProjectiveFlat
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormalModelProjectiveFlat
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T03:57:54.155156+00:00
-- url     : https://prove2.me/theorems/d46944bc-f4bf-599c-96a7-58a6ec926799
-- title:
--   Normal Model Projective Flat
-- statement:
--   Definitions and structural lemmas for Normal Model Projective Flat, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NormalModelProjectiveFlat.lean

import Mathlib
import Definitions.hex_4c.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSiegPull
import Definitions.hex_a3.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjPull
import Definitions.hex_36.hex_49.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsReducedIsNormalSchemeIsLocallyNoetherianOfSmoo
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_e0.hex_55.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_OpenImmersionCompStructureEqGeneric
import Definitions.hex_33.hex_97.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SemiabelianExtensionNormalModelStatement
import Definitions.hex_3e.hex_16.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SemiabelianActionPullbackStatement
import Definitions.hex_d7.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSabExtensionGenFibreStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.ShFam GlobalTheory.Models GlobalTheory.SiegLoc GlobalTheory
open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.Obj
namespace GlobalTheory.SiegTripleExt
end GlobalTheory.SiegTripleExt


