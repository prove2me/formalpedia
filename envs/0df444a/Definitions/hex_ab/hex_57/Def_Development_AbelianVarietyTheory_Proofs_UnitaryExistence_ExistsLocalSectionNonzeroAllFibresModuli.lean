-- Prove2me | Definitions.hex_ab.hex_57.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsLocalSectionNonzeroAllFibresModuli
-- name    : Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsLocalSectionNonzeroAllFibresModuli
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T09:05:04.715984+00:00
-- url     : https://prove2.me/theorems/ab57fb3c-265d-41e4-bff5-57e7714262bd
-- title:
--   Exists Local Section Nonzero All Fibres Moduli
-- statement:
--   Definitions and structural lemmas for Exists Local Section Nonzero All Fibres Moduli, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/ExistsLocalSectionNonzeroAllFibresModuli.lean

import Mathlib
import Definitions.hex_c8.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_UnivFrame
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_d4.hex_86.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsLieBasis
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_06.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsNonvanishing
import Definitions.hex_55.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjIsAbelianSchemeDimRigidifiedSym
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Frames
namespace GlobalTheory.PushLoc
open LBGerm PushInv ReciprocityTheory.ChartRestriction.G.Out
end GlobalTheory.PushLoc


