-- Prove2me | Definitions.hex_11.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsGrpObjOfLocalGroupLawsOnCover
-- name    : Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsGrpObjOfLocalGroupLawsOnCover
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-23T11:21:31.907401+00:00
-- url     : https://prove2.me/theorems/11eedddc-77e6-499b-a07e-cbbc8ae4d6da
-- title:
--   Exists Grp Obj Of Local Group Laws On Cover
-- statement:
--   Definitions and structural lemmas for Exists Grp Obj Of Local Group Laws On Cover, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsGrpObjOfLocalGroupLawsOnCover.lean

import Mathlib
import Definitions.hex_42.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsUniqueHom
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
namespace GlobalTheory.CoverGlue
end GlobalTheory.CoverGlue


