-- Prove2me | Definitions.hex_96.hex_51.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HeckeInFamilies
-- name    : Development_AbelianVarietyTheory_Proofs_ModuliProofs_HeckeInFamilies
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T00:42:57.409563+00:00
-- url     : https://prove2.me/theorems/9651c4bd-f24e-5ad7-beb5-1c8a080d5182
-- title:
--   Hecke In Families
-- statement:
--   Definitions and structural lemmas for Hecke In Families, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/HeckeInFamilies.lean

import Mathlib
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_bd.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_KerScheme
import Definitions.hex_c9.hex_45.Def_Development_AbelianVarietyTheory_Statements_HeckeInFamilies_HeckeInFamilies
import Definitions.hex_a6.hex_69.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_NonemptyHeckeCorrespondenceSchemeStatement
import Definitions.hex_91.hex_75.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsUniqueHeckeQuotientReducedBaseStatement
import Definitions.hex_47.hex_64.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HeckeCorrespondenceSecondProjectionFiniteEtaleStatement
import Definitions.hex_f1.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HeckeKernelSchemeGeometricPointsEqKernelsStatement
import Definitions.hex_2d.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsTransferPts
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
open scoped CategoryTheory.Obj
open GlobalTheory.HkFam
namespace GlobalTheory.HkFam
end GlobalTheory.HkFam


