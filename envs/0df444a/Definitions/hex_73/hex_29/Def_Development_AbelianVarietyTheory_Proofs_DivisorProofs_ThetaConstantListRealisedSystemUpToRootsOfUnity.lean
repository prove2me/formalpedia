-- Prove2me | Definitions.hex_73.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaConstantListRealisedSystemUpToRootsOfUnity
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaConstantListRealisedSystemUpToRootsOfUnity
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T11:05:10.626003+00:00
-- url     : https://prove2.me/theorems/7329ae7f-2bcf-510b-b975-d5910f467631
-- title:
--   Theta Constant List Realised System Up To Roots Of Unity
-- statement:
--   Definitions and structural lemmas for Theta Constant List Realised System Up To Roots Of Unity, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaConstantListRealisedSystemUpToRootsOfUnity.lean

import Mathlib
import Definitions.hex_24.hex_1d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SymTupOne
import Definitions.hex_71.hex_89.Def_Development_AbelianVarietyTheory_Statements_TorsionEndomorphisms_EndDeterminedOnTorsion
import Definitions.hex_80.hex_22.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_MinSt2
import Definitions.hex_b3.hex_db.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_TorsionPointsFieldExtension
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_77.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaConstantKthRootLabelledPointUpToRootStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ZM GlobalTheory.ZH GlobalTheory.UMin GlobalTheory.UPoinc GlobalTheory.Ex.OneGen
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
namespace GlobalTheory.UMin.RealTh
end GlobalTheory.UMin.RealTh


