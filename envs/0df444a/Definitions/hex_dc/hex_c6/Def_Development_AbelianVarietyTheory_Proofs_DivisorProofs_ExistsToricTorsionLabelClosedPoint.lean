-- Prove2me | Definitions.hex_dc.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsToricTorsionLabelClosedPoint
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsToricTorsionLabelClosedPoint
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-14T06:03:33.056901+00:00
-- url     : https://prove2.me/theorems/dcc67dd2-ac2f-57ed-ba90-23990c9fb823
-- title:
--   Exists Toric Torsion Label Closed Point
-- statement:
--   Definitions and structural lemmas for Exists Toric Torsion Label Closed Point, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsToricTorsionLabelClosedPoint.lean

import Mathlib
import Definitions.hex_6a.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompleteLocalBaseAtClosedPointGroupImports
import Definitions.hex_aa.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsLastTail
import Definitions.hex_c5.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDominantOfGeneric
import Definitions.hex_bc.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValGPtOfStalk
import Definitions.hex_2a.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedPointCompletionPositiveResidueChar
import Definitions.hex_07.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsSemiAbelianOfGenericAbelianOfClosedIsGt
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH
open scoped CategoryTheory.Obj
open GlobalTheory.Poinc GlobalTheory.Poinc.Eq8 Formalism.L2.Pj
open scoped TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
open Classical
noncomputable section
namespace GlobalTheory.Poinc.ToricLabel
end GlobalTheory.Poinc.ToricLabel


