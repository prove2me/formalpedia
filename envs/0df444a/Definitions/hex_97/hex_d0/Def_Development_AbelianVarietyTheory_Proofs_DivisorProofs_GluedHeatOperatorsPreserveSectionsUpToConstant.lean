-- Prove2me | Definitions.hex_97.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GluedHeatOperatorsPreserveSectionsUpToConstant
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_GluedHeatOperatorsPreserveSectionsUpToConstant
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T22:55:39.019512+00:00
-- url     : https://prove2.me/theorems/97d02509-5eb6-57da-b2d2-28de8011118c
-- title:
--   Glued Heat Operators Preserve Sections Up To Constant
-- statement:
--   Definitions and structural lemmas for Glued Heat Operators Preserve Sections Up To Constant, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GluedHeatOperatorsPreserveSectionsUpToConstant.lean

import Mathlib
import Definitions.hex_23.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResV
import Definitions.hex_68.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHeatOperatorGluedPullbackBundlePower
import Definitions.hex_99.hex_e4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocal
import Definitions.hex_47.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGluedLineBundleSectionCoverStatement
import Definitions.hex_73.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLineBundleSectionExtendBasicOpenStatement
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
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField IsLocalRing
open scoped CategoryTheory.Obj Matrix TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv)
open GlobalTheory.KS (rsT pbT C1 IsCoc IsCob)
open GlobalTheory.LogKS (IsField)
open GlobalTheory.RayEv (Ray)
open GlobalTheory.Toroidal GlobalTheory.LogKS GlobalTheory.RigChart GlobalTheory.Heat
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.HeatVExt
open GlobalTheory.KS
end GlobalTheory.HeatVExt


