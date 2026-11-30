-- Prove2me | Definitions.hex_ac.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_TensorMapFiniteOfSplit
-- name    : Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_TensorMapFiniteOfSplit
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T08:47:27.130314+00:00
-- url     : https://prove2.me/theorems/acf78af4-92ad-4888-af86-473a2798bbbd
-- title:
--   Tensor Map Finite Of Split
-- statement:
--   Definitions and structural lemmas for Tensor Map Finite Of Split, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/TensorMapFiniteOfSplit.lean

import Mathlib
import Definitions.hex_7d.hex_76.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_PowObjGeometricallyConnected
import Definitions.hex_ba.hex_dc.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_LogHermFormOfUnitDiscriminant
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Serre
open scoped CategoryTheory.Obj UpperHalfPlane TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.TensorFinite
variable {S : Scheme.{0}}
end GlobalTheory.TensorFinite


