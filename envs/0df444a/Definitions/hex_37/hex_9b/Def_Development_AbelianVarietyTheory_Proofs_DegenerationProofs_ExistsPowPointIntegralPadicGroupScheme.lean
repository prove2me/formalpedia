-- Prove2me | Definitions.hex_37.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPowPointIntegralPadicGroupScheme
-- name    : Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPowPointIntegralPadicGroupScheme
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T10:04:13.065467+00:00
-- url     : https://prove2.me/theorems/379b1b53-6268-5720-babc-c51403cd7a35
-- title:
--   Exists Pow Point Integral Padic Group Scheme
-- statement:
--   Definitions and structural lemmas for Exists Pow Point Integral Padic Group Scheme, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsPowPointIntegralPadicGroupScheme.lean

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_d9.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsIsClosedEmbeddingOfAffine
import Definitions.hex_96.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingIntegralClosurePadicInt
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Topology Filter GlobalTheory.Points
namespace GlobalTheory.IntegralPower
section Group
variable {C : Type} [CommRing C] [TopologicalSpace C] {S : Scheme.{0}} (t : Sp C ⟶ S)
omit [TopologicalSpace C] in

abbrev leftPt {A : Over S} (x : Over.mk t ⟶ A) : Sp C ⟶ A.left := x.left
abbrev ptTopology (A : Over S) : TopologicalSpace (Over.mk t ⟶ A) :=
  TopologicalSpace.induced (leftPt t) (topology C A.left)
attribute [local instance] ptTopology
variable [IsTopologicalRing C] [IsLocalRing C] [IsOpenUnits C]
end Group
end GlobalTheory.IntegralPower


