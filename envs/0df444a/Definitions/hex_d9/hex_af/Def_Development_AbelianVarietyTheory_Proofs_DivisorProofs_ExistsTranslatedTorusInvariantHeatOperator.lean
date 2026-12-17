-- Prove2me | Definitions.hex_d9.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTranslatedTorusInvariantHeatOperator
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTranslatedTorusInvariantHeatOperator
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T22:56:52.248822+00:00
-- url     : https://prove2.me/theorems/d9afb6b6-1d3a-56e8-9bf2-29b7b4e531ac
-- title:
--   Exists Translated Torus Invariant Heat Operator
-- statement:
--   Definitions and structural lemmas for Exists Translated Torus Invariant Heat Operator, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTranslatedTorusInvariantHeatOperator.lean

import Definitions.hex_b6.hex_da.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDefect
import Definitions.hex_43.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidChart
import Definitions.hex_12.hex_d1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ToroidalCompactificationBis_b38c45fba9756034
import Definitions.hex_6e.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PreimageTrQ
import Definitions.hex_3b.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantVectorFieldCommutesPointTranslationStatement
import Definitions.hex_92.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRaynaudTorusWeightPullbackPointTranslationStatement
import Definitions.hex_d0.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartFunctionRelOfTranslateSectionValuesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField IsLocalRing
open scoped CategoryTheory.Obj Matrix TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv)
open GlobalTheory.KS (rsT pbT C1 IsCoc IsCob)
open GlobalTheory.LogKS (IsField)
open GlobalTheory.RayEv (Ray)
open GlobalTheory.Toroidal GlobalTheory.LogKS GlobalTheory.LogKSChart GlobalTheory.Heat
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section


