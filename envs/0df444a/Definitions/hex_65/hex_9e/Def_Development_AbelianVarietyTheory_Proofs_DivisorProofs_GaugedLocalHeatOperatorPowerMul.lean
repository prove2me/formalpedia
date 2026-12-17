-- Prove2me | Definitions.hex_65.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaugedLocalHeatOperatorPowerMul
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaugedLocalHeatOperatorPowerMul
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T01:53:42.014389+00:00
-- url     : https://prove2.me/theorems/659e8463-7f76-562d-9eeb-e0aec7ccdcaa
-- title:
--   Gauged Local Heat Operator Power Mul
-- statement:
--   Definitions and structural lemmas for Gauged Local Heat Operator Power Mul, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GaugedLocalHeatOperatorPowerMul.lean

import Definitions.hex_78.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeatGaugeCoverOpenLeHeatOperatorOpen
import Definitions.hex_43.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidChart
import Definitions.hex_12.hex_d1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ToroidalCompactificationBis_b38c45fba9756034
import Definitions.hex_b8.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTorusInvariantHeatOperatorOfSymmetricRelat
import Definitions.hex_68.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHeatOperatorGluedPullbackBundlePower
import Definitions.hex_d1.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusInvariantHeatOperatorPreservesWeight
import Definitions.hex_b2.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusInvariantLiftAddInvariantCombination
import Definitions.hex_77.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PresBasicOpen
import Theorems.hex_dc.hex_14.Thm_GlobalTheory_HeatGlue_field_rsT
import Theorems.hex_66.hex_4f.Thm_GlobalTheory_HeatGlue_isDer_of_isField
import Theorems.hex_72.hex_46.Thm_GlobalTheory_HeatGlue_ringOp_conj
import Theorems.hex_2a.hex_37.Thm_GlobalTheory_KS_Cocycle_rsT_add
import Theorems.hex_87.hex_d6.Thm_GlobalTheory_KS_Cocycle_rsT_rsT
import Theorems.hex_0d.hex_31.Thm_GlobalTheory_KS_Cocycle_rsT_sub
import Theorems.hex_34.hex_a2.Thm_GlobalTheory_KS_Square_rsT_add
import Theorems.hex_d9.hex_e3.Thm_GlobalTheory_KS_Square_rsT_mul
import Theorems.hex_16.hex_7b.Thm_GlobalTheory_KS_Square_rsT_rsT
import Theorems.hex_09.hex_12.Thm_GlobalTheory_KS_Square_rsT_sub
import Theorems.hex_cb.hex_53.Thm_GlobalTheory_KS_Square_rsT_sum
import Theorems.hex_39.hex_eb.Thm_GlobalTheory_KS_rsT_add
import Theorems.hex_bb.hex_4d.Thm_GlobalTheory_KS_rsT_constFn
import Theorems.hex_fd.hex_bd.Thm_GlobalTheory_KS_rsT_mul
import Theorems.hex_94.hex_bb.Thm_GlobalTheory_KS_rsT_one
import Theorems.hex_e9.hex_04.Thm_GlobalTheory_KS_rsT_rsT
import Theorems.hex_b2.hex_74.Thm_GlobalTheory_KS_rsT_sub
import Theorems.hex_1c.hex_24.Thm_GlobalTheory_KS_rsT_sum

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
namespace GlobalTheory.Heat.Gauge
open GlobalTheory.KS (rsT_mul rsT_one rsT_sum rsT_sub rsT_add rsT_constFn rsT_rsT)
open GlobalTheory.HeatGlue (IsDer isDer_of_isField field_rsT ringOp_conj)
end GlobalTheory.Heat.Gauge


