-- Prove2me | Definitions.hex_c6.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KodairaSpencerChartEqAtGenericPoint
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_KodairaSpencerChartEqAtGenericPoint
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-18T02:42:08.757559+00:00
-- url     : https://prove2.me/theorems/c6966840-ccf6-5091-aac2-3e15379079a4
-- title:
--   Kodaira Spencer Chart Eq At Generic Point
-- statement:
--   Definitions and structural lemmas for Kodaira Spencer Chart Eq At Generic Point, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KodairaSpencerChartEqAtGenericPoint.lean

import Mathlib
import Definitions.hex_8e.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsTailMore
import Definitions.hex_75.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KodairaSpencerUniqueAtPolarizedFieldPoint
import Definitions.hex_4a.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KodairaSpencerConditionRestrictBasicOpenOfAffine
import Definitions.hex_ce.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerCompat
import Definitions.hex_d2.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPolAVInterior
import Definitions.hex_d7.hex_81.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PointsOfClosureInProjectiveSpace
import Definitions.hex_21.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartAppLEEq
import Definitions.hex_1b.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDerivationAway
import Definitions.hex_7c.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TanBasisPull
import Definitions.hex_d5.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GrpMulTransport
import Definitions.hex_76.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechKodairaSpencerPullbackSemiAbelianMap
import Definitions.hex_b6.hex_da.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDefect
import Definitions.hex_43.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidChart
import Definitions.hex_12.hex_d1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ToroidalCompactificationBis_b38c45fba9756034
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev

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
noncomputable section
namespace GlobalTheory.LocRegCmp
open GlobalTheory.FlagMod (ev)
end GlobalTheory.LocRegCmp


