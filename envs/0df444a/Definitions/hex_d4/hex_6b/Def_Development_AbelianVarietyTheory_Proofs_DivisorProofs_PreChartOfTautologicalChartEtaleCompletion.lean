-- Prove2me | Definitions.hex_d4.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PreChartOfTautologicalChartEtaleCompletion
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PreChartOfTautologicalChartEtaleCompletion
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T21:20:50.66223+00:00
-- url     : https://prove2.me/theorems/d46b3e3f-86d0-58c8-b36c-913069a784d3
-- title:
--   Pre Chart Of Tautological Chart Etale Completion
-- statement:
--   Definitions and structural lemmas for Pre Chart Of Tautological Chart Etale Completion, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PreChartOfTautologicalChartEtaleCompletion.lean

import Mathlib
import Definitions.hex_ea.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GalRigidOfSurjective
import Definitions.hex_7c.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MinSt5OfMinSt4
import Definitions.hex_48.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FromBase
import Definitions.hex_5a.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProperToroidalModelStructureMap
import Definitions.hex_c6.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundaryEq
import Definitions.hex_d0.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsReducedAdicCompletionTensorResidueField
import Definitions.hex_74.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdlAlongEqSpanMonomial
import Definitions.hex_5a.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_XMemNonZeroDivisors
import Definitions.hex_51.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRegularLocalRingAndIsRelParam
import Definitions.hex_cf.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteTypeCycAway
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg GlobalTheory.SiegJoin GlobalTheory.Poinc GlobalTheory.TChart
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.TChartPre
end GlobalTheory.TChartPre


