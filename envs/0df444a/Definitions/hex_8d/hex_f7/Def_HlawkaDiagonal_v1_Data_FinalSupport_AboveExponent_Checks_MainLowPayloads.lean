-- Prove2me | Definitions.hex_8d.hex_f7.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainLowPayloads
-- name    : HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainLowPayloads
-- status  : Definition
-- author  : @savarin
-- created : 2026-12-18T00:07:40.500579+00:00
-- url     : https://prove2.me/theorems/8df7fee6-8242-52a7-83d0-4a1761daab96
-- title:
--   Final local support: MainLowPayloads
-- statement:
--   The unchanged required source data and types, shared by the held proof.
-- source:
--   Ezzeri Esa; source commit a44077beaa7eaa4529303f6802523f7c8b4b4755; source path HlawkaSchatten/AboveExponent/Checks/MainLowPayloads.lean; Git blob d8f3723751784d4adf0eab30921f9e3c7276f321; source SHA-256 73abf20cfb0a3c7b9dc87e1b59ec577520078a2f3753438608d133027f5a491e; target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Exact pinned support; grouped finite checks are conjunctions of the listed original checked statements; all unexported helpers are proof-local.

import Definitions.hex_a9.hex_70.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainFinal_MainBatch001
import Definitions.hex_f6.hex_64.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainFinal_MainBatch002
import Definitions.hex_c5.hex_b0.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainFinal_MainBatch003
import Definitions.hex_6f.hex_be.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainFinal_MainBatch004
import Definitions.hex_12.hex_b1.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainFinal_MainBatch005
import Definitions.hex_17.hex_3c.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainFinal_MainBatch006
import Definitions.hex_f4.hex_d1.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainFinal_MainBatch007
import Definitions.hex_3d.hex_35.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainFinal_MainBatch008
import Definitions.hex_8c.hex_2c.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainFinal_MainRow1
import Definitions.hex_45.hex_64.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainLowContract
import Definitions.hex_11.hex_f8.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainLowFinal_Cell000
import Definitions.hex_7c.hex_b7.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainLowFinal_Cell001
import Definitions.hex_05.hex_68.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainLowFinal_Cell002
import Definitions.hex_78.hex_14.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainLowFinal_Cell003
import Definitions.hex_dd.hex_e1.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainLowFinal_Cell004
import Definitions.hex_3e.hex_2a.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainLowFinal_Cell005
import Definitions.hex_79.hex_79.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainLowFinal_Cell006
import Definitions.hex_d6.hex_d0.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainLowFinal_Cell007
import Definitions.hex_8f.hex_53.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainLowFinal_Cell008
import Definitions.hex_9b.hex_56.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainLowFinal_Cell009
import Definitions.hex_5a.hex_d2.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainLowFinal_Cell010
import Definitions.hex_1f.hex_06.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainLowFinal_Cell011
import Definitions.hex_96.hex_be.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainLowFinal_Cell012
import Definitions.hex_0b.hex_ce.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainLowFinal_Cell013
import Definitions.hex_a5.hex_74.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainLowFinal_Cell014
import Definitions.hex_67.hex_de.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainLowFinal_Cell015
import Definitions.hex_50.hex_45.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainLowFinal_Cell016
import Definitions.hex_ac.hex_17.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainLowFinal_Cell017
import Definitions.hex_3a.hex_94.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainLowFinal_Cell018
import Definitions.hex_60.hex_ef.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainLowFinal_Cell019
import Definitions.hex_5a.hex_c0.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainLowFinal_Cell020
import Definitions.hex_95.hex_a9.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_Support
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.GetD
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Real.Basic
import Mathlib.Data.Sign.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Sign
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.OrderClosed
import Theorems.hex_10.hex_85.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainFinal_certificate_batch_001
import Theorems.hex_c2.hex_12.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainFinal_certificate_batch_002
import Theorems.hex_4a.hex_c2.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainFinal_certificate_batch_003
import Theorems.hex_b6.hex_4d.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainFinal_certificate_batch_004
import Theorems.hex_68.hex_64.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainFinal_certificate_batch_005
import Theorems.hex_5e.hex_32.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainFinal_certificate_batch_006
import Theorems.hex_43.hex_71.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainFinal_certificate_batch_007
import Theorems.hex_a9.hex_0b.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainFinal_certificate_batch_008
import Theorems.hex_7f.hex_fc.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainFinal_certificate_batch_009
import Theorems.hex_9d.hex_c6.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainFinal_certificate_batch_010
import Theorems.hex_88.hex_f9.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainFinal_certificate_batch_011
import Theorems.hex_09.hex_70.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainFinal_certificate_batch_012
import Theorems.hex_07.hex_3b.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainFinal_certificate_batch_013
import Theorems.hex_63.hex_97.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainFinal_certificate_batch_014
import Theorems.hex_49.hex_df.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainFinal_certificate_batch_015
import Theorems.hex_6b.hex_56.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainFinal_certificate_batch_016
import Theorems.hex_45.hex_9e.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainFinal_certificate_batch_017
import Theorems.hex_57.hex_21.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainFinal_certificate_batch_018
import Theorems.hex_45.hex_4b.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainFinal_certificate_batch_044
import Theorems.hex_45.hex_60.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainLowFinal_certificate_batch_001
import Theorems.hex_8d.hex_70.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainLowFinal_certificate_batch_002
import Theorems.hex_77.hex_74.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainLowFinal_certificate_batch_003
import Theorems.hex_f9.hex_1e.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainLowFinal_certificate_batch_004
import Theorems.hex_02.hex_16.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainLowFinal_certificate_batch_005
import Theorems.hex_9d.hex_59.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainLowFinal_certificate_batch_006
import Theorems.hex_f1.hex_fe.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainLowFinal_certificate_batch_007
import Theorems.hex_4a.hex_67.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainLowFinal_certificate_batch_008
import Theorems.hex_fe.hex_87.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainLowFinal_certificate_batch_009
import Theorems.hex_b7.hex_56.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainLowFinal_certificate_batch_010
import Theorems.hex_72.hex_85.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainLowFinal_certificate_batch_011
import Theorems.hex_a3.hex_ed.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainLowFinal_certificate_batch_012
import Theorems.hex_e1.hex_1f.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainLowFinal_certificate_batch_013
import Theorems.hex_0c.hex_bd.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainLowFinal_certificate_batch_014
import Theorems.hex_f6.hex_53.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainLowFinal_certificate_batch_015
import Theorems.hex_1c.hex_d6.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainLowFinal_certificate_batch_016
import Theorems.hex_23.hex_d6.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainLowFinal_certificate_batch_017
import Theorems.hex_92.hex_10.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainLowFinal_certificate_batch_018
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.Support
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.Support
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow2
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_001).left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow2

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow3
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_001).right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow3

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow4
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_001).right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow4

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow5
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_001).right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow5

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow6
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_001).right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow6

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow7
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_001).right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow7

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow8
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_001).right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow8

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow9
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_001).right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow9

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow10
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_001).right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow10

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow11
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_001).right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow11

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow12
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_001).right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow12

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow13
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_001).right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow13

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow14
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_001).right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow14

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow15
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_001).right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow15

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow16
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_001).right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow16

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow17
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_001).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow17

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow18
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_001).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow18

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow19
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_001).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow19

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow20
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_001).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow20

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow21
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_001).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow21

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow22
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_002).left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow22

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow23
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_002).right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow23

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow24
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_002).right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow24

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow25
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_002).right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow25

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow26
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_002).right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow26

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow27
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_002).right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow27

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow28
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_002).right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow28

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow29
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_002).right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow29

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow30
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_002).right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow30

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow31
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_002).right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow31

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow32
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_002).right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow32

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow33
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_002).right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow33

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow34
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_002).right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow34

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow35
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_002).right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow35

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow36
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_002).right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow36

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow37
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_002).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow37

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow38
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_002).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow38

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow39
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_002).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow39

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow40
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_002).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow40

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow41
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_002).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow41

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow42
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_003).left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow42

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow43
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_003).right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow43

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow44
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_003).right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow44

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow45
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_003).right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow45

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow46
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_003).right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow46

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow47
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_003).right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow47

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow48
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_003).right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow48

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow49
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_003).right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow49

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow50
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_003).right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow50

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow51
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_003).right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow51

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow52
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_003).right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow52

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow53
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_003).right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow53

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow54
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_003).right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow54

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow55
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_003).right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow55

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow56
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_003).right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow56

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow57
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_003).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow57

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow58
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_003).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow58

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow59
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_003).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow59

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow60
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_003).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow60

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow61
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_003).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow61

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow62
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_004).left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow62

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow63
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_004).right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow63

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow64
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_004).right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow64

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow65
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_004).right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow65

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow66
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_004).right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow66

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow67
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_004).right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow67

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow68
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_004).right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow68

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow69
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_004).right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow69

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow70
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_004).right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow70

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow71
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_004).right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow71

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow72
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_004).right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow72

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow73
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_004).right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow73

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow74
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_004).right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow74

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow75
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_004).right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow75

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow76
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_004).right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow76

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow77
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_004).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow77

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow78
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_004).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow78

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow79
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_004).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow79

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow80
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_004).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow80

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow81
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_004).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow81

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow82
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_005).left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow82

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow83
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_005).right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow83

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow84
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_005).right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow84

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow85
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_005).right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow85

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow86
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_005).right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow86

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow87
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_005).right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow87

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow88
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_005).right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow88

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow89
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_005).right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow89

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow90
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_005).right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow90

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow91
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_005).right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow91

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow92
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_005).right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow92

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow93
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_005).right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow93

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow94
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_005).right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow94

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow95
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_005).right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow95

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow96
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_005).right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow96

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow97
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_005).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow97

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow98
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_005).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow98

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow99
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_005).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow99

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow100
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_005).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow100

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow101
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_005).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow101

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow102
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_006).left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow102

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow103
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_006).right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow103

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow104
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_006).right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow104

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow105
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_006).right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow105

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow106
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_006).right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow106

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow107
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_006).right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow107

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow108
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_006).right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow108

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow109
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_006).right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow109

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow110
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_006).right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow110

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow111
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_006).right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow111

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow112
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_006).right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow112

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow113
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_006).right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow113

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow114
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_006).right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow114

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow115
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_006).right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow115

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow116
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_006).right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow116

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow117
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_006).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow117

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow118
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_006).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow118

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow119
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_006).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow119

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow120
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_006).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow120

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow121
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_006).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow121

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow122
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_007).left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow122

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow123
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_007).right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow123

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow124
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_007).right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow124

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow125
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_007).right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow125

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow126
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_007).right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow126

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow127
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_007).right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow127

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow128
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_007).right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow128

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow129
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_007).right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow129

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow130
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_007).right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow130

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow131
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_007).right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow131

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow132
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_007).right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow132

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow133
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_007).right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow133

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow134
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_007).right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow134

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow135
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_007).right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow135

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow136
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_007).right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow136

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow137
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_007).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow137

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow138
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_007).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow138

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow139
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_007).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow139

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow140
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_007).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow140

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow141
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_007).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow141

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow142
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_008).left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow142

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow143
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_008).right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow143

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow144
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_008).right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow144

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow145
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_008).right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow145

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow146
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_008).right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow146

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow147
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_008).right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow147

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow148
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_008).right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow148

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow149
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_008).right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow149

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow150
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_008).right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow150

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow151
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_008).right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow151

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow152
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_008).right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow152

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow153
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_008).right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow153

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow154
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_008).right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow154

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow155
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_008).right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow155

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow156
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_008).right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow156

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow157
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_008).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow157

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow158
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_008).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow158

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow159
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_008).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow159

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow160
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_008).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow160

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow161
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_008).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow161

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow162
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_009).left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow162

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow163
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_009).right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow163

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow164
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_009).right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow164

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow165
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_009).right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow165

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow166
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_009).right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow166

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow167
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_009).right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow167

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow168
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_009).right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow168

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow169
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_009).right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow169

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow170
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_009).right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow170

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow171
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_009).right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow171

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow172
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_009).right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow172

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow173
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_009).right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow173

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow174
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_009).right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow174

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow175
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_009).right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow175

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow176
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_009).right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow176

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow177
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_009).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow177

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow178
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_009).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow178

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow179
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_009).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow179

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow180
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_009).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow180

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow181
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_009).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow181

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow182
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_010).left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow182

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow183
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_010).right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow183

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow184
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_010).right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow184

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow185
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_010).right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow185

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow186
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_010).right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow186

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow187
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_010).right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow187

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow188
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_010).right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow188

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow189
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_010).right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow189

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow190
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_010).right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow190

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow191
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_010).right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow191

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow192
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_010).right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow192

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow193
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_010).right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow193

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow194
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_010).right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow194

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow195
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_010).right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow195

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow196
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_010).right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow196

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow197
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_010).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow197

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow198
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_010).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow198

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow199
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_010).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow199

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow200
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_010).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow200

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow201
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_010).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow201

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow202
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_011).left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow202

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow203
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_011).right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow203

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow204
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_011).right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow204

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow205
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_011).right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow205

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow206
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_011).right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow206

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow207
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_011).right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow207

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow208
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_011).right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow208

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow209
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_011).right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow209

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow210
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_011).right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow210

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow211
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_011).right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow211

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow212
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_011).right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow212

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow213
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_011).right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow213

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow214
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_011).right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow214

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow215
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_011).right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow215

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow216
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_011).right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow216

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow217
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_011).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow217

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow218
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_011).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow218

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow219
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_011).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow219

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow220
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_011).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow220

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow221
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_011).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow221

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow222
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_012).left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow222

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow223
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_012).right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow223

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow224
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_012).right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow224

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow225
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_012).right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow225

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow226
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_012).right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow226

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow227
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_012).right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow227

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow228
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_012).right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow228

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow229
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_012).right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow229

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow230
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_012).right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow230

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow231
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_012).right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow231

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow232
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_012).right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow232

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow233
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_012).right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow233

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow234
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_012).right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow234

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow235
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_012).right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow235

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow236
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_012).right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow236

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow237
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_012).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow237

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow238
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_012).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow238

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow239
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_012).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow239

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow240
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_012).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow240

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow241
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_012).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow241

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow242
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_013).left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow242

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow243
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_013).right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow243

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow244
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_013).right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow244

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow245
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_013).right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow245

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow246
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_013).right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow246

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow247
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_013).right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow247

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow248
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_013).right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow248

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow249
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_013).right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow249

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow250
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_013).right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow250

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow251
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_013).right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow251

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow252
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_013).right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow252

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow253
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_013).right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow253

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow254
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_013).right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow254

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow255
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_013).right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow255

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow256
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_013).right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow256

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow257
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_013).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow257

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow258
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_013).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow258

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow259
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_013).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow259

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow260
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_013).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow260

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow261
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_013).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow261

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow262
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_014).left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow262

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow263
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_014).right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow263

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow264
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_014).right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow264

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow265
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_014).right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow265

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow266
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_014).right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow266

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow267
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_014).right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow267

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow268
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_014).right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow268

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow269
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_014).right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow269

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow270
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_014).right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow270

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow271
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_014).right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow271

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow272
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_014).right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow272

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow273
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_014).right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow273

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow274
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_014).right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow274

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow275
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_014).right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow275

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow276
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_014).right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow276

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow277
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_014).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow277

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow278
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_014).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow278

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow279
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_014).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow279

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow280
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_014).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow280

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow281
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_014).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow281

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow282
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_015).left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow282

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow283
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_015).right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow283

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow284
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_015).right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow284

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow285
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_015).right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow285

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow286
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_015).right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow286

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow287
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_015).right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow287

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow288
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_015).right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow288

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow289
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_015).right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow289

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow290
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_015).right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow290

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow291
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_015).right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow291

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow292
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_015).right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow292

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow293
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_015).right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow293

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow294
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_015).right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow294

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow295
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_015).right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow295

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow296
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_015).right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow296

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow297
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_015).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow297

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow298
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_015).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow298

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow299
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_015).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow299

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow300
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_015).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow300

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow301
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_015).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow301

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow302
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_016).left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow302

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow303
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_016).right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow303

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow304
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_016).right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow304

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow305
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_016).right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow305

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow306
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_016).right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow306

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow307
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_016).right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow307

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow308
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_016).right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow308

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow309
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_016).right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow309

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow310
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_016).right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow310

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow311
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_016).right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow311

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow312
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_016).right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow312

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow313
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_016).right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow313

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow314
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_016).right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow314

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow315
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_016).right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow315

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow316
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_016).right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow316

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow317
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_016).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow317

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow318
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_016).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow318

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow319
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_016).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow319

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow320
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_016).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow320

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow321
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_016).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow321

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow322
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_017).left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow322

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow323
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_017).right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow323

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow324
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_017).right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow324

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow325
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_017).right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow325

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow326
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_017).right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow326

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow327
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_017).right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow327

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow328
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_017).right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow328

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow329
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_017).right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow329

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow330
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_017).right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow330

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow331
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_017).right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow331

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow332
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_017).right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow332

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow333
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_017).right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow333

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow334
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_017).right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow334

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow335
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_017).right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow335

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow336
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_017).right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow336

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow337
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_017).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow337

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow338
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_017).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow338

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow339
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_017).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow339

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow340
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_017).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow340

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow341
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_017).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow341

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow342
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_018).left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow342

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow343
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_018).right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow343

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow344
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_018).right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow344

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow345
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_018).right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow345

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow346
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_018).right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow346

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow347
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_018).right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow347

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow348
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_018).right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow348

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow349
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_018).right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow349

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow350
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_018).right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow350

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow351
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_018).right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow351

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow352
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_018).right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow352

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow353
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_018).right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow353

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow354
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_018).right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow354

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow355
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_018).right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow355

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow356
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_018).right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow356

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow357
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_018).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow357

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow358
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_018).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow358

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow359
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_018).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow359

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow360
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_018).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow360

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow1
open HlawkaSchatten.AboveExponent.Checks.Support
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked : row.check = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.certificate_batch_044).right.right.right.right.right.right.right.right.right.right.right.right.right.right

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow1

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell000
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked1 : params0.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow1.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_001).left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell000

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell000
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked2 : params0.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow2.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_001).right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell000

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell000
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked3 : params1.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow3.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_001).right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell000

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell000
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked4 : params1.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow4.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_001).right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell000

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell000
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked5 : params2.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow5.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_001).right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell000

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell000
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked6 : params2.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow6.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_001).right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell000

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell000
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked7 : params3.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow7.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_001).right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell000

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell000
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked8 : params3.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow8.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_001).right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell000

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell000
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked9 : params4.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow9.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_001).right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell000

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell000
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked10 : params4.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow10.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_001).right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell000

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell000
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked11 : params5.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow11.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_001).right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell000

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell000
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked12 : params5.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow12.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_001).right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell000

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell000
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked13 : params6.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow13.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_001).right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell000

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell000
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked14 : params6.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow14.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_001).right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell000

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell000
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked15 : params7.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow15.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_001).right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell000

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell000
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked16 : params7.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow16.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_001).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell000

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell001
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked17 : params0.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow17.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_001).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell001

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell001
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked18 : params0.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow18.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_001).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell001

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell001
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked19 : params1.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow19.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_001).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell001

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell001
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked20 : params1.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow20.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_001).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell001

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell001
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked21 : params2.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow21.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_002).left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell001

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell001
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked22 : params2.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow22.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_002).right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell001

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell001
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked23 : params3.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow23.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_002).right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell001

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell001
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked24 : params3.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow24.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_002).right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell001

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell001
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked25 : params4.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow25.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_002).right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell001

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell001
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked26 : params4.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow26.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_002).right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell001

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell001
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked27 : params5.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow27.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_002).right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell001

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell001
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked28 : params5.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow28.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_002).right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell001

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell001
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked29 : params6.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow29.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_002).right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell001

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell001
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked30 : params6.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow30.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_002).right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell001

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell001
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked31 : params7.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow31.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_002).right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell001

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell001
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked32 : params7.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow32.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_002).right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell001

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell001
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked33 : params8.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow33.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_002).right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell001

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell001
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked34 : params8.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow34.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_002).right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell001

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell001
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked35 : params9.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow35.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_002).right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell001

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell001
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked36 : params9.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow36.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_002).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell001

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell002
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked37 : params0.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow37.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_002).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell002

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell002
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked38 : params0.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow38.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_002).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell002

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell002
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked39 : params1.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow39.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_002).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell002

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell002
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked40 : params1.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow40.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_002).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell002

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell002
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked41 : params2.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow41.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_003).left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell002

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell002
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked42 : params2.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow42.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_003).right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell002

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell002
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked43 : params3.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow43.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_003).right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell002

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell002
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked44 : params3.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow44.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_003).right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell002

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell002
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked45 : params4.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow45.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_003).right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell002

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell002
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked46 : params4.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow46.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_003).right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell002

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell002
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked47 : params5.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow47.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_003).right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell002

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell002
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked48 : params5.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow48.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_003).right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell002

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell002
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked49 : params6.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow49.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_003).right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell002

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell002
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked50 : params6.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow50.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_003).right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell002

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell002
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked51 : params7.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow51.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_003).right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell002

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell002
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked52 : params7.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow52.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_003).right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell002

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell003
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked53 : params0.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow53.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_003).right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell003

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell003
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked54 : params0.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow54.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_003).right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell003

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell003
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked55 : params1.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow55.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_003).right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell003

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell003
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked56 : params1.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow56.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_003).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell003

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell003
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked57 : params2.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow57.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_003).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell003

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell003
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked58 : params2.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow58.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_003).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell003

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell003
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked59 : params3.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow59.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_003).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell003

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell003
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked60 : params3.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow60.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_003).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell003

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell003
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked61 : params4.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow61.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_004).left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell003

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell003
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked62 : params4.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow62.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_004).right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell003

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell003
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked63 : params5.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow63.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_004).right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell003

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell003
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked64 : params5.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow64.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_004).right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell003

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell004
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked65 : params0.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow65.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_004).right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell004

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell004
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked66 : params0.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow66.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_004).right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell004

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell004
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked67 : params1.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow67.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_004).right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell004

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell004
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked68 : params1.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow68.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_004).right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell004

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell004
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked69 : params2.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow69.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_004).right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell004

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell004
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked70 : params2.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow70.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_004).right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell004

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell004
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked71 : params3.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow71.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_004).right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell004

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell004
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked72 : params3.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow72.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_004).right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell004

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell004
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked73 : params4.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow73.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_004).right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell004

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell004
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked74 : params4.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow74.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_004).right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell004

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell004
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked75 : params5.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow75.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_004).right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell004

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell004
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked76 : params5.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow76.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_004).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell004

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell004
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked77 : params6.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow77.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_004).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell004

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell004
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked78 : params6.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow78.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_004).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell004

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell004
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked79 : params7.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow79.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_004).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell004

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell004
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked80 : params7.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow80.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_004).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell004

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell004
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked81 : params8.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow81.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_005).left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell004

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell004
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked82 : params8.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow82.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_005).right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell004

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell004
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked83 : params9.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow83.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_005).right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell004

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell004
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked84 : params9.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow84.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_005).right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell004

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell005
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked85 : params0.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow85.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_005).right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell005

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell005
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked86 : params0.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow86.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_005).right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell005

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell005
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked87 : params1.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow87.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_005).right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell005

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell005
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked88 : params1.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow88.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_005).right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell005

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell005
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked89 : params2.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow89.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_005).right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell005

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell005
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked90 : params2.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow90.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_005).right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell005

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell005
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked91 : params3.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow91.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_005).right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell005

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell005
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked92 : params3.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow92.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_005).right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell005

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell005
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked93 : params4.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow93.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_005).right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell005

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell005
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked94 : params4.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow94.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_005).right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell005

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell005
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked95 : params5.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow95.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_005).right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell005

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell005
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked96 : params5.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow96.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_005).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell005

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell005
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked97 : params6.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow97.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_005).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell005

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell005
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked98 : params6.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow98.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_005).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell005

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell005
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked99 : params7.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow99.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_005).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell005

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell005
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked100 : params7.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow100.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_005).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell005

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell006
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked101 : params0.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow101.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_006).left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell006

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell006
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked102 : params0.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow102.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_006).right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell006

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell006
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked103 : params1.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow103.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_006).right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell006

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell006
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked104 : params1.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow104.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_006).right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell006

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell006
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked105 : params2.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow105.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_006).right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell006

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell006
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked106 : params2.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow106.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_006).right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell006

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell006
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked107 : params3.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow107.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_006).right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell006

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell006
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked108 : params3.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow108.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_006).right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell006

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell006
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked109 : params4.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow109.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_006).right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell006

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell006
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked110 : params4.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow110.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_006).right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell006

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell006
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked111 : params5.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow111.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_006).right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell006

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell006
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked112 : params5.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow112.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_006).right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell006

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell006
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked113 : params6.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow113.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_006).right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell006

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell006
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked114 : params6.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow114.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_006).right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell006

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell006
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked115 : params7.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow115.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_006).right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell006

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell006
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked116 : params7.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow116.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_006).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell006

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell007
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked117 : params0.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow117.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_006).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell007

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell007
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked118 : params0.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow118.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_006).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell007

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell007
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked119 : params1.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow119.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_006).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell007

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell007
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked120 : params1.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow120.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_006).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell007

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell007
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked121 : params2.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow121.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_007).left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell007

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell007
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked122 : params2.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow122.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_007).right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell007

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell007
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked123 : params3.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow123.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_007).right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell007

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell007
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked124 : params3.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow124.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_007).right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell007

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell007
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked125 : params4.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow125.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_007).right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell007

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell007
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked126 : params4.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow126.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_007).right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell007

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell007
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked127 : params5.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow127.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_007).right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell007

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell007
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked128 : params5.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow128.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_007).right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell007

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell007
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked129 : params6.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow129.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_007).right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell007

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell007
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked130 : params6.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow130.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_007).right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell007

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell007
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked131 : params7.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow131.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_007).right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell007

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell007
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked132 : params7.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow132.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_007).right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell007

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell008
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked133 : params0.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow133.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_007).right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell008

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell008
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked134 : params0.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow134.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_007).right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell008

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell008
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked135 : params1.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow135.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_007).right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell008

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell008
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked136 : params1.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow136.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_007).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell008

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell008
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked137 : params2.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow137.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_007).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell008

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell008
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked138 : params2.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow138.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_007).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell008

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell008
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked139 : params3.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow139.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_007).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell008

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell008
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked140 : params3.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow140.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_007).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell008

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell008
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked141 : params4.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow141.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_008).left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell008

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell008
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked142 : params4.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow142.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_008).right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell008

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell008
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked143 : params5.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow143.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_008).right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell008

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell008
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked144 : params5.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow144.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_008).right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell008

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell008
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked145 : params6.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow145.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_008).right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell008

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell008
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked146 : params6.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow146.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_008).right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell008

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell008
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked147 : params7.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow147.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_008).right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell008

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell008
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked148 : params7.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow148.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_008).right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell008

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked149 : params0.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow149.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_008).right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked150 : params0.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow150.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_008).right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked151 : params1.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow151.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_008).right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked152 : params1.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow152.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_008).right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked153 : params2.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow153.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_008).right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked154 : params2.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow154.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_008).right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked155 : params3.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow155.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_008).right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked156 : params3.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow156.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_008).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked157 : params4.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow157.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_008).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked158 : params4.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow158.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_008).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked159 : params5.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow159.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_008).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked160 : params5.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow160.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_008).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked161 : params6.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow161.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_009).left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked162 : params6.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow162.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_009).right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked163 : params7.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow163.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_009).right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked164 : params7.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow164.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_009).right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked165 : params8.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow165.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_009).right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked166 : params8.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow166.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_009).right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked167 : params9.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow167.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_009).right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked168 : params9.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow168.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_009).right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked169 : params10.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow169.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_009).right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked170 : params10.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow170.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_009).right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked171 : params11.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow171.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_009).right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked172 : params11.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow172.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_009).right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell010
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked173 : params0.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow173.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_009).right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell010

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell010
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked174 : params0.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow174.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_009).right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell010

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell010
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked175 : params1.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow175.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_009).right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell010

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell010
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked176 : params1.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow176.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_009).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell010

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell010
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked177 : params2.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow177.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_009).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell010

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell010
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked178 : params2.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow178.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_009).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell010

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell010
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked179 : params3.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow179.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_009).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell010

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell010
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked180 : params3.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow180.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_009).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell010

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell010
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked181 : params4.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow181.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_010).left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell010

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell010
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked182 : params4.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow182.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_010).right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell010

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell010
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked183 : params5.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow183.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_010).right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell010

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell010
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked184 : params5.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow184.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_010).right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell010

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell010
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked185 : params6.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow185.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_010).right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell010

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell010
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked186 : params6.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow186.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_010).right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell010

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell010
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked187 : params7.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow187.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_010).right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell010

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell010
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked188 : params7.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow188.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_010).right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell010

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell010
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked189 : params8.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow189.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_010).right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell010

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell010
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked190 : params8.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow190.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_010).right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell010

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell010
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked191 : params9.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow191.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_010).right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell010

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell010
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked192 : params9.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow192.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_010).right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell010

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell011
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked193 : params0.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow193.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_010).right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell011

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell011
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked194 : params0.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow194.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_010).right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell011

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell011
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked195 : params1.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow195.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_010).right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell011

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell011
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked196 : params1.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow196.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_010).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell011

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell011
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked197 : params2.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow197.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_010).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell011

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell011
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked198 : params2.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow198.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_010).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell011

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell011
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked199 : params3.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow199.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_010).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell011

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell011
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked200 : params3.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow200.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_010).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell011

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell011
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked201 : params4.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow201.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_011).left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell011

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell011
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked202 : params4.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow202.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_011).right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell011

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell011
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked203 : params5.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow203.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_011).right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell011

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell011
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked204 : params5.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow204.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_011).right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell011

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell011
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked205 : params6.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow205.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_011).right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell011

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell011
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked206 : params6.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow206.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_011).right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell011

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell011
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked207 : params7.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow207.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_011).right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell011

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell011
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked208 : params7.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow208.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_011).right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell011

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell011
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked209 : params8.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow209.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_011).right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell011

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell011
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked210 : params8.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow210.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_011).right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell011

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell011
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked211 : params9.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow211.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_011).right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell011

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell011
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked212 : params9.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow212.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_011).right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell011

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell012
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked213 : params0.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow213.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_011).right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell012

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell012
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked214 : params0.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow214.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_011).right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell012

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell012
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked215 : params1.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow215.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_011).right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell012

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell012
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked216 : params1.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow216.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_011).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell012

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell012
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked217 : params2.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow217.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_011).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell012

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell012
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked218 : params2.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow218.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_011).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell012

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell012
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked219 : params3.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow219.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_011).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell012

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell012
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked220 : params3.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow220.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_011).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell012

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell012
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked221 : params4.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow221.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_012).left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell012

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell012
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked222 : params4.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow222.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_012).right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell012

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell012
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked223 : params5.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow223.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_012).right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell012

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell012
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked224 : params5.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow224.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_012).right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell012

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell013
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked225 : params0.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow225.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_012).right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell013

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell013
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked226 : params0.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow226.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_012).right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell013

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell013
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked227 : params1.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow227.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_012).right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell013

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell013
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked228 : params1.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow228.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_012).right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell013

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell013
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked229 : params2.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow229.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_012).right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell013

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell013
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked230 : params2.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow230.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_012).right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell013

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell013
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked231 : params3.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow231.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_012).right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell013

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell013
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked232 : params3.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow232.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_012).right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell013

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell013
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked233 : params4.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow233.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_012).right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell013

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell013
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked234 : params4.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow234.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_012).right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell013

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell013
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked235 : params5.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow235.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_012).right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell013

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell013
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked236 : params5.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow236.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_012).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell013

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell013
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked237 : params6.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow237.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_012).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell013

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell013
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked238 : params6.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow238.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_012).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell013

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell013
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked239 : params7.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow239.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_012).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell013

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell013
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked240 : params7.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow240.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_012).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell013

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell014
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked241 : params0.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow241.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_013).left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell014

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell014
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked242 : params0.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow242.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_013).right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell014

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell014
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked243 : params1.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow243.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_013).right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell014

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell014
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked244 : params1.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow244.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_013).right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell014

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell014
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked245 : params2.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow245.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_013).right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell014

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell014
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked246 : params2.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow246.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_013).right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell014

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell014
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked247 : params3.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow247.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_013).right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell014

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell014
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked248 : params3.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow248.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_013).right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell014

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell014
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked249 : params4.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow249.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_013).right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell014

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell014
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked250 : params4.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow250.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_013).right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell014

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell014
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked251 : params5.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow251.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_013).right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell014

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell014
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked252 : params5.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow252.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_013).right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell014

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell014
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked253 : params6.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow253.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_013).right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell014

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell014
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked254 : params6.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow254.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_013).right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell014

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell014
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked255 : params7.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow255.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_013).right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell014

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell014
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked256 : params7.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow256.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_013).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell014

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell014
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked257 : params8.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow257.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_013).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell014

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell014
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked258 : params8.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow258.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_013).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell014

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell014
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked259 : params9.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow259.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_013).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell014

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell014
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked260 : params9.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow260.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_013).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell014

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked261 : params0.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow261.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_014).left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked262 : params0.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow262.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_014).right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked263 : params1.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow263.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_014).right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked264 : params1.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow264.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_014).right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked265 : params2.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow265.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_014).right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked266 : params2.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow266.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_014).right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked267 : params3.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow267.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_014).right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked268 : params3.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow268.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_014).right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked269 : params4.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow269.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_014).right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked270 : params4.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow270.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_014).right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked271 : params5.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow271.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_014).right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked272 : params5.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow272.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_014).right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked273 : params6.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow273.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_014).right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked274 : params6.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow274.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_014).right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked275 : params7.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow275.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_014).right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked276 : params7.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow276.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_014).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked277 : params8.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow277.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_014).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked278 : params8.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow278.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_014).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked279 : params9.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow279.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_014).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked280 : params9.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow280.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_014).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell016
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked281 : params0.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow281.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_015).left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell016

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell016
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked282 : params0.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow282.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_015).right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell016

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell016
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked283 : params1.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow283.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_015).right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell016

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell016
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked284 : params1.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow284.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_015).right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell016

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell016
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked285 : params2.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow285.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_015).right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell016

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell016
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked286 : params2.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow286.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_015).right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell016

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell016
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked287 : params3.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow287.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_015).right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell016

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell016
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked288 : params3.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow288.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_015).right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell016

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell016
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked289 : params4.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow289.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_015).right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell016

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell016
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked290 : params4.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow290.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_015).right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell016

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell016
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked291 : params5.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow291.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_015).right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell016

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell016
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked292 : params5.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow292.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_015).right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell016

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell016
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked293 : params6.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow293.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_015).right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell016

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell016
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked294 : params6.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow294.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_015).right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell016

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell016
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked295 : params7.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow295.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_015).right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell016

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell016
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked296 : params7.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow296.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_015).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell016

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell017
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked297 : params0.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow297.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_015).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell017

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell017
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked298 : params0.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow298.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_015).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell017

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell017
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked299 : params1.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow299.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_015).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell017

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell017
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked300 : params1.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow300.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_015).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell017

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell017
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked301 : params2.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow301.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_016).left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell017

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell017
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked302 : params2.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow302.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_016).right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell017

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell017
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked303 : params3.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow303.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_016).right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell017

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell017
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked304 : params3.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow304.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_016).right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell017

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell017
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked305 : params4.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow305.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_016).right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell017

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell017
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked306 : params4.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow306.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_016).right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell017

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell017
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked307 : params5.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow307.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_016).right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell017

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell017
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked308 : params5.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow308.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_016).right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell017

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell017
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked309 : params6.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow309.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_016).right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell017

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell017
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked310 : params6.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow310.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_016).right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell017

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell017
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked311 : params7.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow311.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_016).right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell017

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell017
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked312 : params7.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow312.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_016).right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell017

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell018
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked313 : params0.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow313.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_016).right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell018

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell018
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked314 : params0.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow314.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_016).right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell018

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell018
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked315 : params1.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow315.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_016).right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell018

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell018
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked316 : params1.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow316.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_016).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell018

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell018
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked317 : params2.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow317.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_016).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell018

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell018
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked318 : params2.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow318.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_016).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell018

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell018
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked319 : params3.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow319.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_016).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell018

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell018
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked320 : params3.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow320.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_016).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell018

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell018
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked321 : params4.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow321.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_017).left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell018

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell018
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked322 : params4.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow322.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_017).right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell018

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell018
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked323 : params5.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow323.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_017).right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell018

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell018
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked324 : params5.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow324.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_017).right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell018

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell019
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked325 : params0.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow325.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_017).right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell019

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell019
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked326 : params0.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow326.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_017).right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell019

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell019
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked327 : params1.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow327.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_017).right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell019

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell019
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked328 : params1.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow328.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_017).right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell019

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell019
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked329 : params2.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow329.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_017).right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell019

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell019
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked330 : params2.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow330.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_017).right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell019

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell019
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked331 : params3.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow331.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_017).right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell019

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell019
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked332 : params3.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow332.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_017).right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell019

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell019
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked333 : params4.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow333.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_017).right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell019

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell019
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked334 : params4.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow334.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_017).right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell019

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell019
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked335 : params5.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow335.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_017).right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell019

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell019
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked336 : params5.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow336.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_017).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell019

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell019
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked337 : params6.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow337.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_017).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell019

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell019
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked338 : params6.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow338.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_017).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell019

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell019
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked339 : params7.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow339.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_017).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell019

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell019
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked340 : params7.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow340.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_017).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell019

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell019
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked341 : params8.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow341.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_018).left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell019

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell019
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked342 : params8.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow342.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_018).right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell019

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell019
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked343 : params9.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow343.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_018).right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell019

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell019
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked344 : params9.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow344.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_018).right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell019

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked345 : params0.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow345.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_018).right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked346 : params0.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow346.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_018).right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked347 : params1.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow347.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_018).right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked348 : params1.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow348.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_018).right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked349 : params2.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow349.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_018).right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked350 : params2.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow350.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_018).right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked351 : params3.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow351.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_018).right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked352 : params3.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow352.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_018).right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked353 : params4.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow353.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_018).right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked354 : params4.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow354.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_018).right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked355 : params5.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow355.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_018).right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked356 : params5.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow356.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_018).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked357 : params6.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow357.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_018).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked358 : params6.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow358.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_018).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked359 : params7.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow359.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_018).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.left

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked360 : params7.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow360.row = true := by
  exact (_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_018).right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right.right

end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow
open HlawkaSchatten.AboveExponent.Checks.Support
/-- Complete typed original cell payload, with no missing vertex, knot or default row. -/
structure LowCellPayload where
  vertexCount : ℕ
  parameters : Fin vertexCount → LowParameters
  rows : Fin vertexCount → Fin 2 → Row
  theta : Fin 3 → ℚ
  kind : ProjectionKind
  bindings : ∀ v k, (parameters v).check k.val (rows v k) = true
  rowChecks : ∀ v k, (rows v k).check = true
  sameTheta : ∀ v, (parameters v).theta = theta
  sameKind : ∀ v, (parameters v).kind = kind
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow
open HlawkaSchatten.AboveExponent.Checks.Support
/-- Original cell 0: every one of its 8 vertices and both literal knots. -/
def lowCellPayload000 : LowCellPayload where
  vertexCount := 8
  parameters := ![HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell000.params0, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell000.params1, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell000.params2, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell000.params3, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell000.params4, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell000.params5, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell000.params6, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell000.params7]
  rows := ![![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow1.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow2.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow3.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow4.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow5.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow6.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow7.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow8.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow9.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow10.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow11.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow12.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow13.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow14.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow15.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow16.row]]
  theta := HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell000.theta
  kind := .low
  bindings := by
    intro v k
    fin_cases v <;> fin_cases k
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell000.checked1
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell000.checked2
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell000.checked3
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell000.checked4
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell000.checked5
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell000.checked6
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell000.checked7
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell000.checked8
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell000.checked9
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell000.checked10
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell000.checked11
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell000.checked12
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell000.checked13
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell000.checked14
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell000.checked15
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell000.checked16
  rowChecks := by
    intro v k
    fin_cases v <;> fin_cases k
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow1.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow2.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow3.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow4.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow5.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow6.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow7.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow8.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow9.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow10.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow11.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow12.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow13.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow14.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow15.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow16.checked
  sameTheta := by
    intro v
    fin_cases v <;> rfl
  sameKind := by
    intro v
    fin_cases v <;> rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow
open HlawkaSchatten.AboveExponent.Checks.Support
/-- Original cell 1: every one of its 10 vertices and both literal knots. -/
def lowCellPayload001 : LowCellPayload where
  vertexCount := 10
  parameters := ![HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell001.params0, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell001.params1, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell001.params2, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell001.params3, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell001.params4, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell001.params5, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell001.params6, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell001.params7, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell001.params8, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell001.params9]
  rows := ![![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow17.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow18.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow19.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow20.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow21.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow22.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow23.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow24.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow25.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow26.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow27.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow28.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow29.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow30.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow31.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow32.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow33.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow34.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow35.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow36.row]]
  theta := HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell001.theta
  kind := .low
  bindings := by
    intro v k
    fin_cases v <;> fin_cases k
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell001.checked17
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell001.checked18
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell001.checked19
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell001.checked20
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell001.checked21
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell001.checked22
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell001.checked23
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell001.checked24
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell001.checked25
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell001.checked26
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell001.checked27
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell001.checked28
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell001.checked29
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell001.checked30
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell001.checked31
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell001.checked32
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell001.checked33
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell001.checked34
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell001.checked35
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell001.checked36
  rowChecks := by
    intro v k
    fin_cases v <;> fin_cases k
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow17.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow18.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow19.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow20.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow21.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow22.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow23.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow24.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow25.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow26.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow27.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow28.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow29.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow30.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow31.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow32.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow33.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow34.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow35.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow36.checked
  sameTheta := by
    intro v
    fin_cases v <;> rfl
  sameKind := by
    intro v
    fin_cases v <;> rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow
open HlawkaSchatten.AboveExponent.Checks.Support
/-- Original cell 2: every one of its 8 vertices and both literal knots. -/
def lowCellPayload002 : LowCellPayload where
  vertexCount := 8
  parameters := ![HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell002.params0, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell002.params1, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell002.params2, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell002.params3, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell002.params4, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell002.params5, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell002.params6, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell002.params7]
  rows := ![![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow37.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow38.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow39.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow40.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow41.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow42.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow43.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow44.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow45.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow46.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow47.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow48.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow49.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow50.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow51.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow52.row]]
  theta := HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell002.theta
  kind := .low
  bindings := by
    intro v k
    fin_cases v <;> fin_cases k
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell002.checked37
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell002.checked38
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell002.checked39
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell002.checked40
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell002.checked41
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell002.checked42
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell002.checked43
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell002.checked44
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell002.checked45
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell002.checked46
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell002.checked47
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell002.checked48
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell002.checked49
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell002.checked50
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell002.checked51
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell002.checked52
  rowChecks := by
    intro v k
    fin_cases v <;> fin_cases k
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow37.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow38.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow39.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow40.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow41.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow42.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow43.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow44.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow45.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow46.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow47.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow48.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow49.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow50.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow51.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow52.checked
  sameTheta := by
    intro v
    fin_cases v <;> rfl
  sameKind := by
    intro v
    fin_cases v <;> rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow
open HlawkaSchatten.AboveExponent.Checks.Support
/-- Original cell 3: every one of its 6 vertices and both literal knots. -/
def lowCellPayload003 : LowCellPayload where
  vertexCount := 6
  parameters := ![HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell003.params0, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell003.params1, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell003.params2, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell003.params3, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell003.params4, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell003.params5]
  rows := ![![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow53.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow54.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow55.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow56.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow57.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow58.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow59.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow60.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow61.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow62.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow63.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow64.row]]
  theta := HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell003.theta
  kind := .low
  bindings := by
    intro v k
    fin_cases v <;> fin_cases k
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell003.checked53
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell003.checked54
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell003.checked55
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell003.checked56
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell003.checked57
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell003.checked58
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell003.checked59
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell003.checked60
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell003.checked61
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell003.checked62
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell003.checked63
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell003.checked64
  rowChecks := by
    intro v k
    fin_cases v <;> fin_cases k
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow53.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow54.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow55.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow56.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow57.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow58.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow59.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow60.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow61.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow62.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow63.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow64.checked
  sameTheta := by
    intro v
    fin_cases v <;> rfl
  sameKind := by
    intro v
    fin_cases v <;> rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow
open HlawkaSchatten.AboveExponent.Checks.Support
/-- Original cell 4: every one of its 10 vertices and both literal knots. -/
def lowCellPayload004 : LowCellPayload where
  vertexCount := 10
  parameters := ![HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell004.params0, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell004.params1, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell004.params2, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell004.params3, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell004.params4, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell004.params5, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell004.params6, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell004.params7, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell004.params8, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell004.params9]
  rows := ![![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow65.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow66.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow67.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow68.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow69.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow70.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow71.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow72.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow73.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow74.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow75.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow76.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow77.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow78.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow79.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow80.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow81.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow82.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow83.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow84.row]]
  theta := HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell004.theta
  kind := .low
  bindings := by
    intro v k
    fin_cases v <;> fin_cases k
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell004.checked65
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell004.checked66
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell004.checked67
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell004.checked68
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell004.checked69
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell004.checked70
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell004.checked71
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell004.checked72
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell004.checked73
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell004.checked74
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell004.checked75
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell004.checked76
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell004.checked77
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell004.checked78
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell004.checked79
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell004.checked80
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell004.checked81
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell004.checked82
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell004.checked83
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell004.checked84
  rowChecks := by
    intro v k
    fin_cases v <;> fin_cases k
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow65.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow66.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow67.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow68.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow69.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow70.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow71.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow72.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow73.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow74.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow75.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow76.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow77.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow78.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow79.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow80.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow81.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow82.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow83.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow84.checked
  sameTheta := by
    intro v
    fin_cases v <;> rfl
  sameKind := by
    intro v
    fin_cases v <;> rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow
open HlawkaSchatten.AboveExponent.Checks.Support
/-- Original cell 5: every one of its 8 vertices and both literal knots. -/
def lowCellPayload005 : LowCellPayload where
  vertexCount := 8
  parameters := ![HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell005.params0, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell005.params1, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell005.params2, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell005.params3, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell005.params4, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell005.params5, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell005.params6, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell005.params7]
  rows := ![![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow85.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow86.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow87.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow88.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow89.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow90.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow91.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow92.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow93.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow94.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow95.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow96.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow97.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow98.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow99.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow100.row]]
  theta := HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell005.theta
  kind := .low
  bindings := by
    intro v k
    fin_cases v <;> fin_cases k
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell005.checked85
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell005.checked86
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell005.checked87
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell005.checked88
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell005.checked89
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell005.checked90
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell005.checked91
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell005.checked92
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell005.checked93
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell005.checked94
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell005.checked95
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell005.checked96
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell005.checked97
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell005.checked98
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell005.checked99
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell005.checked100
  rowChecks := by
    intro v k
    fin_cases v <;> fin_cases k
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow85.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow86.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow87.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow88.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow89.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow90.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow91.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow92.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow93.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow94.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow95.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow96.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow97.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow98.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow99.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow100.checked
  sameTheta := by
    intro v
    fin_cases v <;> rfl
  sameKind := by
    intro v
    fin_cases v <;> rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow
open HlawkaSchatten.AboveExponent.Checks.Support
/-- Original cell 6: every one of its 8 vertices and both literal knots. -/
def lowCellPayload006 : LowCellPayload where
  vertexCount := 8
  parameters := ![HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell006.params0, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell006.params1, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell006.params2, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell006.params3, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell006.params4, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell006.params5, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell006.params6, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell006.params7]
  rows := ![![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow101.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow102.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow103.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow104.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow105.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow106.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow107.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow108.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow109.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow110.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow111.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow112.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow113.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow114.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow115.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow116.row]]
  theta := HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell006.theta
  kind := .low
  bindings := by
    intro v k
    fin_cases v <;> fin_cases k
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell006.checked101
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell006.checked102
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell006.checked103
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell006.checked104
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell006.checked105
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell006.checked106
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell006.checked107
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell006.checked108
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell006.checked109
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell006.checked110
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell006.checked111
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell006.checked112
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell006.checked113
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell006.checked114
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell006.checked115
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell006.checked116
  rowChecks := by
    intro v k
    fin_cases v <;> fin_cases k
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow101.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow102.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow103.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow104.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow105.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow106.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow107.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow108.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow109.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow110.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow111.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow112.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow113.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow114.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow115.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow116.checked
  sameTheta := by
    intro v
    fin_cases v <;> rfl
  sameKind := by
    intro v
    fin_cases v <;> rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow
open HlawkaSchatten.AboveExponent.Checks.Support
/-- Original cell 7: every one of its 8 vertices and both literal knots. -/
def lowCellPayload007 : LowCellPayload where
  vertexCount := 8
  parameters := ![HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell007.params0, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell007.params1, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell007.params2, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell007.params3, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell007.params4, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell007.params5, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell007.params6, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell007.params7]
  rows := ![![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow117.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow118.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow119.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow120.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow121.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow122.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow123.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow124.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow125.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow126.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow127.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow128.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow129.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow130.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow131.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow132.row]]
  theta := HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell007.theta
  kind := .low
  bindings := by
    intro v k
    fin_cases v <;> fin_cases k
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell007.checked117
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell007.checked118
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell007.checked119
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell007.checked120
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell007.checked121
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell007.checked122
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell007.checked123
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell007.checked124
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell007.checked125
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell007.checked126
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell007.checked127
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell007.checked128
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell007.checked129
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell007.checked130
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell007.checked131
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell007.checked132
  rowChecks := by
    intro v k
    fin_cases v <;> fin_cases k
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow117.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow118.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow119.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow120.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow121.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow122.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow123.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow124.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow125.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow126.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow127.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow128.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow129.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow130.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow131.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow132.checked
  sameTheta := by
    intro v
    fin_cases v <;> rfl
  sameKind := by
    intro v
    fin_cases v <;> rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow
open HlawkaSchatten.AboveExponent.Checks.Support
/-- Original cell 8: every one of its 8 vertices and both literal knots. -/
def lowCellPayload008 : LowCellPayload where
  vertexCount := 8
  parameters := ![HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell008.params0, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell008.params1, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell008.params2, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell008.params3, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell008.params4, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell008.params5, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell008.params6, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell008.params7]
  rows := ![![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow133.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow134.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow135.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow136.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow137.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow138.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow139.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow140.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow141.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow142.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow143.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow144.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow145.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow146.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow147.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow148.row]]
  theta := HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell008.theta
  kind := .high
  bindings := by
    intro v k
    fin_cases v <;> fin_cases k
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell008.checked133
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell008.checked134
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell008.checked135
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell008.checked136
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell008.checked137
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell008.checked138
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell008.checked139
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell008.checked140
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell008.checked141
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell008.checked142
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell008.checked143
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell008.checked144
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell008.checked145
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell008.checked146
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell008.checked147
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell008.checked148
  rowChecks := by
    intro v k
    fin_cases v <;> fin_cases k
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow133.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow134.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow135.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow136.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow137.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow138.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow139.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow140.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow141.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow142.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow143.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow144.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow145.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow146.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow147.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow148.checked
  sameTheta := by
    intro v
    fin_cases v <;> rfl
  sameKind := by
    intro v
    fin_cases v <;> rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow
open HlawkaSchatten.AboveExponent.Checks.Support
/-- Original cell 9: every one of its 12 vertices and both literal knots. -/
def lowCellPayload009 : LowCellPayload where
  vertexCount := 12
  parameters := ![HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009.params0, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009.params1, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009.params2, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009.params3, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009.params4, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009.params5, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009.params6, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009.params7, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009.params8, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009.params9, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009.params10, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009.params11]
  rows := ![![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow149.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow150.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow151.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow152.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow153.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow154.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow155.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow156.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow157.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow158.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow159.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow160.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow161.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow162.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow163.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow164.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow165.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow166.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow167.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow168.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow169.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow170.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow171.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow172.row]]
  theta := HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009.theta
  kind := .high
  bindings := by
    intro v k
    fin_cases v <;> fin_cases k
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009.checked149
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009.checked150
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009.checked151
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009.checked152
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009.checked153
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009.checked154
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009.checked155
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009.checked156
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009.checked157
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009.checked158
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009.checked159
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009.checked160
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009.checked161
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009.checked162
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009.checked163
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009.checked164
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009.checked165
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009.checked166
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009.checked167
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009.checked168
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009.checked169
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009.checked170
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009.checked171
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell009.checked172
  rowChecks := by
    intro v k
    fin_cases v <;> fin_cases k
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow149.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow150.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow151.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow152.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow153.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow154.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow155.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow156.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow157.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow158.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow159.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow160.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow161.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow162.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow163.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow164.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow165.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow166.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow167.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow168.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow169.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow170.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow171.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow172.checked
  sameTheta := by
    intro v
    fin_cases v <;> rfl
  sameKind := by
    intro v
    fin_cases v <;> rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow
open HlawkaSchatten.AboveExponent.Checks.Support
/-- Original cell 10: every one of its 10 vertices and both literal knots. -/
def lowCellPayload010 : LowCellPayload where
  vertexCount := 10
  parameters := ![HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell010.params0, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell010.params1, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell010.params2, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell010.params3, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell010.params4, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell010.params5, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell010.params6, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell010.params7, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell010.params8, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell010.params9]
  rows := ![![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow173.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow174.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow175.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow176.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow177.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow178.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow179.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow180.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow181.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow182.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow183.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow184.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow185.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow186.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow187.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow188.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow189.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow190.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow191.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow192.row]]
  theta := HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell010.theta
  kind := .high
  bindings := by
    intro v k
    fin_cases v <;> fin_cases k
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell010.checked173
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell010.checked174
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell010.checked175
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell010.checked176
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell010.checked177
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell010.checked178
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell010.checked179
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell010.checked180
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell010.checked181
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell010.checked182
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell010.checked183
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell010.checked184
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell010.checked185
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell010.checked186
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell010.checked187
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell010.checked188
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell010.checked189
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell010.checked190
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell010.checked191
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell010.checked192
  rowChecks := by
    intro v k
    fin_cases v <;> fin_cases k
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow173.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow174.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow175.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow176.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow177.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow178.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow179.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow180.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow181.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow182.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow183.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow184.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow185.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow186.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow187.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow188.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow189.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow190.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow191.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow192.checked
  sameTheta := by
    intro v
    fin_cases v <;> rfl
  sameKind := by
    intro v
    fin_cases v <;> rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow
open HlawkaSchatten.AboveExponent.Checks.Support
/-- Original cell 11: every one of its 10 vertices and both literal knots. -/
def lowCellPayload011 : LowCellPayload where
  vertexCount := 10
  parameters := ![HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell011.params0, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell011.params1, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell011.params2, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell011.params3, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell011.params4, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell011.params5, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell011.params6, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell011.params7, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell011.params8, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell011.params9]
  rows := ![![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow193.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow194.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow195.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow196.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow197.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow198.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow199.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow200.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow201.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow202.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow203.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow204.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow205.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow206.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow207.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow208.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow209.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow210.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow211.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow212.row]]
  theta := HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell011.theta
  kind := .high
  bindings := by
    intro v k
    fin_cases v <;> fin_cases k
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell011.checked193
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell011.checked194
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell011.checked195
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell011.checked196
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell011.checked197
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell011.checked198
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell011.checked199
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell011.checked200
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell011.checked201
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell011.checked202
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell011.checked203
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell011.checked204
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell011.checked205
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell011.checked206
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell011.checked207
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell011.checked208
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell011.checked209
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell011.checked210
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell011.checked211
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell011.checked212
  rowChecks := by
    intro v k
    fin_cases v <;> fin_cases k
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow193.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow194.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow195.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow196.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow197.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow198.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow199.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow200.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow201.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow202.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow203.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow204.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow205.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow206.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow207.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow208.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow209.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow210.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow211.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow212.checked
  sameTheta := by
    intro v
    fin_cases v <;> rfl
  sameKind := by
    intro v
    fin_cases v <;> rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow
open HlawkaSchatten.AboveExponent.Checks.Support
/-- Original cell 12: every one of its 6 vertices and both literal knots. -/
def lowCellPayload012 : LowCellPayload where
  vertexCount := 6
  parameters := ![HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell012.params0, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell012.params1, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell012.params2, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell012.params3, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell012.params4, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell012.params5]
  rows := ![![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow213.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow214.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow215.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow216.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow217.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow218.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow219.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow220.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow221.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow222.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow223.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow224.row]]
  theta := HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell012.theta
  kind := .high
  bindings := by
    intro v k
    fin_cases v <;> fin_cases k
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell012.checked213
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell012.checked214
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell012.checked215
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell012.checked216
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell012.checked217
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell012.checked218
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell012.checked219
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell012.checked220
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell012.checked221
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell012.checked222
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell012.checked223
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell012.checked224
  rowChecks := by
    intro v k
    fin_cases v <;> fin_cases k
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow213.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow214.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow215.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow216.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow217.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow218.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow219.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow220.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow221.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow222.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow223.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow224.checked
  sameTheta := by
    intro v
    fin_cases v <;> rfl
  sameKind := by
    intro v
    fin_cases v <;> rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow
open HlawkaSchatten.AboveExponent.Checks.Support
/-- Original cell 13: every one of its 8 vertices and both literal knots. -/
def lowCellPayload013 : LowCellPayload where
  vertexCount := 8
  parameters := ![HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell013.params0, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell013.params1, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell013.params2, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell013.params3, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell013.params4, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell013.params5, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell013.params6, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell013.params7]
  rows := ![![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow225.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow226.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow227.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow228.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow229.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow230.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow231.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow232.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow233.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow234.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow235.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow236.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow237.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow238.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow239.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow240.row]]
  theta := HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell013.theta
  kind := .whole
  bindings := by
    intro v k
    fin_cases v <;> fin_cases k
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell013.checked225
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell013.checked226
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell013.checked227
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell013.checked228
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell013.checked229
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell013.checked230
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell013.checked231
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell013.checked232
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell013.checked233
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell013.checked234
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell013.checked235
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell013.checked236
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell013.checked237
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell013.checked238
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell013.checked239
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell013.checked240
  rowChecks := by
    intro v k
    fin_cases v <;> fin_cases k
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow225.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow226.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow227.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow228.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow229.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow230.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow231.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow232.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow233.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow234.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow235.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow236.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow237.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow238.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow239.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow240.checked
  sameTheta := by
    intro v
    fin_cases v <;> rfl
  sameKind := by
    intro v
    fin_cases v <;> rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow
open HlawkaSchatten.AboveExponent.Checks.Support
/-- Original cell 14: every one of its 10 vertices and both literal knots. -/
def lowCellPayload014 : LowCellPayload where
  vertexCount := 10
  parameters := ![HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell014.params0, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell014.params1, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell014.params2, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell014.params3, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell014.params4, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell014.params5, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell014.params6, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell014.params7, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell014.params8, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell014.params9]
  rows := ![![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow241.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow242.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow243.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow244.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow245.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow246.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow247.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow248.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow249.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow250.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow251.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow252.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow253.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow254.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow255.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow256.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow257.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow258.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow259.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow260.row]]
  theta := HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell014.theta
  kind := .whole
  bindings := by
    intro v k
    fin_cases v <;> fin_cases k
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell014.checked241
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell014.checked242
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell014.checked243
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell014.checked244
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell014.checked245
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell014.checked246
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell014.checked247
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell014.checked248
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell014.checked249
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell014.checked250
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell014.checked251
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell014.checked252
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell014.checked253
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell014.checked254
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell014.checked255
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell014.checked256
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell014.checked257
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell014.checked258
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell014.checked259
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell014.checked260
  rowChecks := by
    intro v k
    fin_cases v <;> fin_cases k
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow241.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow242.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow243.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow244.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow245.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow246.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow247.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow248.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow249.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow250.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow251.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow252.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow253.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow254.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow255.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow256.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow257.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow258.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow259.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow260.checked
  sameTheta := by
    intro v
    fin_cases v <;> rfl
  sameKind := by
    intro v
    fin_cases v <;> rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow
open HlawkaSchatten.AboveExponent.Checks.Support
/-- Original cell 15: every one of its 10 vertices and both literal knots. -/
def lowCellPayload015 : LowCellPayload where
  vertexCount := 10
  parameters := ![HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015.params0, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015.params1, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015.params2, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015.params3, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015.params4, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015.params5, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015.params6, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015.params7, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015.params8, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015.params9]
  rows := ![![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow261.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow262.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow263.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow264.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow265.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow266.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow267.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow268.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow269.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow270.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow271.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow272.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow273.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow274.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow275.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow276.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow277.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow278.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow279.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow280.row]]
  theta := HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015.theta
  kind := .whole
  bindings := by
    intro v k
    fin_cases v <;> fin_cases k
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015.checked261
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015.checked262
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015.checked263
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015.checked264
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015.checked265
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015.checked266
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015.checked267
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015.checked268
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015.checked269
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015.checked270
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015.checked271
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015.checked272
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015.checked273
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015.checked274
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015.checked275
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015.checked276
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015.checked277
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015.checked278
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015.checked279
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015.checked280
  rowChecks := by
    intro v k
    fin_cases v <;> fin_cases k
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow261.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow262.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow263.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow264.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow265.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow266.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow267.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow268.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow269.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow270.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow271.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow272.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow273.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow274.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow275.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow276.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow277.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow278.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow279.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow280.checked
  sameTheta := by
    intro v
    fin_cases v <;> rfl
  sameKind := by
    intro v
    fin_cases v <;> rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow
open HlawkaSchatten.AboveExponent.Checks.Support
/-- Original cell 16: every one of its 8 vertices and both literal knots. -/
def lowCellPayload016 : LowCellPayload where
  vertexCount := 8
  parameters := ![HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell016.params0, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell016.params1, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell016.params2, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell016.params3, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell016.params4, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell016.params5, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell016.params6, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell016.params7]
  rows := ![![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow281.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow282.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow283.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow284.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow285.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow286.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow287.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow288.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow289.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow290.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow291.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow292.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow293.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow294.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow295.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow296.row]]
  theta := HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell016.theta
  kind := .whole
  bindings := by
    intro v k
    fin_cases v <;> fin_cases k
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell016.checked281
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell016.checked282
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell016.checked283
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell016.checked284
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell016.checked285
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell016.checked286
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell016.checked287
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell016.checked288
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell016.checked289
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell016.checked290
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell016.checked291
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell016.checked292
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell016.checked293
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell016.checked294
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell016.checked295
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell016.checked296
  rowChecks := by
    intro v k
    fin_cases v <;> fin_cases k
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow281.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow282.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow283.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow284.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow285.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow286.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow287.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow288.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow289.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow290.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow291.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow292.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow293.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow294.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow295.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow296.checked
  sameTheta := by
    intro v
    fin_cases v <;> rfl
  sameKind := by
    intro v
    fin_cases v <;> rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow
open HlawkaSchatten.AboveExponent.Checks.Support
/-- Original cell 17: every one of its 8 vertices and both literal knots. -/
def lowCellPayload017 : LowCellPayload where
  vertexCount := 8
  parameters := ![HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell017.params0, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell017.params1, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell017.params2, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell017.params3, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell017.params4, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell017.params5, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell017.params6, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell017.params7]
  rows := ![![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow297.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow298.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow299.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow300.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow301.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow302.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow303.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow304.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow305.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow306.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow307.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow308.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow309.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow310.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow311.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow312.row]]
  theta := HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell017.theta
  kind := .whole
  bindings := by
    intro v k
    fin_cases v <;> fin_cases k
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell017.checked297
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell017.checked298
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell017.checked299
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell017.checked300
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell017.checked301
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell017.checked302
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell017.checked303
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell017.checked304
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell017.checked305
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell017.checked306
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell017.checked307
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell017.checked308
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell017.checked309
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell017.checked310
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell017.checked311
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell017.checked312
  rowChecks := by
    intro v k
    fin_cases v <;> fin_cases k
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow297.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow298.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow299.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow300.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow301.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow302.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow303.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow304.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow305.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow306.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow307.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow308.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow309.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow310.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow311.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow312.checked
  sameTheta := by
    intro v
    fin_cases v <;> rfl
  sameKind := by
    intro v
    fin_cases v <;> rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow
open HlawkaSchatten.AboveExponent.Checks.Support
/-- Original cell 18: every one of its 6 vertices and both literal knots. -/
def lowCellPayload018 : LowCellPayload where
  vertexCount := 6
  parameters := ![HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell018.params0, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell018.params1, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell018.params2, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell018.params3, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell018.params4, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell018.params5]
  rows := ![![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow313.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow314.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow315.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow316.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow317.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow318.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow319.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow320.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow321.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow322.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow323.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow324.row]]
  theta := HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell018.theta
  kind := .whole
  bindings := by
    intro v k
    fin_cases v <;> fin_cases k
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell018.checked313
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell018.checked314
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell018.checked315
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell018.checked316
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell018.checked317
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell018.checked318
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell018.checked319
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell018.checked320
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell018.checked321
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell018.checked322
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell018.checked323
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell018.checked324
  rowChecks := by
    intro v k
    fin_cases v <;> fin_cases k
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow313.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow314.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow315.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow316.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow317.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow318.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow319.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow320.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow321.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow322.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow323.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow324.checked
  sameTheta := by
    intro v
    fin_cases v <;> rfl
  sameKind := by
    intro v
    fin_cases v <;> rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow
open HlawkaSchatten.AboveExponent.Checks.Support
/-- Original cell 19: every one of its 10 vertices and both literal knots. -/
def lowCellPayload019 : LowCellPayload where
  vertexCount := 10
  parameters := ![HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell019.params0, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell019.params1, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell019.params2, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell019.params3, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell019.params4, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell019.params5, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell019.params6, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell019.params7, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell019.params8, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell019.params9]
  rows := ![![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow325.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow326.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow327.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow328.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow329.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow330.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow331.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow332.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow333.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow334.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow335.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow336.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow337.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow338.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow339.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow340.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow341.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow342.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow343.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow344.row]]
  theta := HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell019.theta
  kind := .whole
  bindings := by
    intro v k
    fin_cases v <;> fin_cases k
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell019.checked325
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell019.checked326
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell019.checked327
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell019.checked328
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell019.checked329
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell019.checked330
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell019.checked331
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell019.checked332
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell019.checked333
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell019.checked334
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell019.checked335
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell019.checked336
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell019.checked337
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell019.checked338
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell019.checked339
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell019.checked340
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell019.checked341
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell019.checked342
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell019.checked343
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell019.checked344
  rowChecks := by
    intro v k
    fin_cases v <;> fin_cases k
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow325.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow326.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow327.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow328.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow329.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow330.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow331.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow332.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow333.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow334.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow335.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow336.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow337.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow338.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow339.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow340.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow341.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow342.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow343.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow344.checked
  sameTheta := by
    intro v
    fin_cases v <;> rfl
  sameKind := by
    intro v
    fin_cases v <;> rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow
open HlawkaSchatten.AboveExponent.Checks.Support
/-- Original cell 20: every one of its 8 vertices and both literal knots. -/
def lowCellPayload020 : LowCellPayload where
  vertexCount := 8
  parameters := ![HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020.params0, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020.params1, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020.params2, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020.params3, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020.params4, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020.params5, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020.params6, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020.params7]
  rows := ![![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow345.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow346.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow347.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow348.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow349.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow350.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow351.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow352.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow353.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow354.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow355.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow356.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow357.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow358.row], ![HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow359.row, HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow360.row]]
  theta := HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020.theta
  kind := .whole
  bindings := by
    intro v k
    fin_cases v <;> fin_cases k
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020.checked345
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020.checked346
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020.checked347
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020.checked348
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020.checked349
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020.checked350
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020.checked351
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020.checked352
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020.checked353
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020.checked354
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020.checked355
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020.checked356
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020.checked357
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020.checked358
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020.checked359
    · exact HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020.checked360
  rowChecks := by
    intro v k
    fin_cases v <;> fin_cases k
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow345.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow346.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow347.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow348.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow349.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow350.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow351.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow352.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow353.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow354.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow355.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow356.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow357.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow358.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow359.checked
    · exact HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow360.checked
  sameTheta := by
    intro v
    fin_cases v <;> rfl
  sameKind := by
    intro v
    fin_cases v <;> rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow


