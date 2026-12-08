-- Prove2me | solution 3 for GlobalTheory.ColPeriodCompare.wts_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:40:54.417609+00:00
-- url     : https://prove2.me/submissions/a0cf9da6-4a99-4841-a080-ec37577452c0

import Mathlib
import Definitions.hex_19.hex_58.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_HostFacts
import Definitions.hex_7e.hex_71.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_BadPrimesPeriodBound
import Definitions.hex_10.hex_4a.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_ColumnAvoidanceConditions
import Definitions.hex_3e.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseFieldsDefiniteLaws
import Definitions.hex_dd.hex_31.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ChainCompatibleTwistTransport
import Definitions.hex_64.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ChainWideTwistTransport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ColPeriodCompare
open NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke
theorem solution (D : D7) (EX : ErrX D) : BadPrimesPeriodBound.recWts EX = ColumnAvoidanceConditions.wtsOf D EX := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold BadPrimesPeriodBound.recWts; try unfold ColumnAvoidanceConditions.wtsOf; first | rfl | ring | abel | norm_num | simp_all | grind)
