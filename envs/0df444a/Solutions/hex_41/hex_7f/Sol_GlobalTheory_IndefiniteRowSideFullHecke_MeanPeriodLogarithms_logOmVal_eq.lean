-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.MeanPeriodLogarithms.logOmVal_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:07:34.080007+00:00
-- url     : https://prove2.me/submissions/1652fcf6-bc08-4822-8a60-747d86fed8e3

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_04.hex_0a.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_IsDiscriminantTwelfthRootOfIdealLattice
import Definitions.hex_c1.hex_8f.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_MeanPeriodLogarithms

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.MeanPeriodLogarithms
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric
namespace GlobalTheory.IndefiniteRowSideFullHecke.MeanPeriodLogarithms
theorem _root_.solution (D : D7) :
    logOmVal D = Real.eulerMascheroniConstant + Real.log (2 * Real.pi / D.host.rdE) - logDerivativeAtOne D := by
  have h : Real.pi / D.host.v = 2 * Real.pi / D.host.rdE := by
    unfold Host.v
    rw [div_div_eq_mul_div, mul_comm]
  unfold logOmVal
  rw [h]
end GlobalTheory.IndefiniteRowSideFullHecke.MeanPeriodLogarithms
