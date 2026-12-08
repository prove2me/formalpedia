-- Prove2me | solution 3 for PI.UnitaryGroupMassFormula.QmBorderES.skip_one_eq_succAbove
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:35:06.461143+00:00
-- url     : https://prove2.me/submissions/19403d37-5790-4e44-9fb9-9ee22b1be486

import Definitions.hex_13.hex_7c.Def_Formalism_PeriodIntegrals_QmBorderES
import Definitions.hex_c0.hex_24.Def_Formalism_PeriodIntegrals_QmColExp
import Definitions.hex_2b.hex_58.Def_Formalism_PeriodIntegrals_QmRowExp
import Definitions.hex_26.hex_27.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_QuantumDetHighestWeightHolds
import Definitions.hex_39.hex_eb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BorderSignIdentity_SkipOneEqSuccAbove
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Formalism.REAL
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.QmBorderES
theorem solution {t : ℕ} (i : Fin (t + 1)) (j : Fin t) : PI.skip1 i j = i.succAbove j := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold PI.skip1; try unfold i.succAbove; first | rfl | omega | ring | norm_num | simp_all | grind)
