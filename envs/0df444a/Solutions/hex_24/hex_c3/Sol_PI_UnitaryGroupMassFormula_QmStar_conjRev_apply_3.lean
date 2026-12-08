-- Prove2me | solution 3 for PI.UnitaryGroupMassFormula.QmStar.conjRev_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:38:35.952636+00:00
-- url     : https://prove2.me/submissions/70bfc2fe-6672-47cd-8f12-41f57f6815a3

import Definitions.hex_f6.hex_54.Def_Formalism_PeriodIntegrals_QmStar
import Definitions.hex_97.hex_b1.Def_Formalism_PeriodIntegrals_QmRowForm
import Definitions.hex_26.hex_27.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_QuantumDetHighestWeightHolds
import Definitions.hex_7e.hex_10.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ShiftedGeneratorEqIteSmulAdd
import Definitions.hex_f2.hex_58.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IntegerProductCast_OfFnProdIntCast
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.QmStar
theorem solution {t : ℕ} (σ : Equiv.Perm (Fin t)) (k : Fin t) : conjRev t σ k = (σ k.rev).rev := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold conjRev; try unfold k.rev; try unfold rev; first | rfl | simp_all | ring | omega | grind | aesop)
