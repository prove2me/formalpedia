-- Prove2me | solution 1 for PI.CntNotIntW.cj_frFac
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:21:06.392147+00:00
-- url     : https://prove2.me/submissions/5b84cdec-f1da-4dd1-9340-4a39c6acf8e1

import Mathlib
import Definitions.hex_75.hex_32.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountNonIntegrality_Development
import Definitions.hex_34.hex_96.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountNonIntegrality_RingInverseMulEquiv
import Theorems.hex_e7.hex_24.Thm_PI_CntNotIntW_ringInverse_mulEquiv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.CntNotIntW
open NumberField Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.CntLocal
open Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace PI.CntNotIntW
theorem _root_.solution (D : Formalism.BasicNotions.D7) (δ : ∀ p : PlF D, (D.s.atP p).Fp) (p : PlF D) (a : Fin (D.R.rS + 1)) :
    (D.s.atP p).cj (frFac δ p a) = frFac δ p a := by
  unfold frFac
  rw [show ∀ x, (D.s.atP p).cj (Ring.inverse x) = Ring.inverse ((D.s.atP p).cj x) from
    fun x => ringInverse_mulEquiv (D.s.atP p).cj.toMulEquiv x]
  rw [map_pow, map_mul, AlgEquiv.commutes, (D.s.atP p).cj_ιE, map_ratCast]
end PI.CntNotIntW
