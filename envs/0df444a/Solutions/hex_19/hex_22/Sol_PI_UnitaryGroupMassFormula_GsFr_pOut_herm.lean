-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.GsFr.pOut_herm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:35:35.927139+00:00
-- url     : https://prove2.me/submissions/d3d03d5e-59cc-477a-8906-a37ec414e45b

import Definitions.hex_68.hex_23.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_IsotropicSubspaceEqPrimed
import Definitions.hex_a9.hex_91.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_HmSelfRe
import Theorems.hex_32.hex_cc.Thm_PI_UnitaryGroupMassFormula_GsFr_hm_sub_r
import Theorems.hex_76.hex_3b.Thm_PI_UnitaryGroupMassFormula_GsFr_hm_smul_r

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.C6
open Matrix
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.GsFr
open PI.UnitaryGroupMassFormula.DLm.Gram
variable {k r : ℕ}
namespace PI.UnitaryGroupMassFormula.GsFr
theorem _root_.solution (u z v : Fin (2 * r + k + 1) → ℂ) :
    herm (Hpk k r) u (pOut k r z v) =
      herm (Hpk k r) u v - star (herm (Hpk k r) v z / herm (Hpk k r) z z) * herm (Hpk k r) u z := by
  unfold pOut
  rw [hm_sub_r, hm_smul_r]
end PI.UnitaryGroupMassFormula.GsFr
