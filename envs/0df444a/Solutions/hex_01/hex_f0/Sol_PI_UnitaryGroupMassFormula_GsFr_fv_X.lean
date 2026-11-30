-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.GsFr.fv_X
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T14:30:54.873746+00:00
-- url     : https://prove2.me/submissions/c12f1e8e-bb11-4f55-9e9c-0feec83c6522

import Definitions.hex_a9.hex_e1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_GsFramesOfLoc
import Definitions.hex_f9.hex_70.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_XiHermitianCofactorDet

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
theorem _root_.solution (z : Fin (2 * r + k + 1) → ℂ) (b : Fin (r + 1)) (hb : b ≠ Fin.last r) : fvec k r z b ∈ Xsp k r := by
  have hb' : b.val < r := by
    have h1 := b.isLt
    have h2 : b.val ≠ r := fun h => hb (Fin.ext (by rw [h, Fin.val_last]))
    omega
  rw [fvec, dif_pos hb']
  exact Submodule.subset_span ⟨⟨b.val, hb'⟩, rfl⟩
end PI.UnitaryGroupMassFormula.GsFr
