-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.GsFr.hm_symm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T12:34:41.697058+00:00
-- url     : https://prove2.me/submissions/9524efb9-16c5-40a7-8510-51b859093b4d

import Definitions.hex_68.hex_23.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_IsotropicSubspaceEqPrimed
import Definitions.hex_a9.hex_91.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_HmSelfRe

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
variable {m : ℕ} (H : Matrix (Fin m) (Fin m) ℂ)
namespace PI.UnitaryGroupMassFormula.GsFr
theorem _root_.solution (hH : Hᴴ = H) (x y : Fin m → ℂ) : herm H y x = star (herm H x y) := by
  have hij : ∀ i j, H j i = star (H i j) := fun i j => by
    have := congrFun (congrFun hH j) i
    simpa [Matrix.conjTranspose_apply] using this.symm
  simp only [herm, dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul', star_star, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  rw [hij]
  ring
end PI.UnitaryGroupMassFormula.GsFr
