-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.GsFr.ginv_xcofL_esI
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:39:50.59679+00:00
-- url     : https://prove2.me/submissions/ed5dd52e-72fe-4b61-9ce2-c871796a5093

import Definitions.hex_a0.hex_90.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_HermBvecEI
import Definitions.hex_4f.hex_0e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_AdjugateLastEntrySum
import Theorems.hex_26.hex_7a.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_herm_UH
import Theorems.hex_be.hex_6d.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_isUnit_of_uh
import Theorems.hex_c8.hex_ad.Thm_Formalism_QuantumDeterminants_hpkFacts
import Theorems.hex_5a.hex_3c.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_fvec_lt
import Theorems.hex_fc.hex_96.Thm_PI_UnitaryGroupMassFormula_GsFr_adj_row
import Theorems.hex_da.hex_4f.Thm_PI_UnitaryGroupMassFormula_GsFr_fvec_lt
import Theorems.hex_9a.hex_2e.Thm_PI_UnitaryGroupMassFormula_GsFr_herm_bvec_eI
import Theorems.hex_23.hex_ed.Thm_PI_UnitaryGroupMassFormula_GsFr_hm_sum_r
import Theorems.hex_01.hex_0c.Thm_PI_UnitaryGroupMassFormula_GsFr_hm_symm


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
theorem _root_.solution (z z' : Fin (2 * r + k + 1) → ℂ) {y : B.Mat k r} (hy : y ∈ B.GV k r) (a : Fin r) :
    (y⁻¹ *ᵥ xcofL k r z z' y) (esI k r a) = 0 := by
  have hH : (Hpk k r)ᴴ = Hpk k r := (Formalism.QuantumDeterminants.hpkFacts k r).1
  have hu : IsUnit y.det := Formalism.QuantumDeterminants.WeylGroupFacts.isUnit_of_uh hy
  rw [← herm_bvec_eI (y⁻¹ *ᵥ xcofL k r z z' y) a, ← fvec_lt z' a,
    ← Formalism.FourierDecayAlt.P.TwoByOneBlock.herm_UH hy, mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, one_mulVec,
    hm_symm _ hH]
  unfold xcofL
  rw [hm_sum_r]
  have := adj_row (Zhat k r z z' y) ⟨a.val, by omega⟩ (by
    intro h; have := congrArg Fin.val h; simp at this; omega)
  simp only [star_star]
  rw [show (∑ i, (Zhat k r z z' y).adjugate (Fin.last r) i *
      herm (Hpk k r) (y *ᵥ fvec k r z' ⟨a.val, by omega⟩) (fvec k r z i)) = 0 from this, star_zero]
end PI.UnitaryGroupMassFormula.GsFr
