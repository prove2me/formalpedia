-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.DLm.NBk.nb_uMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:42:04.747078+00:00
-- url     : https://prove2.me/submissions/88141495-819f-43d5-a192-4523aa4592d0

import Definitions.hex_20.hex_89.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_PFibreBoundVDefs
import Definitions.hex_99.hex_51.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_PFibreBoundV
import Theorems.hex_c3.hex_cc.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_nb_ee
import Theorems.hex_c3.hex_43.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_nb_we
import Theorems.hex_a5.hex_26.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_herm_Hpk_of_inWb_eq_sum_wI
import Theorems.hex_b5.hex_c5.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_herm_esI
import Theorems.hex_d5.hex_29.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_mulVec_bvec
import Theorems.hex_ef.hex_22.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_nb_z_eI
import Theorems.hex_9f.hex_98.Thm_PI_UnitaryGroupMassFormula_DLm_NBk_nb_z_wI
import Theorems.hex_24.hex_17.Thm_Formalism_QuantumDeterminants_BruhatBigCell_mulVec_bvec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.C6
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.DLm
open PI.UnitaryGroupMassFormula.DLm.NBk
variable {k r : ℕ}
variable (Bm : Matrix (Fin r) (Fin (k + 1)) ℂ) (S : Matrix (Fin r) (Fin r) ℂ)
namespace PI.UnitaryGroupMassFormula.DLm.NBk
theorem _root_.solution {z : Fin (2 * r + k + 1) → ℂ} (hz : C2.StdZ k r z) (hB : Bm *ᵥ zW k r z = 0) :
    C2.uMap k r z (unipotentBlockMatrix k r Bm S) = 1 := by
  obtain ⟨hzW, hT⟩ := hz
  have hne : herm (Hpk k r) z z ≠ 0 := by
    intro h0
    simp only [Formalism.QuantumDeterminants.Tz, h0, Complex.zero_re, neg_zero, lt_self_iff_false] at hT
  ext a b
  have ha' := a.isLt
  have hb' := b.isLt
  rw [Matrix.one_apply]
  simp only [C2.uMap]
  by_cases ha : a.val < r
  · rw [dif_pos ha, herm_esI]
    by_cases hb : b.val < r
    · simp only [fvec, dif_pos hb, mulVec_bvec, nb_ee]
      by_cases hab : a = b
      · subst hab; simp
      · rw [if_neg hab, if_neg]
        intro h; exact hab (Fin.ext (by simpa using congrArg Fin.val h))
    · simp only [fvec, dif_neg hb, nb_z_eI Bm S hzW, hB, Pi.zero_apply]
      rw [if_neg]
      intro h; apply hb; rw [← h]; exact ha
  · rw [dif_neg ha, herm_Hpk_of_inWb_eq_sum_wI hzW (unipotentBlockMatrix k r Bm S *ᵥ fvec k r z b)]
    by_cases hb : b.val < r
    · simp only [fvec, dif_pos hb, mulVec_bvec, nb_we, mul_zero, Finset.sum_const_zero, zero_div]
      rw [if_neg]
      intro h; apply ha; rw [h]; exact hb
    · simp only [fvec, dif_neg hb, nb_z_wI Bm S hzW]
      rw [← herm_Hpk_of_inWb_eq_sum_wI hzW z, div_self hne, if_pos]
      exact Fin.ext (by omega)
end PI.UnitaryGroupMassFormula.DLm.NBk
