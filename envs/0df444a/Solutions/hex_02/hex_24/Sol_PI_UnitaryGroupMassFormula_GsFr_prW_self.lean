-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.GsFr.prW_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:32:14.740698+00:00
-- url     : https://prove2.me/submissions/c3678065-1e39-4d35-989e-44f908689543

import Definitions.hex_86.hex_e4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_PhiMulVec
import Definitions.hex_22.hex_2f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_WbPartOfInWb
import Theorems.hex_af.hex_46.Thm_PI_UnitaryGroupMassFormula_GsFr_wbPart_of_inWb
import Theorems.hex_7d.hex_1c.Thm_PI_UnitaryGroupMassFormula_GsFr_hH_ct

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.C6
open Matrix
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
noncomputable section
namespace PI.UnitaryGroupMassFormula.GsFr
open PI.UnitaryGroupMassFormula.DLm.Gram
section loca2
variable {k r : ℕ}
private lemma herm_star_lemma (v w : Fin (2 * r + k + 1) → ℂ) :
    star (herm (Hpk k r) v w) = herm (Hpk k r) w v := by
  unfold herm
  rw [Matrix.star_dotProduct, Matrix.star_mulVec, star_star, hH_ct, Matrix.dotProduct_mulVec]
end loca2
end PI.UnitaryGroupMassFormula.GsFr
end
end

set_option autoImplicit false
open MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.C6
open Matrix
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.GsFr
open PI.UnitaryGroupMassFormula.DLm.Gram
variable {k r : ℕ}
namespace PI.UnitaryGroupMassFormula.GsFr
theorem _root_.solution {z : Fin (2 * r + k + 1) → ℂ} (hz : C2.StdZ k r z) : prW k r z z = 0 := by
  obtain ⟨hzw, hT⟩ := hz
  have hre : herm (Hpk k r) z z = ((-(Tz k r z) : ℝ) : ℂ) := by
    have h1 := herm_star_lemma (k := k) (r := r) z z
    apply Complex.ext
    · simp [Tz]
    · have := congrArg Complex.im h1
      simp only [Complex.star_def, Complex.conj_im] at this
      simp only [Complex.ofReal_im]
      linarith
  have hT' : (Tz k r z : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
  unfold prW
  rw [wbPart_of_inWb hzw, hre, Complex.ofReal_neg, neg_div, div_self hT', neg_one_smul,
    add_neg_cancel]
end PI.UnitaryGroupMassFormula.GsFr
