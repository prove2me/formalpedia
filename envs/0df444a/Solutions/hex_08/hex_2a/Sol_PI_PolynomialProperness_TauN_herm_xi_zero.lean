-- Prove2me | solution 1 for PI.PolynomialProperness.TauN.herm_xi_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T05:02:49.266526+00:00
-- url     : https://prove2.me/submissions/bc2569d0-7528-4d23-801f-70cec3f1dbde

import Definitions.hex_8d.hex_b7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PolynomialProperness_TauDefs
import Definitions.hex_3a.hex_b8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermitianFormFlagVector
import Definitions.hex_ed.hex_32.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ConjugationInvarianceEverySetting
import Definitions.hex_ff.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TwoByOneBlock
import Definitions.hex_93.hex_11.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_UnitaryWeylNormalHolds
import Definitions.hex_02.hex_e8.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GNonneg
import Definitions.hex_2f.hex_34.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PolynomialProperness_HermitianXiOrthogonal
import Theorems.hex_6c.hex_ba.Thm_Formalism_FourierDecayAlt_P_B2x3_Hpk_eq
import Theorems.hex_8e.hex_2e.Thm_Formalism_QuantumDeterminants_GBasic_Hpk_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.C2
noncomputable section
open PI PI.PolynomialProperness PI.PolynomialProperness.TauN
namespace PI.PolynomialProperness.TauN
theorem _root_.solution (k r : ℕ) (y : Fin (2 * r + k + 1) → ℂ)
    (hy : ∀ i : Fin (2 * r + k + 1), r + k < i.val → y i = 0) (p : Fin r → ℂ) :
    herm (Hpk k r) y (xiV k r p) = 0 := by
  unfold herm
  simp only [dotProduct]
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : i.val < r
  · have hsig : r + k < (GBasic.sig k r i).val := by
      unfold GBasic.sig
      rw [if_pos (Or.inl hi)]
      show r + k < 2 * r + k - i.val
      omega
    have hz : (Hpk k r *ᵥ y) i = 0 := by
      simp only [Matrix.mulVec, dotProduct, GBasic.Hpk_eq, ite_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, if_true, hy _ hsig, mul_zero]
    rw [hz, mul_zero]
  · have hx : xiV k r p i = 0 := by
      unfold xiV
      rw [dif_neg hi]
    rw [Pi.star_apply, hx, star_zero, zero_mul]
end PI.PolynomialProperness.TauN
