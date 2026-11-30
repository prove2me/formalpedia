-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.AnisotropicColumnSums.gram
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T03:28:44.933749+00:00
-- url     : https://prove2.me/submissions/173bb7d0-bce9-4639-9c32-329a2ff8f29b

import Definitions.hex_41.hex_47.Def_Formalism_HermitianCurvature_FrameMinor
import Definitions.hex_ba.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorRepresentations
import Definitions.hex_20.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaDDeterminantIdentity
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Definitions.hex_ff.hex_a0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AnisotropicColumnSums
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_14.hex_3f.Thm_Formalism_FourierDecayAlt_P_Qx2_hpk_h

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open Matrix Finset
open scoped ContDiff
noncomputable section
namespace Formalism.FourierDecayAlt.P
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Qr
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace AnisotropicColumnSums
variable {k r : ℕ}
private theorem herm_eq_star_herm_swap (v w : Fin (2 * r + k + 1) → ℂ) :
    herm (Hpk k r) v w = star (herm (Hpk k r) w v) := by
  unfold herm
  rw [Matrix.star_dotProduct, Matrix.star_mulVec, Qx2.hpk_h, ← Matrix.dotProduct_mulVec]
end AnisotropicColumnSums
end Formalism.FourierDecayAlt.P
end
end

set_option autoImplicit false
open Matrix Finset
open scoped ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Qr
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism.FourierDecayAlt.P.AnisotropicColumnSums
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.AnisotropicColumnSums
theorem _root_.solution {x : Fin (2 * r + k + 1) → ℂ} {Bs : Fin k → Fin (2 * r + k + 1) → ℂ}
    (hxx : herm (Hpk k r) x x ≠ 0) (hB : IsFrameOf k r [x] Bs) (j j' : Fin (mdim k r (Fin.last r))) :
    herm (Hpk k r) (bcol k r x Bs j') (bcol k r x Bs j) * nrm k r x j = if j = j' then 1 else 0 := by
  obtain ⟨hBw, hBo, hBx⟩ := hB
  have hx0 : ∀ a, herm (Hpk k r) (Bs a) x = 0 := fun a => hBx a x (List.mem_singleton_self x)
  have hx0' : ∀ a, herm (Hpk k r) x (Bs a) = 0 := fun a => by rw [herm_eq_star_herm_swap, hx0, star_zero]
  have hj : j.val < k + 1 := by
    have := j.isLt
    simp only [mdim, Fin.val_last] at this
    omega
  have hj' : j'.val < k + 1 := by
    have := j'.isLt
    simp only [mdim, Fin.val_last] at this
    omega
  unfold bcol nrm
  by_cases h1 : j.val < k <;> by_cases h2 : j'.val < k
  · rw [dif_pos h2, dif_pos h1, if_pos h1, mul_one, hBo]
    by_cases hjj : j = j'
    · subst hjj
      simp
    · have hne : ¬ j'.val = j.val := fun h => hjj (Fin.ext h.symm)
      simp [hjj, hne]
  · rw [dif_neg h2, dif_pos h1, if_pos h1, mul_one, hx0', if_neg]
    rintro rfl
    exact h2 h1
  · rw [dif_pos h2, dif_neg h1, if_neg h1, hx0, zero_mul, if_neg]
    rintro rfl
    exact h1 h2
  · have hjj : j = j' := by
      ext
      omega
    rw [dif_neg h2, dif_neg h1, if_neg h1, if_pos hjj, mul_inv_cancel₀ hxx]
end Formalism.FourierDecayAlt.P.AnisotropicColumnSums
