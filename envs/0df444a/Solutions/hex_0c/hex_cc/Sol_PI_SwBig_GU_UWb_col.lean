-- Prove2me | solution 1 for PI.SwBig.GU.UWb_col
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:32:17.335132+00:00
-- url     : https://prove2.me/submissions/2fba6f8d-dce2-4736-9a3e-b4d6b666a126

import Mathlib
import Definitions.hex_fc.hex_3c.Def_Formalism_PeriodIntegrals_LongWeylElementSquare
import Definitions.hex_cd.hex_e9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GaussianUniqueness_MulMApply
import Definitions.hex_c4.hex_f4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GaussianUniqueness_GaussUniqMain
import Theorems.hex_43.hex_eb.Thm_PI_SwBig_GU_mulVec_bvec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open PI PI.SwBig PI.SwBig.GU
variable {k r : ℕ}
namespace PI.SwBig.GU
theorem _root_.solution {m : Mat k r} (hm : m ∈ UWb k r) (x y : Fin (2 * r + k + 1)) (hy : lv k r y ≠ r) :
    m x y = (1 : Mat k r) x y := by
  have key : ∀ i, m *ᵥ PI.SwBig.bvec i = PI.SwBig.bvec i → m x i = (1 : PI.SwBig.Mat k r) x i := by
    intro i hi
    have h := congrFun hi x
    rw [mulVec_bvec] at h
    rw [h, Matrix.one_apply]
    simp [PI.SwBig.bvec, Pi.single_apply]
  obtain ⟨_, hfix⟩ := hm
  by_cases h1 : y.val < r
  · have e : PI.SwBig.eI k r ⟨y.val, h1⟩ = y := Fin.ext rfl
    have h := key _ (hfix ⟨y.val, h1⟩).1
    rwa [e] at h
  · have h2 : r + k < y.val := by
      by_contra h2
      apply hy
      unfold lv
      rw [if_neg h1, if_pos (show y.val ≤ r + k by omega)]
    have hyl := y.isLt
    have hlt : 2 * r + k - y.val < r := by omega
    have e : PI.SwBig.esI k r ⟨2 * r + k - y.val, hlt⟩ = y :=
      Fin.ext (by show 2 * r + k - (2 * r + k - y.val) = y.val; omega)
    have h := key _ (hfix ⟨2 * r + k - y.val, hlt⟩).2
    rwa [e] at h
end PI.SwBig.GU
