-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.nm_v_mul_ge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T20:54:22.943814+00:00
-- url     : https://prove2.me/submissions/dff40925-2da9-4c77-abd1-b0d3a24fe0f6

import Definitions.hex_93.hex_a7.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_PrimeCastNeZero
import Definitions.hex_b6.hex_6e.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_RationalLowerBounds
import Theorems.hex_9d.hex_60.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_nm_T_nonempty
import Theorems.hex_5b.hex_2b.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_nm_le_v
import Theorems.hex_42.hex_39.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_nm_P_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
variable {K : Type*} [Field K] {R : Subring K} {p : ℕ}
variable (R p)
variable {R p}
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution (h : nm_Hyp R p) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    nm_v R p x + nm_v R p y ≤ nm_v R p (x * y) := by
  have hxy : x * y ≠ 0 := mul_ne_zero hx hy
  have h1 : ∀ q' ∈ rationalLowerBounds R p y, nm_v R p x ≤ nm_v R p (x * y) - q' := by
    rintro q' ⟨a', b', hb', rfl, hP'⟩
    apply csSup_le (nm_T_nonempty h hx)
    rintro q ⟨a, b, hb, rfl, hP⟩
    have h2 := nm_le_v h hxy (Nat.mul_pos hb hb') (nm_P_mul h hP hP')
    have hbR : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
    have hbR' : (b' : ℝ) ≠ 0 := by exact_mod_cast hb'.ne'
    have e : (((a * b' + a' * b : ℤ) : ℝ)) / ((b * b' : ℕ) : ℝ) = (a : ℝ) / b + (a' : ℝ) / b' := by
      push_cast
      field_simp
    rw [e] at h2
    linarith
  have h3 : nm_v R p y ≤ nm_v R p (x * y) - nm_v R p x := by
    apply csSup_le (nm_T_nonempty h hy)
    intro q' hq'
    have := h1 q' hq'
    linarith
  linarith
end Formalism.MainNotions.FormalGroupSystem.Pf
