-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln03.Pf.complMax_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T07:44:28.022379+00:00
-- url     : https://prove2.me/submissions/96174668-209f-4d5b-a9e6-1b8bbce3f958

import Definitions.hex_7f.hex_94.Def_Formalism_SharpRestriction_LevelLetterCocycles_TeichOnto
import Definitions.hex_50.hex_c0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_PfComplMax
import Theorems.hex_1b.hex_ab.Thm_Formalism_MainNotions_N_Ln03_Pf_ComplMaxPf_isAdicComplete_of_pow
import Theorems.hex_34.hex_ec.Thm_Formalism_ExponentWindows_E_Prim_GU_pow
import Theorems.hex_0d.hex_a1.Thm_Formalism_ExponentWindows_E_Prim_QQ_pow
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_84.hex_4c.Thm_Formalism_MainNotions_WachCoordinates_Br_Inv1_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln03 Formalism.MainNotions.N.Ln03.Pf
open IsLocalRing
namespace Formalism.MainNotions.N.Ln03.Pf
theorem _root_.solution : ComplMax := by
  intro O _ _ _ p hpm hp0 hc
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  obtain ⟨e, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hp0 hϖ
  have he : 1 ≤ e := by
    rcases Nat.eq_zero_or_pos e with rfl | h
    · exfalso
      rw [pow_zero, mul_one] at hu
      rw [hu] at hpm
      exact (IsLocalRing.mem_maximalIdeal _).1 hpm u.isUnit
    · exact h
  have hIk : ∀ k, Ideal.span {(p : O)} ^ k = maximalIdeal O ^ (e * k) := fun k => by
    rw [hϖ.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.span_singleton_pow, hu, mul_pow, ← pow_mul,
      Ideal.span_singleton_mul_left_unit (u.isUnit.pow k)]
  refine ComplMaxPf.isAdicComplete_of_pow e he (fun k => (hIk k).ge) (fun k => ?_) hc
  rw [hIk k]
  exact Ideal.pow_le_pow_right (Nat.le_mul_of_pos_left k he)
end Formalism.MainNotions.N.Ln03.Pf
