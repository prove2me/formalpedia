-- Prove2me | solution 1 for WlocSk.UnitaryGroupBasics.col_of_left_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T15:25:18.552562+00:00
-- url     : https://prove2.me/submissions/a179bf4c-4e1d-4c9d-86c4-644ec588df05

import Definitions.hex_67.hex_1d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_SettingBlocks
import Definitions.hex_d0.hex_d5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_HCReprodM
import Definitions.hex_30.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_ColOfLeftInv
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_b3.hex_f3.Thm_Formalism_MainNotions_LeviCoordinates_BData_subst
import Theorems.hex_75.hex_50.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_InLieN_zero
import Theorems.hex_17.hex_7b.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_zero
import Theorems.hex_ac.hex_09.Thm_Formalism_NormUnitaryCountingLemmas_CoefficientBoundLemmas_key
import Theorems.hex_8d.hex_d0.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S
noncomputable section
open WlocSk WlocSk.UnitaryGroupBasics
variable {k r : ℕ}
namespace WlocSk.UnitaryGroupBasics
theorem _root_.solution {g g' : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ}
    (hg : col k r g) (hm : g' * g = 1) : col k r g' := by
  have key : ∀ n : ℕ, ∀ i j : Fin (2 * r + k + 1), j.val < n → j.val ≤ r + k →
      (j.val ≤ i.val ∨ r ≤ i.val) → g' i j = if i = j then 1 else 0 := by
    intro n
    induction n with
    | zero => intro i j h; omega
    | succ n ih =>
      intro i j hjn hj hi
      have e := congrFun (congrFun hm i) j
      rw [Matrix.mul_apply, Finset.sum_eq_single j] at e
      · rw [hg j j hj (by omega), if_pos rfl, mul_one] at e
        rw [e, Matrix.one_apply]
      · intro m _ hmj
        by_cases hmc : j.val ≤ m.val ∨ r ≤ m.val
        · rw [hg m j hj hmc, if_neg hmj, mul_zero]
        · push Not at hmc
          have hne : i ≠ m := by
            intro e
            subst e
            omega
          rw [ih i m (by omega) (by omega) (by omega), if_neg hne, zero_mul]
      · intro hj'
        exact absurd (Finset.mem_univ j) hj'
  intro i j hj hi
  exact key (j.val + 1) i j (by omega) hj hi
end WlocSk.UnitaryGroupBasics
