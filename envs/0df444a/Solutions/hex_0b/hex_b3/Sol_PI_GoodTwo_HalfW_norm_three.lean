-- Prove2me | solution 1 for PI.GoodTwo.HalfW.norm_three
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T18:54:15.275346+00:00
-- url     : https://prove2.me/submissions/581f7a23-b8a0-44cc-83b4-d8c2ddb3dc17

import Definitions.hex_71.hex_f3.Def_Formalism_PeriodIntegrals_GoodTwo
import Definitions.hex_de.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_MulStableIntegral
import Definitions.hex_78.hex_7e.Def_Formalism_EllipticTorsion_EllipticTorsionProofs_Deuring
import Definitions.hex_59.hex_e4.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModJInt
import Definitions.hex_0d.hex_c8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DyadicStableLattices_HalfMain
import Theorems.hex_b9.hex_27.Thm_ReciprocityTheory_ChartRestriction_L1_KE_norm_int_le_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.GoodTwo PI.GoodTwo.HalfW
open Formalism.L2.Th1.CM (HasCMBy omegaK jInv)
open Formalism.L2.Th1.F (scalePair)
namespace PI.GoodTwo.HalfW
theorem _root_.solution : ‖(3 : ℂ_[2])‖ = 1 := by
  have h2 : ‖(3 : ℚ_[2])‖ = 1 := by
    first
      | have e := Padic.eq_padicNorm (p := 2) (3 : ℚ)
        have h3 : padicNorm 2 ((3 : ℕ) : ℚ) = 1 := (padicNorm.nat_eq_one_iff 3).mpr (by norm_num)
        push_cast at e h3
        rw [e, h3]; norm_num
      | have hle : ‖(3 : ℚ_[2])‖ ≤ 1 := by
          have := Padic.norm_int_le_one (p := 2) 3
          push_cast at this; exact this
        have h2n : ‖(2 : ℚ_[2])‖ = 1 / 2 := by
          have := Padic.norm_p (p := 2)
          push_cast at this; rw [this]; norm_num
        have hm : ‖(1 : ℚ_[2])‖ ≤ max ‖(3 : ℚ_[2])‖ ‖(2 : ℚ_[2])‖ := by
          have := IsUltrametricDist.norm_sub_le_max (3 : ℚ_[2]) 2
          norm_num at this ⊢; exact this
        rw [norm_one, h2n] at hm
        have : 1 ≤ ‖(3 : ℚ_[2])‖ := by
          rcases le_max_iff.mp hm with h | h
          · exact h
          · norm_num at h
        exact le_antisymm hle this
  have h1 : ((algebraMap ℚ_[2] (PadicAlgCl 2) 3 : PadicAlgCl 2) : ℂ_[2]) = 3 := by
    rw [map_ofNat]
    exact map_ofNat UniformSpace.Completion.coeRingHom 3
  rw [← h1, PadicComplex.norm_extends, PadicAlgCl.norm_extends, h2]
end PI.GoodTwo.HalfW
