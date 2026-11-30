-- Prove2me | solution 1 for P2M_RH_Formalism_L2_Th1_D_lubin_tate_log_is_artin_hasse_de1a286784e651ea
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:09:38.696144+00:00
-- url     : https://prove2.me/submissions/2c565027-16e7-4b34-a9ee-9157d8623de0

import Definitions.hex_ff.hex_58.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KurComplete
import Definitions.hex_d3.hex_4d.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_StatementF
import Definitions.hex_70.hex_c2.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_FinalC
import Definitions.hex_25.hex_56.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_SecondLevelOfNormHolds
import Definitions.hex_0a.hex_2d.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_ComplexMultiplicationFieldData
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_fe.hex_f2.Thm_Formalism_L2_Th1_A_CubeR_mem_range
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Finset
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.D
open Formalism.DworkPowerSeriesWeights (Integral)
open Formalism.InvariantFactorPaths.G7 (lgF at1 Simeq cob UnrOK IsLawOfLog)
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension cW wpNum wpDen uSer)
namespace Formalism.L2.Th1.D
theorem _root_.solution : LtLogIsLgF := by
  intro K _ l hl
  ext n
  unfold Formalism.L2.Th1.CM.ltLog lgF
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  have h1 : 1 < l ^ 2 := by nlinarith
  split_ifs with h
  · have hs := Nat.find_spec h
    rw [Finset.sum_eq_single (Nat.find h)]
    · rw [if_pos hs]
    · intro j _ hj
      rw [if_neg]
      intro hj'
      exact hj (Nat.pow_right_injective h1 (hj'.symm.trans hs))
    · intro hn
      exfalso
      apply hn
      rw [Finset.mem_range]
      have h2 : Nat.find h < (l ^ 2) ^ Nat.find h := Nat.lt_pow_self h1
      exact Nat.lt_succ_of_lt (lt_of_lt_of_eq h2 hs.symm)
  · symm
    apply Finset.sum_eq_zero
    intro j _
    rw [if_neg]
    intro hj
    exact h ⟨j, hj⟩
end Formalism.L2.Th1.D
