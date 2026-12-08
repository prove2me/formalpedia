-- Prove2me | solution 1 for P2M_GlobalTheory_SeeSaw_KUni_mul_inv__5a4976eeb1db
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-08T02:06:41.916582+00:00
-- url     : https://prove2.me/submissions/22204d0b-41ae-46b0-8625-c7bf1b80034b

import Mathlib
import Definitions.hex_a4.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_StabOrd
import Definitions.hex_89.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_ContinuousSplitInv
import Definitions.hex_36.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PsiTContinuous
import Theorems.hex_80.hex_69.Thm_GlobalTheory_SeeSaw_KUni_inv_eq
import Theorems.hex_c3.hex_51.Thm_CovecW_inv_eq
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_95.hex_56.Thm_Formalism_FourierDecayAlt_P_B2x2_inv_eq
import Theorems.hex_a3.hex_2e.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_mp
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_f8.hex_02.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_Orb_inv_eq
import Theorems.hex_42.hex_9e.Thm_PI_PolynomialProperness_GN_inv_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.KJInf Formalism.L2.Forms GlobalTheory.SeeSaw
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.SeeSaw GlobalTheory.SeeSaw.KUni
variable {D : D7} {V : HSp D}
namespace GlobalTheory.SeeSaw.KUni
theorem _root_.solution {G B : Matrix (Fin V.rank) (Fin V.rank) ℂ} (hB : Bᴴ * G * B = 1) : B * B⁻¹ = 1 := by
  rw [inv_eq hB]; exact mul_eq_one_comm.mp hB
end GlobalTheory.SeeSaw.KUni
