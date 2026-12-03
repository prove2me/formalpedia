-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFx4.SX.comm_scalar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T05:20:35.417737+00:00
-- url     : https://prove2.me/submissions/eac1b796-3bf5-46aa-a266-26cbc324b539

import Definitions.hex_ad.hex_14.Def_Formalism_HermitianCurvature_ActualZetaSmooth
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_49.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelLevelMultiplier
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
import Theorems.hex_6a.hex_10.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_rho_ne
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_33.hex_09.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_rho_up
import Theorems.hex_73.hex_d7.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_rho_ne
import Theorems.hex_8f.hex_00.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_xEx_split
import Theorems.hex_96.hex_27.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_prod_shift
import Theorems.hex_aa.hex_5a.Thm_Formalism_FourierDecayAlt_P_Mx6_rho_up
import Theorems.hex_c3.hex_4f.Thm_Formalism_FourierDecayAlt_P_Mx6_xEx_split
import Theorems.hex_04.hex_e5.Thm_Formalism_FourierDecayAlt_P_Mx7_rho_up
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFx4 Formalism.FourierDecayAlt.P.NFx4.SX
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.NF Formalism.REAL Formalism.QuantumDeterminants
noncomputable section
variable {P : M.Par} {A : Type} [Ring A] [StarRing A] [Algebra ℂ A]
namespace Formalism.FourierDecayAlt.P.NFx4.SX
theorem _root_.solution (hP : P.OK) {l j : ℕ} (hl : l ∈ Icc 1 (P.k - 1)) (hj : j ∈ Icc 1 (P.k - 1)) (hjl : j ≠ l)
    {ρ τl τj : M.Ty P} (hτl : M.Up P l ρ τl) (hτj : M.Up P j ρ τj) :
    ∃ c : ℂ, c ≠ 0 ∧
      M.xEx P {l} ρ (-(M.rho P ρ j : ℂ)) * M.xEx P {j} τl (-(M.rho P ρ l : ℂ)) = 0 ∧
      M.xEx P {j} ρ (-(M.rho P ρ l : ℂ)) * M.xEx P {l} τj (-(M.rho P ρ j : ℂ)) = 0 ∧
      M.xEx P {l} ρ (-(M.rho P ρ l : ℂ)) * M.xEx P {j} τl (-(M.rho P ρ j : ℂ)) =
        c * -((M.rho P ρ j - M.rho P ρ l - 1 : ℝ) : ℂ) ∧
      M.xEx P {j} ρ (-(M.rho P ρ j : ℂ)) * M.xEx P {l} τj (-(M.rho P ρ l : ℂ)) =
        c * -((M.rho P ρ j - M.rho P ρ l + 1 : ℝ) : ℂ) := by
  have hli : ∀ i ∈ Icc 1 (P.k - 1), M.rho P τl i = M.rho P ρ i + if i = l then 1 else 0 := fun i hi => rho_up hτl hi
  have hji : ∀ i ∈ Icc 1 (P.k - 1), M.rho P τj i = M.rho P ρ i + if i = j then 1 else 0 := fun i hi => rho_up hτj hi
  set B1 := ∏ i ∈ ((Icc 1 (P.k - 1)).erase j).erase l, (-(M.rho P ρ j : ℂ) + (M.rho P ρ i : ℂ)) with hB1
  set B2 := ∏ i ∈ ((Icc 1 (P.k - 1)).erase l).erase j, (-(M.rho P ρ l : ℂ) + (M.rho P ρ i : ℂ)) with hB2
  have eC := xEx_split l j hj hjl ρ (-(M.rho P ρ l : ℂ))
  have eA := xEx_split j l hl (Ne.symm hjl) ρ (-(M.rho P ρ j : ℂ))
  have e1 := xEx_split j l hl (Ne.symm hjl) τl (-(M.rho P ρ j : ℂ))
  have e2 := xEx_split l j hj hjl τj (-(M.rho P ρ l : ℂ))
  rw [prod_shift (τ := ρ) (fun i hi h1 h2 => by rw [hli i hi, if_neg h2, add_zero])] at e1
  rw [prod_shift (τ := ρ) (fun i hi h1 h2 => by rw [hji i hi, if_neg h2, add_zero])] at e2
  rw [← hB1] at eA e1; rw [← hB2] at eC e2
  rw [hli l hl, if_pos rfl] at e1; rw [hji j hj, if_pos rfl] at e2
  have nB1 : B1 ≠ 0 := by
    rw [hB1]; refine Finset.prod_ne_zero_iff.2 fun i hi => ?_
    simp only [Finset.mem_erase] at hi
    have := rho_ne hP ρ hi.2.2 hj hi.2.1
    intro h; apply this; exact_mod_cast (by linear_combination h : ((M.rho P ρ i : ℝ) : ℂ) = (M.rho P ρ j : ℂ))
  have nB2 : B2 ≠ 0 := by
    rw [hB2]; refine Finset.prod_ne_zero_iff.2 fun i hi => ?_
    simp only [Finset.mem_erase] at hi
    have := rho_ne hP ρ hi.2.2 hl hi.2.1
    intro h; apply this; exact_mod_cast (by linear_combination h : ((M.rho P ρ i : ℝ) : ℂ) = (M.rho P ρ l : ℂ))
  have nd : ((M.rho P ρ j : ℂ) - M.rho P ρ l) ≠ 0 := by
    have := rho_ne hP ρ hj hl hjl
    intro h; apply this; exact_mod_cast (by linear_combination h : ((M.rho P ρ j : ℝ) : ℂ) = (M.rho P ρ l : ℂ))
  refine ⟨((M.rho P ρ j : ℂ) - M.rho P ρ l) * B1 * B2, mul_ne_zero (mul_ne_zero nd nB1) nB2, ?_, ?_, ?_, ?_⟩
  · rw [xEx_split l j hj hjl ρ]; ring
  · rw [xEx_split j l hl (Ne.symm hjl) ρ]; ring
  · rw [eC, e1]; push_cast; ring
  · rw [eA, e2]; push_cast; ring
end Formalism.FourierDecayAlt.P.NFx4.SX
