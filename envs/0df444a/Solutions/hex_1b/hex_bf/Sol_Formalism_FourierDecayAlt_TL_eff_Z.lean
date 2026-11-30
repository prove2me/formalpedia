-- Prove2me | solution 1 for Formalism.FourierDecayAlt.TL.eff_Z
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T11:46:47.615374+00:00
-- url     : https://prove2.me/submissions/1d9ff156-4db6-4403-8d6b-fb97852b5f25

import Definitions.hex_52.hex_b7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FnComm
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_d4.hex_de.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CommuteAvrBvrOfCommuteSiteOps
import Theorems.hex_cd.hex_d0.Thm_Formalism_FourierDecayAlt_TL_vecP
import Theorems.hex_f0.hex_fe.Thm_Formalism_FourierDecayAlt_TL_vecM
import Theorems.hex_f4.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_zero
import Theorems.hex_76.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.TL
open Matrix Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.P.RuleGD
variable {A : Type} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] {r : ℕ}
namespace Formalism.FourierDecayAlt.TL
theorem _root_.solution (L : LevelData A r) : Eff L (cZ L) 0 0 := by
  have hfix : ∀ x, x * L.ζ = L.ζ * x → cZ L x = x := fun x hx => by
    show L.ζi * x * L.ζ = x
    rw [mul_assoc, hx, ← mul_assoc, L.ζi_ζ, one_mul]
  have hal : ∀ z, cZ L (algebraMap ℂ A z) = algebraMap ℂ A z := fun z => hfix _ (Algebra.commutes z L.ζ)
  have hf : ∀ x ∈ L.fns, cZ L x = x := fun x hx => hfix _ (L.fns_comm x hx L.ζ (by simp))
  have hp : ∀ l, cZ L (L.p l) = L.p l + algebraMap ℂ A 0 := by
    intro l
    simp only [map_zero, add_zero]
    exact hfix _ (L.p_ζ l)
  have hpb : ∀ l, cZ L (L.pb l) = L.pb l + algebraMap ℂ A 0 := by
    intro l
    simp only [map_zero, add_zero]
    exact hfix _ (L.pb_ζ l)
  exact ⟨hal, hf, fun Y => vecP L (cZ L) 0 hal hp hf Y, fun Y => vecM L (cZ L) 0 hal hpb hf Y⟩
end Formalism.FourierDecayAlt.TL
