-- Prove2me | solution 1 for Formalism.L2.SG.Pf.AllRowsFin.val_hat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T02:45:47.246485+00:00
-- url     : https://prove2.me/submissions/5c0fb3a0-cc02-4ce7-b8d5-3304e612fd25

import Mathlib
import Definitions.hex_5d.hex_26.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsRhoX
import Definitions.hex_a8.hex_f2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsConv
import Definitions.hex_16.hex_08.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsFin
import Theorems.hex_b3.hex_14.Thm_Formalism_L2_SG_Pf_AllRowsFin_V_ne
import Theorems.hex_f1.hex_f4.Thm_Formalism_L2_SG_Pf_AllRowsFin_rho_sec
import Theorems.hex_c3.hex_6e.Thm_Formalism_L2_SG_Pf_AllRowsRhoX_rhoX_eq_one_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.AllRowsFin
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.RowDict Formalism.L2.SG.AllRowsOf Formalism.MainNotions.ArithmeticCylinders
  Formalism.L2.SG.Pf.unitaryCongruence Formalism.L2.SG.Pf.AllRowsRhoX Formalism.L2.SG.Pf.AllRowsConv
variable {D : D7} (X : HidaSetting D)
variable {X} (hS : Function.Surjective (rhoX X))
include hS
namespace Formalism.L2.SG.Pf.AllRowsFin
theorem _root_.solution {f : X.B.I.Gf → ℂ} (hf : BiInv X f) (x : KSub X.B.I) :
    f x = hat hS f (rhoX X x) / (V X : ℂ) := by
  unfold hat
  have hk' : (((sec hS (rhoX X x))⁻¹ * x : KSub X.B.I) : X.B.I.Gf) ∈ X.B.I.Kg X.B.g :=
    (rhoX_eq_one_iff X _).1 (by rw [map_mul, map_inv, rho_sec, inv_mul_cancel])
  have e : (x : X.B.I.Gf) =
      (sec hS (rhoX X x) : X.B.I.Gf) * (((sec hS (rhoX X x))⁻¹ * x : KSub X.B.I) : X.B.I.Gf) := by
    push_cast
    group
  rw [e, hf.2.1 _ _ hk', mul_div_cancel_left₀ _ (V_ne X)]
end Formalism.L2.SG.Pf.AllRowsFin
