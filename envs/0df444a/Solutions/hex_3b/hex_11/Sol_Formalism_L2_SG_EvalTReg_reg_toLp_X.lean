-- Prove2me | solution 1 for Formalism.L2.SG.EvalTReg.reg_toLp_X
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T00:29:58.307452+00:00
-- url     : https://prove2.me/submissions/40521862-500b-44cf-92f7-e6f7fcd3f517

import Mathlib
import Definitions.hex_e2.hex_30.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_EvalTRph
import Definitions.hex_ce.hex_78.Def_Formalism_LocalToGlobal_IndefiniteReal_SquareIntegrableTransfer
import Definitions.hex_f5.hex_43.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHLeaf
import Definitions.hex_f4.hex_dc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_EvalTReg
import Theorems.hex_15.hex_58.Thm_Formalism_L2_SG_EvalTReg_reg_toLp
import Theorems.hex_3e.hex_79.Thm_Formalism_FrobeniusOrbits_SplitK_fund
import Theorems.hex_32.hex_f9.Thm_Formalism_L2_SG_Pf_gf_secondCountable
import Theorems.hex_d2.hex_59.Thm_Formalism_L2_SG_Pf_muf_right
import Theorems.hex_08.hex_c6.Thm_Formalism_MainNotions_LeviCoordinates_rr_FD_of
import Theorems.hex_b7.hex_05.Thm_Formalism_MainNotions_LeviCoordinates_rr_IsReg_of
import Theorems.hex_e9.hex_80.Thm_Formalism_MainNotions_LeviCoordinates_rr_muA_left
import Theorems.hex_be.hex_d3.Thm_Formalism_MainNotions_LeviCoordinates_rr_muA_right
import Theorems.hex_9f.hex_10.Thm_Formalism_MainNotions_LeviCoordinates_rr_muA_sigmaFinite
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped InnerProductSpace ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.EvalTReg
open Formalism.BasicNotions Formalism.MainNotions.LeviCoordinates Formalism.L2.SG.RowDict Formalism.L2.SG.Pf
variable {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D)
namespace Formalism.L2.SG.EvalTReg
theorem _root_.solution (f0 : X.B.I.GA → ℂ) (hinv : ∀ γ ∈ X.B.I.GFset, ∀ y, f0 (γ * y) = f0 y)
    (hm : MemLp f0 2 (muX X)) (y : X.B.I.GA) :
    ((X.B.R y (hm.toLp f0) : L2X X) : X.B.I.GA → ℂ) =ᵐ[muX X] fun x => f0 (x * y) := by
  have := X.B.sf
  have := X.B.haar
  have := gf_secondCountable X.B.I
  have := muf_right X
  have := rr_muA_sigmaFinite X.B.I X.B.μf
  have := rr_muA_left X.B.I X.B.μf
  have := rr_muA_right X.B.I X.B.μf
  exact reg_toLp (rr_FD_of X.B.I X.B.μf X.B.fund X.B.fund_spec)
    (rr_IsReg_of X.B.I X.B.μf X.B.fund X.B.R X.B.R_spec) f0 hinv hm y
end Formalism.L2.SG.EvalTReg
