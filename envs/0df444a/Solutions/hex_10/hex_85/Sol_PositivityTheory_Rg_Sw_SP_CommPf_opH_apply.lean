-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.SP.CommPf.opH_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-25T11:56:13.971434+00:00
-- url     : https://prove2.me/submissions/c452270c-6202-4d12-bd3d-ba696ca27994

import Mathlib
import Definitions.hex_85.hex_a6.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_MinorFormulas_CayDivOf
import Definitions.hex_51.hex_71.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_MinorFormulas_DerivationConstantVanishes
import Theorems.hex_39.hex_39.Thm_PositivityTheory_Rg_Sw_SP_CommPf_smul_eq
import Theorems.hex_fe.hex_27.Thm_PositivityTheory_Rg_Sw_SP_CommPf_sum_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.SP
variable {n : ℕ}
open PositivityTheory.Rg.Sw.SP.CommPf
namespace PositivityTheory.Rg.Sw.SP.CommPf
theorem _root_.solution (s : ℂ) (m : ℕ) (b : Bool) (k l : Fin n) (p : Fm n) :
    opH s m b k l p = mm s m b k l * p + dl s b k l p := by
  rw [← sum_eq]
  simp only [opH, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.coe_restrictScalars, LinearMap.mulLeft_apply,
    LinearMap.sum_apply, LinearMap.comp_apply, Derivation.coeFn_coe]
  rw [smul_eq]
  simp only [mm, k0, cc, al]
  congr 1
  split_ifs <;> ring
end PositivityTheory.Rg.Sw.SP.CommPf
