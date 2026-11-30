-- Prove2me | solution 1 for Formalism.CL.CSharpG.hfacts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T07:49:22.366267+00:00
-- url     : https://prove2.me/submissions/66c4ae95-d69f-4848-90a7-ed74a508ca58

import Definitions.hex_04.hex_a8.Def_Formalism_WachModuleLifts_Statement
import Definitions.hex_ae.hex_c9.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCSharpG
import Theorems.hex_d2.hex_a4.Thm_Formalism_CL_CSharpG_bd_pow
import Theorems.hex_5b.hex_a4.Thm_Formalism_CL_CSharpG_bd_sub
import Theorems.hex_1d.hex_0a.Thm_Formalism_CL_CSharpG_bd_C_mul
import Theorems.hex_36.hex_d5.Thm_Formalism_CL_CSharpG_dg_pow
import Theorems.hex_35.hex_6e.Thm_Formalism_CL_CSharpG_dg_mono
import Theorems.hex_b4.hex_f9.Thm_Formalism_CL_CSharpG_dg_sub
import Theorems.hex_cd.hex_b1.Thm_Formalism_CL_CSharpG_dg_C_mul
import Theorems.hex_ce.hex_40.Thm_Formalism_CL_CSharpG_top_pow
import Theorems.hex_29.hex_88.Thm_Formalism_CL_CSharpG_aux_mul
import Theorems.hex_05.hex_a6.Thm_Formalism_CL_CSharpG_sub_one_add_inv_sub_one_add_mul_eq_zero
import Theorems.hex_95.hex_67.Thm_Formalism_CL_CSharpG_norm_p_pow_r
import Theorems.hex_a1.hex_a2.Thm_Formalism_CL_CSharpG_hh_coeff0_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset PowerSeries
noncomputable section
open Formalism Formalism.CL
open Formalism.CL.CSharpG
variable {p : ℕ} [hp : Fact p.Prime]
namespace Formalism.CL.CSharpG
theorem _root_.solution {g : ℕ} (L : Level p g) : HFacts p g := by
  have hα : 0 ≤ 1 / (p : ℝ) ^ g := by positivity
  have hp1 : 1 ≤ p := hp.out.one_le
  have hp0 : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  refine ⟨?_, ?_, ?_, hh_coeff0_of L.c0⟩
  · have h1 : Bd p (1 / (p : ℝ) ^ g) 0 (uu p g ^ p) := by
      have := bd_pow hα L.bd p; rwa [mul_zero] at this
    have h2 : Bd p (1 / (p : ℝ) ^ g) 0 (uu p g ^ (p - 1)) := by
      have := bd_pow hα L.bd (p - 1); rwa [mul_zero] at this
    have := bd_C_mul (le_of_eq (norm_p_pow_r (p := p) (p - 1))) (bd_sub h1 h2)
    rw [zero_add] at this
    exact this
  · have e : p ^ (g + 1) = p * p ^ g := pow_succ' p g
    rw [e]
    apply dg_C_mul
    apply dg_sub (dg_pow L.dg p)
    exact dg_mono (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) (dg_pow L.dg (p - 1))
  · have e : p ^ (g + 1) = p * p ^ g := pow_succ' p g
    have hQ : 0 < p ^ g := pow_pos hp.out.pos g
    have hlt : (p - 1) * p ^ g < p ^ (g + 1) := by
      rw [e]
      have e2 : p * p ^ g = (p - 1) * p ^ g + p ^ g := aux_mul p _ hp1
      rw [e2]; omega
    rw [hh, coeff_C_mul, map_sub, dg_pow L.dg (p - 1) _ hlt, sub_zero, e, top_pow L.dg p, L.top]
    have := sub_one_add_inv_sub_one_add_mul_eq_zero (p : ℚ_[p]) hp0 (p - 1)
    rwa [Nat.sub_add_cancel hp1] at this
end Formalism.CL.CSharpG
