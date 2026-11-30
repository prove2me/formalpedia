-- Prove2me | solution 1 for Formalism.ExponentWindows.G.graded_fourth_second_estimate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T08:29:20.182658+00:00
-- url     : https://prove2.me/submissions/0a9c81eb-5be8-471a-8931-ab6cf400be4f

import Mathlib
import Definitions.hex_13.hex_82.Def_Formalism_DistinguishedUnitIdeals_ExistsConstOfInvariantMod
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Theorems.hex_f2.hex_cf.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_aeval_projectionPoly_eq_zero_of_pow_eq
import Theorems.hex_00.hex_f6.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_mem_Xi
import Theorems.hex_49.hex_07.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_cf_pAct
import Theorems.hex_90.hex_26.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_aeval_Ti_mem
import Theorems.hex_3f.hex_4d.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_iter_of_le
import Theorems.hex_f0.hex_24.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_Ti_pow
import Theorems.hex_88.hex_7c.Thm_Formalism_ExponentWindows_G_xi_shift_holds
import Theorems.hex_ce.hex_1c.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_pAct_sub
import Theorems.hex_7f.hex_2b.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_pAct_cst
import Theorems.hex_dd.hex_25.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_nbK_win

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.G
open TensorProduct SlopeTestRemainingChoices
namespace Formalism.ExponentWindows.G
theorem _root_.solution : KillingPolyShape := by
  intro LL Ks Δ D _ _ _ _ _ Lev ℓ s E h1 hE kind g b U JS hg hb hW f d hf
  have key : Lev.pAct (PPoly Lev.u ℓ E JS) f - cstD Ks ((PPoly Lev.u ℓ E JS).eval 1 • d) =
      Lev.pAct (PPoly Lev.u ℓ E JS) (f - cstD Ks d) := by
    rw [pAct_sub, pAct_cst]
  rw [key, mem_Xi]
  intro i
  rw [cf_pAct]
  have hF : cf (f - cstD Ks d) i ∈ (NbK kind b U (i + g)).baseChange Ks :=
    (mem_Xi.mp ((xi_shift_holds LL Ks D (NbK kind b U) g (f - cstD Ks d)).mp hf)) i
  by_cases hN : NbK kind b U (i + g) = NbK kind b U i
  · rw [← hN]
    exact aeval_Ti_mem Lev i _ _ hF
  · have hwin := nbK_win kind g b hg hb U i hN
    have hi0 : i ≠ 0 := by
      rintro rfl
      cases kind <;> simp only [Win2] at hwin <;>
        first | omega | (have := hb (by decide); omega)
    rw [aeval_projectionPoly_eq_zero_of_pow_eq (Ti Lev D i) Lev.u ℓ E JS i (hW i hwin) hi0
      (Ti_pow Lev (ℓ ^ E) (iter_of_le Lev.σ ℓ s E h1.1 hE) i), LinearMap.zero_apply]
    exact Submodule.zero_mem _
end Formalism.ExponentWindows.G
