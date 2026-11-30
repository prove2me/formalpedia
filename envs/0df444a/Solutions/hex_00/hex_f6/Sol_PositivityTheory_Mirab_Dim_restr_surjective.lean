-- Prove2me | solution 1 for PositivityTheory.Mirab.Dim.restr_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T21:38:52.286622+00:00
-- url     : https://prove2.me/submissions/2ee0b526-489f-4d12-81e9-7adf264124aa

import Mathlib
import Definitions.hex_39.hex_12.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_BlockTriangularOfSubOne
import Definitions.hex_29.hex_6e.Def_Formalism_MirabolicMackeyTheory_MirabolicIsMackey
import Definitions.hex_5e.hex_97.Def_Development_WeilBound_CoreStatements_RegularisedThetaMirabolic_CuspidalMirabolic_IndDim
import Theorems.hex_3b.hex_f5.Thm_PositivityTheory_Mirab_Dim_cls_out
import Theorems.hex_5f.hex_77.Thm_PositivityTheory_Mirab_Dim_psiExt_one
import Theorems.hex_dc.hex_b5.Thm_PositivityTheory_Mirab_Dim_extFun_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.FiniteGL Formalism.L2.Indef.Tree Formalism.EigenvalueLevelCeiling
open PositivityTheory PositivityTheory.Mirab PositivityTheory.Mirab.Dim
variable {k : Type} [Field k] [Fintype k] (n : ℕ)
variable (ψ₀ : AddChar k ℂ)
namespace PositivityTheory.Mirab.Dim
theorem _root_.solution : Function.Surjective (restr n ψ₀) := by
  intro g
  refine ⟨⟨extFun n ψ₀ g, extFun_mem n ψ₀ g⟩, ?_⟩
  funext c
  show extFun n ψ₀ g c.out = g c
  unfold extFun
  have hr : rep n c.out = c.out := by unfold rep; rw [cls_out]
  rw [hr, cls_out, mul_inv_cancel, psiExt_one, one_mul]
end PositivityTheory.Mirab.Dim
