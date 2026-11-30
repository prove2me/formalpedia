-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.PullbackSections.MG.unip_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T00:16:07.918656+00:00
-- url     : https://prove2.me/submissions/d9e7c8f7-d9bd-4161-94e3-dd4d6b3c33ce

import Mathlib
import Definitions.hex_bd.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_ModelGamA
import Theorems.hex_dd.hex_ed.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_MG_Eij_sq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.PullbackSections ReciprocityTheory.ChartRestriction.G.PullbackSections.MG
open Matrix
variable {r : ℕ}
namespace ReciprocityTheory.ChartRestriction.G.PullbackSections.MG
theorem _root_.solution (i j : Fin r) (hij : i ≠ j) (s : ℂ) : (1 - Eij i j s) * (1 + Eij i j s) = 1 := by
  rw [sub_mul, one_mul, mul_add, mul_one, Eij_sq i j hij, add_zero, add_sub_cancel_right]
end ReciprocityTheory.ChartRestriction.G.PullbackSections.MG
