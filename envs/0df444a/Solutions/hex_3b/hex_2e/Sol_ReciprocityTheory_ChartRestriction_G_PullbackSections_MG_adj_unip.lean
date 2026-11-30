-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.PullbackSections.MG.adj_unip
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T00:30:07.719866+00:00
-- url     : https://prove2.me/submissions/632c86f4-2b06-4202-b8a6-dc95757ed04d

import Mathlib
import Definitions.hex_bd.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_ModelGamA
import Theorems.hex_08.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_MG_unip_mul
import Theorems.hex_e3.hex_14.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_MG_det_unip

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
theorem _root_.solution (i j : Fin r) (hji : j < i) (s : ℂ) : adjugate (1 + Eij i j s) = 1 - Eij i j s := by
  have h1 : (1 + Eij i j s) * adjugate (1 + Eij i j s) = 1 := by
    rw [Matrix.mul_adjugate, det_unip i j hji, one_smul]
  calc adjugate (1 + Eij i j s)
      = ((1 - Eij i j s) * (1 + Eij i j s)) * adjugate (1 + Eij i j s) := by
        rw [unip_mul i j (ne_of_gt hji) s, one_mul]
    _ = 1 - Eij i j s := by rw [mul_assoc, h1, mul_one]
end ReciprocityTheory.ChartRestriction.G.PullbackSections.MG
