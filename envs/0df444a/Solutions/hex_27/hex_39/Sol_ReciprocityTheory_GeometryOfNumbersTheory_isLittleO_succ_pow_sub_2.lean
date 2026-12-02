-- Prove2me | solution 2 for ReciprocityTheory.GeometryOfNumbersTheory.isLittleO_succ_pow_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T09:36:33.948813+00:00
-- url     : https://prove2.me/submissions/a7d81260-7ee8-4313-b7f7-b11b8c38da11

import Definitions.hex_dd.hex_c0.Def_ReciprocityTheory_GeometryOfNumbers_SphericalMonomials_ChiPSt
import Definitions.hex_46.hex_37.Def_ReciprocityTheory_GeometryOfNumbers_AsymptoticSequences_DefectSt
import Theorems.hex_1c.hex_36.Thm_ReciprocityTheory_GeometryOfNumbersTheory_isEquivalent_add_pow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.GeometryOfNumbersTheory
open Filter Topology Asymptotics
namespace ReciprocityTheory.GeometryOfNumbersTheory
theorem _root_.solution (D : ℕ) :
    (fun n : ℕ => ((n : ℝ) + 1) ^ (D + 1) - (n : ℝ) ^ (D + 1)) =o[atTop]
      fun n : ℕ => (n : ℝ) ^ (D + 1) := by
  have h := (isEquivalent_add_pow (D + 1) 1).isLittleO
  exact h.congr (fun n => by simp) (fun n => rfl)
end ReciprocityTheory.GeometryOfNumbersTheory
