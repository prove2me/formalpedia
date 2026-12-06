-- Prove2me | solution 1 for Formalism.MainNotions.TestSideCounting.restRep
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:22:19.666483+00:00
-- url     : https://prove2.me/submissions/7ee2d758-2135-4aad-b2f8-07b1e980a85c

import Definitions.hex_6c.hex_44.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_OnePosOf
import Definitions.hex_09.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_ThetaInjHd
import Definitions.hex_56.hex_85.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_FRSmulRight
import Theorems.hex_91.hex_99.Thm_Formalism_L2_G_Model_TS_Top_nondegK
import Theorems.hex_c2.hex_e6.Thm_Formalism_L2_G_Model_theta_Hd
import Theorems.hex_d9.hex_6a.Thm_Formalism_MainNotions_TestSideCounting_nuL_anti
import Theorems.hex_b1.hex_ae.Thm_Formalism_MainNotions_TestSideCounting_theta_inj_Hd
import Theorems.hex_2e.hex_c6.Thm_Formalism_MainNotions_TestSideCounting_theta_mem
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideCounting
open Formalism.GradedWeylDivisibility
open Formalism.L2.G.Model (theta Hd nuL psi qf)
open Formalism.L2.G.Model.TS (fockR)
theorem solution : RestRep := by
  intro K _ _ m hm vec d P hP h
  apply theta_inj_Hd K m hm vec d P hP
  apply Formalism.L2.G.Model.TS.Top.nondegK K (m + 1) (m + 1) le_rfl (nuL m d vec) (nuL_anti m d vec) _ (theta_mem K m hm vec d P hP)
  intro P' hP'
  rw [← Formalism.L2.G.Model.theta_Hd K m hm d vec] at hP'
  obtain ⟨Q, hQ, rfl⟩ := hP'
  rw [fR_symm]
  exact h Q hQ
