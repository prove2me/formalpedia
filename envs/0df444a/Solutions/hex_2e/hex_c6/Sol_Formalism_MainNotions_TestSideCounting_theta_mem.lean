-- Prove2me | solution 1 for Formalism.MainNotions.TestSideCounting.theta_mem
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:22:52.250398+00:00
-- url     : https://prove2.me/submissions/a7d9e9ae-e472-40a9-8bff-7b64ae374a1d

import Definitions.hex_6c.hex_44.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_OnePosOf
import Definitions.hex_09.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_ThetaInjHd
import Theorems.hex_c2.hex_e6.Thm_Formalism_L2_G_Model_theta_Hd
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
theorem solution (K : Type) [Field K] (m : ℕ) (hm : 1 ≤ m) (vec : Bool) (d : ℕ) (P : MvPolynomial (Fin (m + 1)) K)
    (hP : P ∈ Hd K (m + 1) d) : theta K m vec P ∈ dualWeyl K (m + 1) (m + 1) (nuL m d vec) := by
  rw [← Formalism.L2.G.Model.theta_Hd K m hm d vec]
  exact ⟨P, hP, rfl⟩
