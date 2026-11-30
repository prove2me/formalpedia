-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.kF_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T23:15:13.450697+00:00
-- url     : https://prove2.me/submissions/2e658457-736c-4a3d-a053-474c42e2b208

import Definitions.hex_e4.hex_24.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_RhoLowerBoundLargeConductor
import Definitions.hex_9b.hex_2b.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_LatticeCountPrimeMonoLevel
import Theorems.hex_66.hex_a4.Thm_Formalism_MainNotions_flipOneThree_Pf_rho_inf_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree
namespace Formalism.MainNotions.flipOneThree.Pf
theorem _root_.solution (X : Dat) (K : Cst) (R : RS X.p X.n') (al be : X.TT → ℕ) :
    RhoL R (flatW X.m al be) (X.tStar K al be) X.c4 (X.D1 K)
      ((1 - X.kF K R al be) * dL R (flatW X.m al be)) := by
  unfold Dat.kF
  exact rho_inf_mem R _ _ _ _
end Formalism.MainNotions.flipOneThree.Pf
