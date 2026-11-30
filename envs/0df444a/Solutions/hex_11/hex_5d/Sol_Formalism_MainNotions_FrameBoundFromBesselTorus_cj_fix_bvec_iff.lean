-- Prove2me | solution 1 for Formalism.MainNotions.FrameBoundFromBesselTorus.cj_fix_bvec_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T20:23:59.46091+00:00
-- url     : https://prove2.me/submissions/00d6eb33-8f33-4090-8efe-7a3a7f6d4cff

import Definitions.hex_9e.hex_8a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ContinuousCjIT
import Definitions.hex_15.hex_aa.Def_Formalism_SharpRestriction_CuspSpanNormBounds_DMiMulVecApply
import Theorems.hex_e3.hex_c8.Thm_Formalism_MainNotions_FrameBoundFromBesselTorus_dM_mulVec_bvec
import Theorems.hex_2b.hex_92.Thm_Formalism_MainNotions_FrameBoundFromBesselTorus_dMi_mulVec_bvec
import Theorems.hex_0e.hex_e1.Thm_Formalism_MainNotions_FrameBoundFromBesselTorus_cj_fix_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FrameBoundFromBesselTorus
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.MainNotions.OnePlaceEstimates
variable {k r : ℕ} {κ τ : ℝ}
namespace Formalism.MainNotions.FrameBoundFromBesselTorus
theorem _root_.solution (hκ : 0 < κ) (hτ : 0 < τ) (g : Mx k r) (i : Fin (2 * r + k + 1)) :
    cj k r κ τ g *ᵥ bvec i = bvec i ↔ g *ᵥ bvec i = bvec i := by
  refine cj_fix_iff hκ hτ g _ ((tV k r κ τ i : ℝ) : ℂ) (by exact_mod_cast (tV_pos hκ hτ i).ne')
    (dM_mulVec_bvec i) ?_
  rw [dMi_mulVec_bvec, Complex.ofReal_inv]
end Formalism.MainNotions.FrameBoundFromBesselTorus
