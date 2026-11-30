-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFx4.NO.decomp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T05:49:39.025054+00:00
-- url     : https://prove2.me/submissions/7a6a51b1-c7eb-422b-8612-071038545180

import Definitions.hex_ad.hex_14.Def_Formalism_HermitianCurvature_ActualZetaSmooth
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_49.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelLevelMultiplier
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
import Theorems.hex_3a.hex_ce.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_sum_Pj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFx4 Formalism.FourierDecayAlt.P.NFx4.NO
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
variable {P : M.Par} {A : Type} [Ring A] [StarRing A] [Algebra ℂ A] (d : Q.NFData P A)
namespace Formalism.FourierDecayAlt.P.NFx4.NO
theorem _root_.solution (a : A) : a = ∑ ρ', ∑ ρ, Pj d ρ' * a * Pj d ρ := by
  calc a = (∑ ρ', Pj d ρ') * a * (∑ ρ, Pj d ρ) := by rw [sum_Pj, one_mul, mul_one]
    _ = _ := by simp only [Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_comm
end Formalism.FourierDecayAlt.P.NFx4.NO
