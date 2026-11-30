-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFx4.NO.kappa_commute_l0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T05:30:45.450167+00:00
-- url     : https://prove2.me/submissions/9ecf5459-1dd0-4726-a636-eb7abea27f35

import Definitions.hex_ad.hex_14.Def_Formalism_HermitianCurvature_ActualZetaSmooth
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_49.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelLevelMultiplier
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
import Theorems.hex_f5.hex_09.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_kap_comm_fn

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
variable {d}
namespace Formalism.FourierDecayAlt.P.NFx4.NO
theorem _root_.solution (hRel : d.Rel) (f : M.Ty P → ℂ) (Y : ℂ) : Commute (d.κ f) (d.L.l0 Y) := by
  unfold R.LevelData.l0
  have h1 : Commute (d.κ f) d.L.nab := kap_comm_fn hRel f (Or.inr (by simp))
  have h2 : Commute (d.κ f) d.L.ζb := kap_comm_fn hRel f (Or.inl (by simp [R.LevelData.fns]))
  have h3 : Commute (d.κ f) d.L.GGi := kap_comm_fn hRel f (Or.inl (by simp [R.LevelData.fns]))
  exact h1.neg_right.sub_right ((Algebra.commute_algebraMap_left _ _).symm.mul_right (h2.mul_right h3))
end Formalism.FourierDecayAlt.P.NFx4.NO
