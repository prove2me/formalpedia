-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.NFx4.SX.kappa_commute_lowering_gamma
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T05:04:21.225085+00:00
-- url     : https://prove2.me/submissions/aabbb297-b800-46aa-b6e7-0abae7ffa86f

import Definitions.hex_ad.hex_14.Def_Formalism_HermitianCurvature_ActualZetaSmooth
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_49.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelLevelMultiplier
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
import Theorems.hex_c9.hex_26.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_kappa_commute_lowering_data
import Theorems.hex_09.hex_0f.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_kappa_commute_raising_data
import Theorems.hex_bb.hex_85.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_kc_GG

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFx4 Formalism.FourierDecayAlt.P.NFx4.SX
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.NF Formalism.REAL Formalism.QuantumDeterminants
noncomputable section
variable {P : M.Par} {A : Type} [Ring A] [StarRing A] [Algebra ℂ A]
variable {d : Q.NFData P A} (hd : Hyp d)
include hd
namespace Formalism.FourierDecayAlt.P.NFx4.SX
theorem _root_.solution (f : M.Ty P → ℂ) (u v : ℂ) : Commute (d.κ f) (d.L.GG * d.L.m0 u * d.L.GG * d.L.l0 v) :=
  (((kc_GG hd f).mul_right (kappa_commute_raising_data hd f u)).mul_right (kc_GG hd f)).mul_right (kappa_commute_lowering_data hd f v)
end Formalism.FourierDecayAlt.P.NFx4.SX
