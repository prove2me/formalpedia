-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.NFx4.NO.fst_mkP
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:14:11.415481+00:00
-- url     : https://prove2.me/submissions/7441865d-38c4-4680-bf7f-c38e4c2a9a5c

import Definitions.hex_ad.hex_14.Def_Formalism_HermitianCurvature_ActualZetaSmooth
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_49.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelLevelMultiplier
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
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
variable {V : Type} [AddCommGroup V] [Module ℂ V]
theorem solution (A B : Module.End ℂ V) : (Q.mkP A B).1 = A := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
