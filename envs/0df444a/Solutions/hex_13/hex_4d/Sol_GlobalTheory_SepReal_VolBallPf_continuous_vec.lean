-- Prove2me | solution 1 for GlobalTheory.SepReal.VolBallPf.continuous_vec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T04:28:18.747286+00:00
-- url     : https://prove2.me/submissions/b22f768e-0963-49dd-83d2-8103f6ca51c2

import Mathlib
import Definitions.hex_f9.hex_23.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_OneMemNbh
import Definitions.hex_74.hex_b0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DiscreteBranchingUpq_57e5786fed140bc2
import Definitions.hex_09.hex_7e.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_FrobeniusBoundOfMulNearOne
import Definitions.hex_a5.hex_97.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CardLeOfSeparated
import Definitions.hex_d1.hex_42.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_VolumeOfBallBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Ell
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.SepReal GlobalTheory.SepReal.VolBallPf
namespace GlobalTheory.SepReal.VolBallPf
theorem _root_.solution {m : ℕ} : Continuous (toEuc : Mat m → _) := by
  unfold toEuc
  fun_prop
end GlobalTheory.SepReal.VolBallPf
