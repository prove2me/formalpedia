-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.Loss.pf_boxLoc_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T18:22:59.299727+00:00
-- url     : https://prove2.me/submissions/bb6b57d5-c5e4-4e63-bc51-965fca3ac525

import Definitions.hex_f3.hex_d2.Def_Formalism_LocalToGlobal_GlobalTheory_SuppSat
import Definitions.hex_9e.hex_67.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSaa
import Definitions.hex_ee.hex_dc.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSk
import Definitions.hex_3d.hex_9d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_GenericFramesLetters
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_57.hex_36.Def_Development_AutomorphicArithmetic_OrbitLabellings_EvenAddOrderOfHPOfPowLe
import Definitions.hex_19.hex_0f.Def_Formalism_LocalToGlobal_GlobalTheory_PowFourLtCeilThresholdPrime

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.Loss
open Formalism.BasicNotions Formalism.MainNotions
variable {D : D7} {L : SizeData₂ D}
namespace Formalism.L2.GlobalTheoryTheory.Loss
theorem _root_.solution (p : ℕ) (t0 : G.HH D) (W : Finset ℤ) (hW : D.host.TT.Nonempty → W.Nonempty) :
    (G.boxLoc _ (G.topsPos D p t0) W).Nonempty := by
  classical
  unfold G.boxLoc
  rw [Fintype.piFinset_nonempty]
  intro i
  split_ifs with h
  · apply hW
    unfold G.topsPos at h
    exact ⟨_, (Finset.mem_filter.1 h).2⟩
  · exact Finset.singleton_nonempty _
end Formalism.L2.GlobalTheoryTheory.Loss
