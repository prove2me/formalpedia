-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.Loss.pa_entry
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T10:54:56.725737+00:00
-- url     : https://prove2.me/submissions/09454afa-964e-40cf-8edf-5c8a2547558a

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
open Formalism.BasicNotions Formalism.MainNotions Formalism.LFunctionChainParameters.DeficitSplitLemmas Formalism.LFunctionChainParameters.PrimeWindowSizeBounds
variable {D : D7} {L : SizeData₂ D} (X : G.Inst D L) (K : G.Consts) (Cr C bo : ℝ)
open Classical
namespace Formalism.L2.GlobalTheoryTheory.Loss
theorem _root_.solution (H : PtH X K Cr) (w : D.what₂.places.Pl) (hw : w ∈ L.supp) :
    (∑ j ∈ SizeData₂.lifts D, L.gainD j w) - L.tau w =
      (if InertK D (D.what₂.places.resChar w) then
        (∑ j ∈ SizeData₂.lifts D, gainQ X K j (D.what₂.places.resChar w)) -
          G.tauP X K (G.aL L) (G.bL L) (D.what₂.places.resChar w) else 0) := by
  obtain ⟨-, -, -, f4, f5, -, -⟩ := H.fills w
  by_cases hI : InertK D (D.what₂.places.resChar w)
  · rw [if_pos hI, f5]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    unfold SizeData₂.gainD gainQ
    by_cases hd : D.what₂.places.resChar w ∈ L.drop
    · rw [if_pos hd, if_pos hd]
    · rw [if_neg hd, if_neg hd]
      exact f4 hw (Or.symm hI) j hj
  · rw [if_neg hI]
    have hn := L.not_inert w (fun h => hI (Or.inl h)) (fun h => hI (Or.inr h))
    rw [hn.2.1, sub_zero]
    refine Finset.sum_eq_zero fun j _ => ?_
    unfold SizeData₂.gainD
    split_ifs
    · rfl
    · exact hn.1 j
end Formalism.L2.GlobalTheoryTheory.Loss
