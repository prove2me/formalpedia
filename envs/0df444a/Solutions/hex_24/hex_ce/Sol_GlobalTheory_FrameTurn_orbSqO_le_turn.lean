-- Prove2me | solution 1 for GlobalTheory.FrameTurn.orbSqO_le_turn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T02:20:30.368032+00:00
-- url     : https://prove2.me/submissions/97f7699e-0b04-4f41-ade6-06857356c97f

import Mathlib
import Definitions.hex_6c.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AbsoluteAmplitudeSecondOfSource
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_07.hex_6e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AmplitudeAndVolumeBounds
import Definitions.hex_61.hex_1b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BranchingAndRankConstants
import Definitions.hex_93.hex_c8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_MassAndBranchingHypotheses
import Definitions.hex_b4.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SBridge
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_00.hex_d8.Def_Development_AbelianVarietyTheory_Statements_DiscreteSeriesShifts_ThmBpDS
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_ed.hex_72.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__FormalDegreeCompactDualIff_d708c1b4fa6cfda8
import Definitions.hex_38.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormSqLeadMinorTurnP
import Theorems.hex_6e.hex_b1.Thm_GlobalTheory_FrameTurn_Zhat_cj
import Theorems.hex_f5.hex_9c.Thm_GlobalTheory_FrameTurn_ptMat_turnP
import Theorems.hex_8c.hex_a3.Thm_GlobalTheory_FrameTurn_orbInt_turn
import Theorems.hex_1e.hex_28.Thm_GlobalTheory_FrameTurn_isRelStab_turn
import Theorems.hex_88.hex_01.Thm_GlobalTheory_FrameTurn_isRootMeas_turn
import Theorems.hex_44.hex_cd.Thm_GlobalTheory_FrameTurn_isOrbQuot_turn

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S
open Formalism.QuantumDeterminants Formalism.MainNotions.S.ThB MeasureTheory Matrix
noncomputable section
open GlobalTheory GlobalTheory.FrameTurn
variable {k r : ℕ}
namespace GlobalTheory.FrameTurn
theorem _root_.solution (L : LocBessel k r) (f : Mx k r → (L.Wq →L[ℂ] L.Wp)) (p : Point ℂ (r + 1)) :
    Bridge.orbSqO L f p ≤ orbSq (turnL L) (turnF L f) (turnP p) := by
  unfold Bridge.orbSqO orbSq
  refine iSup_le fun g => iSup_le fun μ => iSup_le fun ν => iSup_le fun hh => ?_
  obtain ⟨h1, h2, h3, h4⟩ := hh
  refine le_iSup_of_le (cj (dT k r) g) (le_iSup_of_le (μ.map (cjE (tor_dT k r).uni)) (le_iSup_of_le (ν.map (cj4 k r))
    (le_iSup_of_le ⟨⟨cj_mem_UH (tor_dT k r) h1.1, ?_⟩, isRelStab_turn L h2, isRootMeas_turn L h3, isOrbQuot_turn L h4⟩ ?_)))
  · ext a b
    rw [ptMat_turnP, ← h1.2]
    exact Zhat_cj L.hz.1 L.hz'.1 g a b
  · rw [orbInt_turn]
    exact le_rfl
end GlobalTheory.FrameTurn
