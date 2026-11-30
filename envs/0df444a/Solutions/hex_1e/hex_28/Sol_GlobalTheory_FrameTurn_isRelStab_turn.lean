-- Prove2me | solution 1 for GlobalTheory.FrameTurn.isRelStab_turn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T01:38:05.003917+00:00
-- url     : https://prove2.me/submissions/ce8bcf9a-17e4-4c15-ac48-c46cc2e5d78b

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
import Theorems.hex_c4.hex_ec.Thm_GlobalTheory_FrameTurn_psi_cj
import Theorems.hex_71.hex_db.Thm_GlobalTheory_FrameTurn_cj_mem_RStab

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
theorem _root_.solution (L : LocBessel k r) {g : Mx k r} (hg : IsRelStab L g) :
    IsRelStab (turnL L) (cj (dT k r) g) := by
  intro a ha
  have h := tor_dT k r
  have h1 := cj_mem_RStab h.st ha
  rw [cj_star_cj h.uni] at h1
  have h2 := hg _ h1
  rw [← psi_cj L.hz.1, ← psi_cj L.hz'.1, cj_mul h.uni, cj_mul h.uni, cj_cj_star h.uni, cj_inv h.uni] at h2
  exact h2
end GlobalTheory.FrameTurn
