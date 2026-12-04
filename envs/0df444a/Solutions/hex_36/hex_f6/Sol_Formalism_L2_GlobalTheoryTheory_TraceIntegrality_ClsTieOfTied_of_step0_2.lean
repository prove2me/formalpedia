-- Prove2me | solution 2 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.ClsTieOfTied_of_step0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T05:55:01.348821+00:00
-- url     : https://prove2.me/submissions/31f65c68-bd39-450f-a823-95587e760e78

import Definitions.hex_f0.hex_62.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PFrSep
import Definitions.hex_67.hex_cc.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PFrGen
import Definitions.hex_b2.hex_55.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PClsTieAll
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_49.hex_7e.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PFrames
import Theorems.hex_ac.hex_1a.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_framesStep_pos
import Theorems.hex_4a.hex_ae.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_frames_of_classes
import Theorems.hex_cf.hex_38.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_ClsTieOfTied_of_frames


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.L2.GlobalTheoryTheory.Comp
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open Formalism.L2.GlobalTheoryTheory.TraceIntegrality.Fr
open Formalism.L2.Herm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality
theorem _root_.solution (h0 : ∀ (D : D7), FullTied D → ∀ u, FramesStep D u 0) : ClassCompatibilityOfRowCompatibility := by
  refine ClsTieOfTied_of_frames (fun D X u i hi => ?_) (fun D X u => frames_of_classes X u)
  rcases Nat.eq_zero_or_pos i with rfl | h1
  · exact h0 D X u
  · exact framesStep_pos X u i h1 hi
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
