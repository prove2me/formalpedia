-- Prove2me | solution 2 for PositivityTheory.ThKG.CayleyTransformDarboux.sg_r
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T10:40:16.443029+00:00
-- url     : https://prove2.me/submissions/407ed19e-9f2c-4463-875e-3585497d7a16

import Definitions.hex_97.hex_7b.Def_Development_WeilBound_ThetaLifts_LocalTheory_ToralCohomology_PiInfUnitNe
import Definitions.hex_80.hex_2c.Def_Development_WeilBound_ThetaLifts_LocalTheory_ToralCohomology_EmbeddingTransposeVectorZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix Classical
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift
open FockH1Action (Mat Ix sameBlock posC)
open Formalism.BasicNotions.TH (upq Jm)
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.CayleyTransformDarboux
variable {R S R₁ S₁ : ℕ}
theorem solution (i : Fin S) : sg (.inr i : Ix R S) = -1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
