-- Prove2me | solution 2 for PositivityTheory.PRW.GKD.invA_invA
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:13:24.942483+00:00
-- url     : https://prove2.me/submissions/3c99becd-c0cd-43b3-9712-8246fd591d21

import Mathlib
import Definitions.hex_63.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_DualIsConjByOne
import Definitions.hex_2f.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ConjOpInvolutive
import Definitions.hex_57.hex_1e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__IsNormalisedOfIsDiscrete_4716b443fa233e01
import Definitions.hex_b9.hex_1b.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_GelfandKazhdanDuality_IsCuspFormDualMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix Formalism.L2.Host GlobalTheory.CuspRep GlobalTheory.ContraPair
open PositivityTheory PositivityTheory.PRW PositivityTheory.PRW.GKD
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
theorem solution (g : GA E a) : invA E a (invA E a g) = g := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
