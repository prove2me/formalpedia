-- Prove2me | solution 1 for GlobalTheory.SnFam.CvScal.fd_Xsp
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T05:48:44.36628+00:00
-- url     : https://prove2.me/submissions/4d2e8862-ded2-4eed-8d87-faeb63cdac12

import Definitions.hex_2b.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocOf
import Definitions.hex_62.hex_55.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PairIsScalarInUnipotentRadicalDoubleCoset
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.FourierDecayAlt Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.SnFam
open scoped Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.SnFam GlobalTheory.SnFam.CvScal
variable {D : D7}
theorem solution {T : D.host.E} (F : LFlag (VS D) D.R.rS T) : FiniteDimensional D.host.E (Xsp F) := by
  exact FiniteDimensional.span_of_finite _ (Set.finite_range _)
