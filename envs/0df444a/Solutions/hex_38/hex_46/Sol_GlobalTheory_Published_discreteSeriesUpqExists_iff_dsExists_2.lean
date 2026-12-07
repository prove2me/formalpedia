-- Prove2me | solution 2 for GlobalTheory.Published.discreteSeriesUpqExists_iff_dsExists
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:08:23.441231+00:00
-- url     : https://prove2.me/submissions/9b3ade88-646f-4ace-ad1f-08556f43d69b

import Mathlib
import Definitions.hex_df.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CdScaleTieIff
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_9d.hex_eb.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DiscreteSeriesUpqExistsIffDsExists_9f0bd1a8d54ec461
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL
noncomputable section
open GlobalTheory GlobalTheory.Published
theorem solution : DiscreteSeriesUpqExists ↔ GlobalTheory.Dec.DSExists := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
