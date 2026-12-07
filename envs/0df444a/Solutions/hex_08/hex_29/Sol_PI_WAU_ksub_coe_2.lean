-- Prove2me | solution 2 for PI.WAU.ksub_coe
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:57:05.782495+00:00
-- url     : https://prove2.me/submissions/7e515f7b-b06d-4daf-8097-bc6464fbe0c6

import Definitions.hex_d3.hex_59.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicUnimodularity_KCountable
import Definitions.hex_57.hex_8f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnimodularIndex_PairwiseDisjointCosets
import Definitions.hex_e1.hex_d8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicUnimodularity_ConstructionD
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.WAU
open Formalism.MainNotions.S MeasureTheory Matrix Pointwise
theorem solution (I : AutInst) : ((Ksub I : Subgroup I.Gf) : Set I.Gf) = I.Kset := by 
  rfl
