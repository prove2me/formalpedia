-- Prove2me | solution 2 for GlobalTheory.Core.Rk.SplitPsi.continuous_trace_mul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:53:42.164778+00:00
-- url     : https://prove2.me/submissions/8a8178ce-3de1-48f7-8eb7-07f5c700240f

import Mathlib
import Definitions.hex_4e.hex_8d.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsSphGL
import Definitions.hex_74.hex_fc.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_WeilSiegelFormulaUnitary
import Definitions.hex_d5.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StandardAdelicCharacterLocalComponentNeOne
import Definitions.hex_ba.hex_10.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SymplecticValTauCompat
import Definitions.hex_10.hex_06.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_EmbeddingXiZeroNeZero
import Definitions.hex_8a.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ContinuousTraceMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta
theorem solution (D : D7) (a : AE D) :
    Continuous fun z : AE D => Algebra.trace (AF D.host.F) (AE D) (a * z) := by 
  first | fun_prop | continuity | exact continuous_const | exact continuous_id | (refine continuous_pi fun _ => ?_; fun_prop)
