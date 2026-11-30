-- Prove2me | solution 1 for GlobalTheory.T.neg_traceSymplecticForm_complexStructure_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T02:57:59.991848+00:00
-- url     : https://prove2.me/submissions/4efb64d1-fb6e-476e-ba14-8cb5c39f9f4e

import Mathlib
import Definitions.hex_f8.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NegTraceSymplecticFormComplexStructurePos
import Definitions.hex_e1.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsTopologicalRingAE
import Definitions.hex_b5.hex_08.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_StarPurelyImaginaryEqNeg
import Definitions.hex_80.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NegTraceSymplecticFormComplexStructurePosStatement
import Theorems.hex_2f.hex_f6.Thm_GlobalTheory_FockCompare_symplC_jAt_neg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix GlobalTheory.FockCompare GlobalTheory.IndefiniteRowSideFullHecke.FockOrthogonalDecomposition
open scoped TensorProduct ContDiff ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (V W : HSp D) (τ : D.what₂.Tau) (s : Module.End D.host.E V.V) (s' : Module.End D.host.E W.V), IsCart (gramAt D V τ) (thAt V τ s) → IsCart (gramAt D W τ) (thAt W τ s') → ∀ x : WC V W, x ≠ 0 → 0 < -symplC V W τ (jAt V W τ s s' x) x := by
  first | exact @GlobalTheory.FockCompare.symplC_jAt_neg | exact GlobalTheory.FockCompare.symplC_jAt_neg | (intros; apply GlobalTheory.FockCompare.symplC_jAt_neg <;> assumption)
end _root_.GlobalTheory.T
