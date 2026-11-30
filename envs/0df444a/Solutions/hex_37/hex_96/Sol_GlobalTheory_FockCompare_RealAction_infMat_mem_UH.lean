-- Prove2me | solution 1 for GlobalTheory.FockCompare.RealAction.infMat_mem_UH
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T14:02:21.964827+00:00
-- url     : https://prove2.me/submissions/6a4f51af-5f9f-46a9-97ec-10b013ddf311

import Mathlib
import Definitions.hex_e1.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsTopologicalRingAE
import Definitions.hex_b5.hex_08.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_StarPurelyImaginaryEqNeg
import Definitions.hex_08.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AdelicUnitaryActionAtRealPlace
import Theorems.hex_63.hex_51.Thm_GlobalTheory_FockCompare_RealAction_unitary_map
import Theorems.hex_ba.hex_d7.Thm_GlobalTheory_FockCompare_RealAction_infMat_eq
import Theorems.hex_f8.hex_87.Thm_GlobalTheory_FockCompare_RealAction_gramAt_eq
import Theorems.hex_e9.hex_a2.Thm_Formalism_L2_Theta_mt_rel
import Theorems.hex_c2.hex_9f.Thm_GlobalTheory_FockCompare_comp_cA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix GlobalTheory.FockCompare GlobalTheory.IndefiniteRowSideFullHecke.FockOrthogonalDecomposition
open scoped TensorProduct ContDiff ComplexOrder
open GlobalTheory GlobalTheory.FockCompare GlobalTheory.FockCompare.RealAction
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace GlobalTheory.FockCompare.RealAction
theorem _root_.solution {θ : InfFam D} (hθ : IsInfFam θ) (V : HSp D) (k : GA D V) (τ : D.what₂.Tau) :
    infMat D.sp.cm.sig V.gram (θ τ) k ∈ Formalism.QuantumDeterminants.UH (gramAt D V τ) := by
  rw [infMat_eq, gramAt_eq hθ]
  exact unitary_map (cA D) ((θ τ).comp (infPart D)) (comp_cA hθ τ) _ _ (mt_rel V k)
end GlobalTheory.FockCompare.RealAction
