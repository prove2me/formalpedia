-- Prove2me | solution 1 for PositivityTheory.KB.LocalOverlapAverage.intP_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:54:07.271142+00:00
-- url     : https://prove2.me/submissions/40f7acb3-9fbb-4709-bee4-a9dfba4a04df

import Definitions.hex_59.hex_cd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_CompactLocalSets_OverlapG
import Definitions.hex_e9.hex_5c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_LowbdSmul
import Definitions.hex_23.hex_e5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_CompactLocalSets_MeasurableSetSimplex
import Theorems.hex_c0.hex_cc.Thm_PositivityTheory_KB_LocalOverlapAverage_actEq_apply
import Theorems.hex_81.hex_95.Thm_PositivityTheory_KB_LocalOverlapAverage_simplex_pos
import Theorems.hex_58.hex_a4.Thm_PositivityTheory_KB_LocalOverlapAverage_measurableSet_simplex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] PositivityTheory.KB.LocalOverlapAverage.actEq_apply

set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory UpperTheory.V.KT UpperTheory.V.KL
open scoped ComplexOrder
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.LocalOverlapAverage
variable {L : Type} [Field L] [NumberField L] {N : ℕ}
namespace PositivityTheory.KB.LocalOverlapAverage
theorem _root_.solution {q : ℕ} (ω : Form (HS L N) q) (g : Gp L N) (hg : FInv ω g)
    (y : Fin (q + 1) → Pos L N) : intP ω (fun j => g • y j) = intP ω y := by
  simp only [intP, intS]
  refine setIntegral_congr_fun (measurableSet_simplex q) fun t ht => ?_
  have hv : ∀ j, ((g • y j : Pos L N) : HS L N) = actL g (y j).1 := fun j => rfl
  simp only [hv, ← map_sub, ← map_smul, ← map_sum, ← map_add]
  have hp := simplex_pos (fun j => (y j).1) (fun j => (y j).2) t ht
  have := congrArg (fun f => f (fun j => (y j.succ).1 - (y 0).1)) (hg _ hp)
  simpa [Function.comp_def, map_sub] using this
end PositivityTheory.KB.LocalOverlapAverage
