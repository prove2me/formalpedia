-- Prove2me | solution 1 for GlobalTheory.DualSwap.dualSp_selfDual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T00:38:41.80874+00:00
-- url     : https://prove2.me/submissions/86d98b03-1e04-4e65-8f15-375457ed6434

import Mathlib
import Definitions.hex_4b.hex_07.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnitaryOnTheta
import Definitions.hex_e9.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FinTensMemLatO
import Definitions.hex_2a.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsInverseChart
import Definitions.hex_fa.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDualGOfGQ
import Theorems.hex_20.hex_81.Thm_GlobalTheory_LatVac_gram_det_isUnit


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum GlobalTheory.WeilParts MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.DualSwap
variable {D : D7}
variable (S : HSp D) (Λ : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)) (hΛ : IsSelfDualC S Λ)
namespace GlobalTheory.DualSwap
theorem _root_.solution : IsSelfDualC (dualSp S Λ hΛ) (formLat S.gram Λ) := by
  refine ⟨formLat_isLattice (GlobalTheory.LatVac.gram_det_isUnit S) hΛ.1, fun y => ?_⟩
  rw [dualSp_gram]
  exact formLat_selfDual (GlobalTheory.LatVac.gram_det_isUnit S) (gram_herm S) hΛ.2 y
end GlobalTheory.DualSwap
