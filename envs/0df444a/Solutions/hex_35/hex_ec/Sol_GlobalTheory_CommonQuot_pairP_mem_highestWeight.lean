-- Prove2me | solution 1 for GlobalTheory.CommonQuot.pairP_mem_highestWeight
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T17:16:58.755515+00:00
-- url     : https://prove2.me/submissions/3870c4d8-2697-4af1-803f-d3ec7b278cf8

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_06.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlBlockFiniteDimModuleStructure
import Definitions.hex_19.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCommonIrreducibleQuotient
import Theorems.hex_e8.hex_53.Thm_P2M_GlobalTheory_CommonQuot_mem_hwSub__e03945fbcba9
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible
open GlobalTheory.FockAlg (genSub)
noncomputable section
open GlobalTheory GlobalTheory.CommonQuot
variable {p q : ℕ}
namespace GlobalTheory.CommonQuot
theorem _root_.solution (M M' : GKMod p q) {Λ : Ix p q → ℚ} {v : M.V} {v' : M'.V}
    (hv : v ∈ hwSub M.act Λ) (hv' : v' ∈ hwSub M'.act Λ) :
    pairP M M' v v' ∈ hwSub (prodMod M M').act Λ := by
  rw [mem_hwSub'] at hv hv' ⊢
  refine ⟨fun a => ?_, fun a b h => ?_⟩
  · show ((M.act (Eab a a) v - ((Λ a : ℚ) : ℂ) • v, M'.act (Eab a a) v' - ((Λ a : ℚ) : ℂ) • v') :
      M.V × M'.V) = 0
    rw [hv.1 a, hv'.1 a]; rfl
  · show ((M.act (Eab a b) v, M'.act (Eab a b) v') : M.V × M'.V) = 0
    rw [hv.2 a b h, hv'.2 a b h]; rfl
end GlobalTheory.CommonQuot
