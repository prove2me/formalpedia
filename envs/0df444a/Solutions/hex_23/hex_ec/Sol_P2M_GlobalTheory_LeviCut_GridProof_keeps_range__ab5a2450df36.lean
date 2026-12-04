-- Prove2me | solution 1 for P2M_GlobalTheory_LeviCut_GridProof_keeps_range__ab5a2450df36
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T23:30:19.416537+00:00
-- url     : https://prove2.me/submissions/7bc91ff9-4e64-40b2-830a-fa32375e86d3

import Mathlib
import Definitions.hex_c9.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NablaSchur
import Definitions.hex_ef.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommutatorPowOfCommutatorEqSmul
import Definitions.hex_6c.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GridInvarianceOfRankOneTwo
import Theorems.hex_6b.hex_1a.Thm_GlobalTheory_LeviCut_GridProof_keeps_prod
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LeviCut
noncomputable section
open GlobalTheory GlobalTheory.LeviCut GlobalTheory.LeviCut.GridProof
variable {W : Type} [AddCommGroup W] [Module ℚ W]
variable {N : ℕ} {D : ℕ → ℕ → Module.End ℚ W}
namespace GlobalTheory.LeviCut.GridProof
theorem _root_.solution {P : W → Prop} (h : ℕ → Module.End ℚ W) (s n : ℕ)
    (hm : ∀ m, s ≤ m → m < s + n → Keeps P (h m)) : Keeps P ((List.range' s n).map h).prod := by
  refine keeps_prod _ fun f hf => ?_
  obtain ⟨m, hm', rfl⟩ := List.mem_map.mp hf
  rw [List.mem_range'_1] at hm'
  exact hm m hm'.1 hm'.2
end GlobalTheory.LeviCut.GridProof
