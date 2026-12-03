-- Prove2me | solution 1 for GlobalTheory.GLq.LabelModel.inhab_teich
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T05:17:27.386161+00:00
-- url     : https://prove2.me/submissions/193c1031-84c3-4dc8-b0d9-e4d261540ac4

import Mathlib
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_19.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaOfPow
import Theorems.hex_8f.hex_b0.Thm_GlobalTheory_GLq_LabelModel_inhab
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory GlobalTheory.GLq GlobalTheory.GLq.LabelModel
variable (g : ℕ) [hg : Fact g.Prime]
namespace GlobalTheory.GLq.LabelModel
theorem _root_.solution (t : Formalism.CyclotomicNorms.Fbar g →* ℂ) (ht : ∀ x y, x ≠ 0 → y ≠ 0 → t x = t y → x = y) :
    ∃ L : LabelDatum g, L.teich = t := by
  obtain ⟨L⟩ := inhab g
  exact ⟨⟨t, ht, L.gen, L.gen_order, L.gen_norm⟩, rfl⟩
end GlobalTheory.GLq.LabelModel
