-- Prove2me | solution 1 for DiscreteGroups.sglob.DzFe.kern
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T01:15:19.220272+00:00
-- url     : https://prove2.me/submissions/a431e258-6340-42a2-be98-565ae49f11ee

import Mathlib
import Definitions.hex_c4.hex_9a.Def_Development_DiscreteGroups_GlobalIrreducibility_DzFeCut
import Definitions.hex_60.hex_79.Def_Development_DiscreteGroups_GlobalIrreducibility_DzFeSv
import Definitions.hex_07.hex_b3.Def_Development_DiscreteGroups_GlobalIrreducibility_DzFeOrth
import Definitions.hex_08.hex_a7.Def_Development_DiscreteGroups_GlobalIrreducibility_DzFeMat
import Theorems.hex_68.hex_76.Thm_DiscreteGroups_sglob_DzFe_kern_inner
import Theorems.hex_55.hex_bd.Thm_DiscreteGroups_sglob_DzFe_kern_exp
import Theorems.hex_46.hex_1b.Thm_DiscreteGroups_sglob_DzFe_kern_hc
import Theorems.hex_17.hex_fa.Thm_DiscreteGroups_sglob_DzFe_sum_pi_psi


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open GlobalTheory.GLq GlobalTheory.Whittaker GlobalTheory.SmGL Matrix
open scoped Classical
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzFe
variable {g : ℕ} [Fact g.Prime] {m : ℕ}
variable (ψ₀ : AddChar (ZMod g) Circle) (τ : FDRep ℂ (Gn g (m + 1)))
namespace DiscreteGroups.sglob.DzFe
theorem _root_.solution (hψ : ψ₀ ≠ 1) (j : ℕ) (y : Mt g (m + 1)) :
    ∑ N : SIdx m → ZMod g, ∑ b : JIdx m j → ZMod g,
        (ψ₀ (-superDiag (umGL N)) : ℂ) * (ψ₀ (trace (Um N * Hm (bcol b) * y)) : ℂ) =
      if IsY j y then (g : ℂ) ^ Fintype.card (JIdx m j) * (g : ℂ) ^ Fintype.card (SIdx m) *
        (ψ₀ (trace y - y 0 0) : ℂ) else 0 := by
  rw [Finset.sum_congr rfl (fun N _ => kern_inner ψ₀ hψ j y N), ← Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun N _ => by rw [kern_exp y N]), ← Finset.mul_sum, sum_pi_psi ψ₀ hψ]
  by_cases hR : ∀ i : Fin (m + 1), (i : ℕ) ≤ j → y 0 i = 0
  · by_cases hc : (fun p : SIdx m => y p.1.2 p.1.1 - if (p.1.2 : ℕ) = p.1.1 + 1 then (1 : ZMod g) else 0) = 0
    · rw [if_pos hR, if_pos hc, if_pos (show IsY j y from ⟨hR, (kern_hc y).1 hc⟩)]
      ring
    · rw [if_neg hc, if_neg (show ¬ IsY j y from fun h => hc ((kern_hc y).2 h.2))]
      ring
  · rw [if_neg hR, if_neg (show ¬ IsY j y from fun h => hR h.1)]
    ring
end DiscreteGroups.sglob.DzFe
