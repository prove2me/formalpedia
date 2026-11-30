-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.std_cut
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T19:41:29.50432+00:00
-- url     : https://prove2.me/submissions/43272f1e-3d99-4844-9ba3-5384f5600448

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_b4.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SBridge
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_4c.hex_af.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_StandardHypothesesOfScaleHyp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.MainNotions.S.Bridge Formalism.QuantumDeterminants
variable {D : D7} {large₂ : SizeData₂ D} {C' Cl Cg cb Cu cT CT C0 : ℝ}
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution {k : ℕ} (u u' : Fin k → ℝ) (i : Fin k) (V De : ℝ)
    (h : (u i = V ∧ u' i = V - De) ∨ (u i = V - De ∧ u' i = V)) (hD : 4 ≤ De) :
    IsCutS u u' (Set.Icc (-V + 2) (-V + De - 2)) := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine ⟨i, _, _, by rw [h1, h2]; intro e; linarith, by linarith, rfl, ?_, ?_, ?_⟩
    · rw [h1, h2]; exact min_lt_iff.2 (Or.inl (by linarith))
    · rw [h1, h2]; exact lt_max_iff.2 (Or.inr (by linarith))
    · intro y hy
      rw [h1, h2]
      exact ⟨le_abs.2 (Or.inl (by linarith [hy.1])), le_abs.2 (Or.inr (by linarith [hy.2]))⟩
  · refine ⟨i, _, _, by rw [h1, h2]; intro e; linarith, by linarith, rfl, ?_, ?_, ?_⟩
    · rw [h1, h2]; exact min_lt_iff.2 (Or.inr (by linarith))
    · rw [h1, h2]; exact lt_max_iff.2 (Or.inl (by linarith))
    · intro y hy
      rw [h1, h2]
      exact ⟨le_abs.2 (Or.inr (by linarith [hy.2])), le_abs.2 (Or.inl (by linarith [hy.1]))⟩
end Formalism.MainNotions.BridgeLemma
