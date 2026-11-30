-- Prove2me | solution 1 for PositivityTheory.Rg.Ming.NfX.E_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T15:06:21.986112+00:00
-- url     : https://prove2.me/submissions/a6b58550-d367-4292-9f53-f401212b2413

import Definitions.hex_32.hex_e4.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_GermIntegrals_StepSt
import Definitions.hex_3d.hex_d6.Def_Development_WeilBound_RepresentationTheoryGL_PointAveraging_MinkowskiBalls_ExtBasis
import Theorems.hex_0b.hex_be.Thm_PositivityTheory_Rg_Ming_NfX_E_apply
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix GlobalTheory.SplitWeil PositivityTheory.Tls2.Ming3
noncomputable section
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Ming PositivityTheory.Rg.Ming.NfX
namespace PositivityTheory.Rg.Ming.NfX
theorem _root_.solution {R : Type*} [Semiring R] {a b c j : ℕ} (hb : j ≤ b) :
    E R a b j * E R b c j = E R a c j := by
  ext i l
  simp only [mul_apply, E_apply]
  by_cases h : (i : ℕ) = l ∧ (l : ℕ) < j
  · rw [if_pos h]
    obtain ⟨h1, h2⟩ := h
    have hi : (i : ℕ) < j := h1 ▸ h2
    rw [Finset.sum_eq_single (⟨i, by omega⟩ : Fin b)]
    · simp [hi, h1, h2]
    · intro m _ hm
      have hne : ¬ ((i : ℕ) = m ∧ (m : ℕ) < j) := fun e => hm (Fin.ext e.1.symm)
      rw [if_neg hne, zero_mul]
    · intro h'
      exact absurd (Finset.mem_univ _) h'
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun m _ => ?_
    by_cases h1 : (i : ℕ) = m ∧ (m : ℕ) < j
    · have h2 : ¬ ((m : ℕ) = l ∧ (l : ℕ) < j) := fun h2 => h ⟨h1.1.trans h2.1, h2.2⟩
      rw [if_neg h2, mul_zero]
    · rw [if_neg h1, zero_mul]
end PositivityTheory.Rg.Ming.NfX
