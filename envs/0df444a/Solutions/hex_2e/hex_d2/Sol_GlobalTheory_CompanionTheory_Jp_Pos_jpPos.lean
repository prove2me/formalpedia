-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Jp.Pos.jpPos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T15:49:32.979883+00:00
-- url     : https://prove2.me/submissions/2f34366b-78c8-4335-8b70-8d04872c74aa

import Mathlib
import Definitions.hex_db.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JpUnif
import Definitions.hex_bd.hex_59.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PositivityStatement
import Theorems.hex_64.hex_92.Thm_GlobalTheory_CompanionTheory_Jp_Pos_sum_eq
import Theorems.hex_9e.hex_20.Thm_GlobalTheory_CompanionTheory_Jp_Pos_hC_real
import Theorems.hex_f1.hex_10.Thm_GlobalTheory_CompanionTheory_Jp_Pos_hC_wM_pos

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
open Matrix
open GlobalTheory.CompanionTheory.Jp.Pos
namespace GlobalTheory.CompanionTheory.Jp.Pos
theorem _root_.solution : GlobalTheory.CompanionTheory.Jp.JpPos := by
  intro k _ _ n r m ψ₀ _ β hr hm
  classical
  haveI : Fintype (GL (Ix n) k) := Fintype.ofFinite _
  rw [show (∃ x : ℝ, 0 < x ∧ _ = (x : ℂ)) ↔ _ from Iff.rfl, sum_eq]
  choose X hX0 hX using fun g : GL (Ix n) k => hC_real ψ₀ β r m g
  have hq : (0 : ℝ) < (Fintype.card k : ℝ) := by exact_mod_cast Fintype.card_pos
  obtain ⟨x, hx, ex⟩ := hC_wM_pos ψ₀ β r hr.le
  obtain ⟨y, hy, ey⟩ := hC_wM_pos ψ₀ β m (hr.le.trans hm)
  have hw : 0 < X wM := by
    have := hX wM
    rw [ex, ey, Complex.conj_ofReal] at this
    have h2 : X wM = x * y := by exact_mod_cast this.symm
    rw [h2]; positivity
  refine ⟨((Fintype.card k : ℝ) ^ (n * n))⁻¹ ^ 2 * ∑ g, X g, ?_, ?_⟩
  · refine mul_pos (by positivity) ?_
    exact Finset.sum_pos' (fun g _ => hX0 g) ⟨wM, Finset.mem_univ _, hw⟩
  · unfold sumG
    rw [finsum_eq_sum_of_fintype]
    push_cast
    congr 1
    exact Finset.sum_congr rfl fun g _ => hX g
end GlobalTheory.CompanionTheory.Jp.Pos
