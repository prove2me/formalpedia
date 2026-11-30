-- Prove2me | solution 1 for GlobalTheory.T.exists_rat_idempotent_blockDiagPart_kills_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T18:10:43.204802+00:00
-- url     : https://prove2.me/submissions/79362eb1-7051-4af8-8cd5-cf073064b017

import Mathlib
import Definitions.hex_f0.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsRatIdempotentBlockDiagPartKillsSpan
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_a2.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsRatIdempotentBlockDiagPartKillsSpanStatement
import Theorems.hex_d9.hex_c6.Thm_GlobalTheory_ClassFin_exists_rat_idempotent_blk_eq_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.ClassFin
open scoped Kronecker ComplexOrder TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Γ : Set (Matrix ι ι ℂ)), IsPre Γ → ¬ SS Γ → ∃ e : Matrix ι ι ℚ, e * e = e ∧ (∀ g ∈ Γ, (1 - e.map (algebraMap ℚ ℂ)) * g * e.map (algebraMap ℚ ℂ) = 0) ∧ ∃ a ∈ Submodule.span ℂ Γ, a ≠ 0 ∧ blk e a = 0 := by
  first | exact @GlobalTheory.ClassFin.exists_rat_idempotent_blk_eq_zero | exact GlobalTheory.ClassFin.exists_rat_idempotent_blk_eq_zero | (intros; apply GlobalTheory.ClassFin.exists_rat_idempotent_blk_eq_zero <;> assumption)
end _root_.GlobalTheory.T
