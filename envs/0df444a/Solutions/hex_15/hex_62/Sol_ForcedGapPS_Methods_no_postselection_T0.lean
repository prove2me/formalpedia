-- Prove2me | solution 1 for ForcedGapPS.Methods.no_postselection_T0
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-07T15:14:51.695494+00:00
-- url     : https://prove2.me/submissions/ff2f0fcd-1367-40d7-8dd4-886e709b2b45

import Mathlib
import Definitions.hex_44.hex_eb.Def_ForcedGapPS_Methods_DecodingProblem
import Definitions.hex_61.hex_61.Def_ForcedGapPS_Methods_ForcedGap

open Matrix

open ForcedGapPS.Methods in
theorem solution {M N K : ℕ} (dec : Decoder N K) (D : DecodingProblem M N K)
    (σ : Fin M → ZMod 2) : ¬ dec.Rejects D σ 0 := by
  unfold Decoder.Rejects
  rw [not_lt]
  have hcl : ∀ l, dec.classLik D σ l < ⊤ := by
    intro l
    unfold Decoder.classLik
    exact (Finset.sup_lt_iff (by simp)).2 fun e _ => ENNReal.ofReal_lt_top
  have htop : dec.topLik D σ < ⊤ := by
    unfold Decoder.topLik
    exact (Finset.sup_lt_iff (by simp)).2 fun l _ => hcl l
  have hsec : dec.secondLik D σ ≤ dec.topLik D σ := by
    unfold Decoder.secondLik
    refine Finset.sup_le fun q hq => ?_
    have h1 : q.1 ∈ dec.classes D σ := (Finset.mem_product.1 (Finset.mem_filter.1 hq).1).1
    exact (min_le_left _ _).trans (Finset.le_sup (f := dec.classLik D σ) h1)
  unfold Decoder.gap
  split_ifs with h1 h2 h3
  · simp
  · simp
  · simp
  · have hx : ENNReal.log (dec.topLik D σ) ≠ ⊤ := by
      rw [Ne, ENNReal.log_eq_top_iff]; exact htop.ne
    have hb : ENNReal.log (dec.topLik D σ) ≠ ⊥ := by
      rw [Ne, ENNReal.log_eq_bot_iff]; exact h3
    have := (EReal.sub_nonneg (Or.inl hx) (Or.inl hb)).2 (ENNReal.log_le_log hsec)
    simpa using this
