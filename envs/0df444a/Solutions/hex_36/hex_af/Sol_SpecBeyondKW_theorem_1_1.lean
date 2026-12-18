-- Prove2me | solution 1 for SpecBeyondKW.theorem_1_1
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T01:51:43.895592+00:00
-- url     : https://prove2.me/submissions/2a3bb325-6562-4470-b9e2-ee9b734bb4ce
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_0a.hex_5c.Def_SpecBeyondKW_Basic
import Theorems.hex_a0.hex_e7.Thm_SpecBeyondKW_proposition_5_10

set_option autoImplicit false

namespace T11Aux

open SpecBeyondKW

lemma dTV_comm {d : ℕ} (a b : Fin d → ℝ) : dTV a b = dTV b a := by
  unfold dTV
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact abs_sub_comm _ _

end T11Aux

open T11Aux SpecBeyondKW MixedCloning.Optimal in
theorem solution :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ d : ℕ, 2 ≤ d → ∀ ε : ℝ, 0 < ε → ∀ n : ℕ,
      C₀ * (d : ℝ) ^ 2 * Real.log (Real.log d) ^ 2 / (ε ^ 4 * Real.log d ^ 2) ≤ n →
      ∃ E : QAlgorithms.Measurements.OperatorPOVM (Fin n → Fin d) (Fin d → ℝ),
        ∀ (ρ : Matrix (Fin d) (Fin d) ℂ) (hρ : QAlgorithms.IsDensityMatrix ρ),
          copiesLaw E ρ hρ {αhat | dTV (spec ρ) αhat ≤ ε} ≥ ENNReal.ofReal 0.99 := by
  obtain ⟨C₀, hC₀, h⟩ := proposition_5_10
  refine ⟨C₀, hC₀, fun d hd ε hε n hn => ?_⟩
  obtain ⟨E, hE⟩ := h d d hd le_rfl ε hε n hn
  refine ⟨E, fun ρ hρ => ?_⟩
  have hrank : ρ.rank ≤ d := by
    have := Matrix.rank_le_card_width ρ
    simpa using this
  have := hE ρ hρ hrank
  have hset : {αhat : Fin d → ℝ | dTV (spec ρ) αhat ≤ ε} = {β | dTV β (spec ρ) ≤ ε} := by
    ext β
    show dTV (spec ρ) β ≤ ε ↔ dTV β (spec ρ) ≤ ε
    rw [dTV_comm]
  rw [hset]
  exact this
