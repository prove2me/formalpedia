-- Prove2me | solution 1 for SPOBounds.Natarajan.Supplement.margin_loss_monotone
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:09:56.867128+00:00
-- url     : https://prove2.me/submissions/ec8dc0b2-772f-4548-ba31-039ed7f14be5

import Mathlib
import Definitions.hex_c8.hex_d1.Def_SPOBounds_Margin_Model
import Definitions.hex_40.hex_f1.Def_SPOBounds_Margin_Degeneracy

open SPOBounds.Margin

open SPOBounds

/-- **§4.1, p. 15, monotonicity of the `γ`-margin SPO loss** (arXiv:1905.11488v3). Let `S` be a
nonempty, compact, convex feasible region in a finite-dimensional normed space (the paper's `ℝ^d`
with a generic norm) that is not a singleton (Section 4, p. 13), and `w` any optimization oracle.
Then for every prediction `ĉ`, every cost `c` and all `γ̄ ≥ γ > 0`,
`ℓ^γ_SPO(ĉ, c) ≤ ℓ^γ̄_SPO(ĉ, c)`. -/
theorem solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    (S : Set E) (hS : S.Nonempty) (hSc : IsCompact S) (hSv : Convex ℝ S) (hSnt : S.Nontrivial)
    (w : StrongDual ℝ E → E) (hw : IsOracle S w)
    (γ γbar : ℝ) (hγ : 0 < γ) (hγγ : γ ≤ γbar)
    (chat c : StrongDual ℝ E) :
    marginLoss S w γ chat c ≤ marginLoss S w γbar chat c := by
      have hspo : spoLoss w chat c ≤ omega S c := by
        unfold spoLoss omega
        have hcomp : IsCompact ((fun v => c v) '' S) := hSc.image c.continuous
        have h1 : c (w chat) ≤ sSup ((fun v => c v) '' S) :=
          le_csSup hcomp.bddAbove ⟨w chat, (hw chat).1, rfl⟩
        have h2 : sInf ((fun v => c v) '' S) ≤ c (w c) :=
          csInf_le hcomp.bddBelow ⟨w c, (hw c).1, rfl⟩
        have h3 : c (w c) ≤ sInf ((fun v => c v) '' S) := by
          apply le_csInf (hS.image _)
          rintro _ ⟨v, hv, rfl⟩
          exact (hw c).2 v hv
        linarith
      have hν : 0 ≤ nu S chat := Metric.infDist_nonneg
      have hγb : 0 < γbar := lt_of_lt_of_le hγ hγγ
      set ν := nu S chat with hνdef
      set s := spoLoss w chat c
      set o := omega S c
      unfold marginLoss
      rw [← hνdef]
      by_cases h1 : γ < ν
      · by_cases h2 : γbar < ν
        · simp [h1, h2]
        · rw [if_pos h1, if_neg h2]
          push Not at h2
          have ht : ν / γbar ≤ 1 := (div_le_one hγb).2 h2
          nlinarith
      · have h2 : ¬ γbar < ν := fun h => h1 (lt_of_le_of_lt hγγ h)
        rw [if_neg h1, if_neg h2]
        have ht : ν / γbar ≤ ν / γ := div_le_div_of_nonneg_left hν hγ hγγ
        nlinarith
