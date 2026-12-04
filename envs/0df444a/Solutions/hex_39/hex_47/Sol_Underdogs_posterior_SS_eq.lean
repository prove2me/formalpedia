-- Prove2me | solution 1 for Underdogs.posterior_SS_eq
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T21:22:28.557147+00:00
-- url     : https://prove2.me/submissions/a3b6d78f-abe8-4e88-9ab6-e938831461da

import Mathlib
import Definitions.hex_2e.hex_c8.Def_Underdogs_Params_Standing
import Definitions.hex_b3.hex_d2.Def_Underdogs_Params_posteriorHigh

open MeasureTheory ProbabilityTheory Underdogs

theorem solution (P : Params) (hP : P.Standing) :
    P.posteriorHigh true true =
        P.phS * P.ph * 0.5 / (P.phS * P.ph * 0.5 + P.plS * P.pl * 0.5) ∧
      P.posteriorHigh true true = 1 / (1 + P.plS * P.pl / (P.phS * P.ph)) := by
  obtain ⟨⟨h1, h2⟩, ⟨l1, l2⟩, ⟨hs1, hs2⟩, ⟨ls1, ls2⟩, -, -⟩ := hP
  have huniv : (Finset.univ : Finset Quality) = {Quality.H, Quality.L} := rfl
  have hlaw : ∀ A : Set (Quality × Bool × Bool),
      P.jointLaw A = ∑ ω, ENNReal.ofReal (P.mass ω) * A.indicator 1 ω := by
    intro A
    simp [Params.jointLaw, Measure.dirac_apply' _ (Set.Finite.measurableSet (Set.toFinite A))]
  have hHL : Quality.H ∉ ({Quality.L} : Finset Quality) := by decide
  have hs : P.jointLaw {ω : Quality × Bool × Bool | ω.2 = (true, true)} =
      ENNReal.ofReal (1 / 2 * P.ph * P.phS) + ENNReal.ofReal (1 / 2 * P.pl * P.plS) := by
    rw [hlaw]
    simp [Fintype.sum_prod_type, huniv, Finset.sum_insert hHL, Set.indicator, Params.mass]
  have hst : P.jointLaw ({ω : Quality × Bool × Bool | ω.2 = (true, true)} ∩
      {ω | ω.1 = Quality.H}) = ENNReal.ofReal (1 / 2 * P.ph * P.phS) := by
    rw [hlaw]
    simp [Fintype.sum_prod_type, huniv, Finset.sum_insert hHL, Set.indicator, Params.mass]
  have ha : 0 < 1 / 2 * P.ph * P.phS := by positivity
  have hb : 0 < 1 / 2 * P.pl * P.plS := by positivity
  have key : P.posteriorHigh true true =
      (1 / 2 * P.ph * P.phS) / (1 / 2 * P.ph * P.phS + 1 / 2 * P.pl * P.plS) := by
    unfold Params.posteriorHigh
    rw [cond_apply (Set.Finite.measurableSet (Set.toFinite _)), hs, hst,
      ← ENNReal.ofReal_add ha.le hb.le, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal ha.le]
    ring
  refine ⟨?_, ?_⟩ <;> rw [key]
  · congr 1 <;> ring
  · field_simp
