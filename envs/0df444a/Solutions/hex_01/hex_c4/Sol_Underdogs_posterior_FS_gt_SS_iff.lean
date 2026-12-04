-- Prove2me | solution 1 for Underdogs.posterior_FS_gt_SS_iff
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T21:25:13.91369+00:00
-- url     : https://prove2.me/submissions/b00f9974-1718-4acd-aa24-1319ffc65fb3

import Mathlib
import Definitions.hex_2e.hex_c8.Def_Underdogs_Params_Standing
import Definitions.hex_b3.hex_d2.Def_Underdogs_Params_posteriorHigh

open MeasureTheory ProbabilityTheory Underdogs

private lemma posteriorHigh_closed (P : Params) (o₁ : Bool)
    (ha : 0 < P.mass (Quality.H, o₁, true)) (hb : 0 < P.mass (Quality.L, o₁, true)) :
    P.posteriorHigh o₁ true = P.mass (Quality.H, o₁, true) /
      (P.mass (Quality.H, o₁, true) + P.mass (Quality.L, o₁, true)) := by
  have huniv : (Finset.univ : Finset Quality) = {Quality.H, Quality.L} := rfl
  have hlaw : ∀ A : Set (Quality × Bool × Bool),
      P.jointLaw A = ∑ ω, ENNReal.ofReal (P.mass ω) * A.indicator 1 ω := by
    intro A
    simp [Params.jointLaw, Measure.dirac_apply' _ (Set.Finite.measurableSet (Set.toFinite A))]
  have hHL : Quality.H ∉ ({Quality.L} : Finset Quality) := by decide
  have hs : P.jointLaw {ω : Quality × Bool × Bool | ω.2 = (o₁, true)} =
      ENNReal.ofReal (P.mass (Quality.H, o₁, true)) +
        ENNReal.ofReal (P.mass (Quality.L, o₁, true)) := by
    rw [hlaw]
    cases o₁ <;> simp [Fintype.sum_prod_type, huniv, Finset.sum_insert hHL, Set.indicator]
  have hst : P.jointLaw ({ω : Quality × Bool × Bool | ω.2 = (o₁, true)} ∩
      {ω | ω.1 = Quality.H}) = ENNReal.ofReal (P.mass (Quality.H, o₁, true)) := by
    rw [hlaw]
    cases o₁ <;> simp [Fintype.sum_prod_type, huniv, Finset.sum_insert hHL, Set.indicator]
  unfold Params.posteriorHigh
  rw [cond_apply (Set.Finite.measurableSet (Set.toFinite _)), hs, hst,
    ← ENNReal.ofReal_add ha.le hb.le, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal ha.le]
  ring

theorem solution (P : Params) (hP : P.Standing) :
    P.posteriorHigh false true > P.posteriorHigh true true ↔
      (1 - P.ph) / (1 - P.pl) * (P.phF / P.plF) > P.ph / P.pl * (P.phS / P.plS) := by
  obtain ⟨⟨h1, h2⟩, ⟨l1, l2⟩, ⟨hs1, -⟩, ⟨ls1, -⟩, ⟨hf1, -⟩, ⟨lf1, -⟩⟩ := hP
  have h1' : 0 < 1 - P.ph := by linarith
  have l1' : 0 < 1 - P.pl := by linarith
  have mHF : P.mass (Quality.H, false, true) = 1 / 2 * (1 - P.ph) * P.phF := by
    simp [Params.mass]
  have mLF : P.mass (Quality.L, false, true) = 1 / 2 * (1 - P.pl) * P.plF := by
    simp [Params.mass]
  have mHS : P.mass (Quality.H, true, true) = 1 / 2 * P.ph * P.phS := by
    simp [Params.mass]
  have mLS : P.mass (Quality.L, true, true) = 1 / 2 * P.pl * P.plS := by
    simp [Params.mass]
  rw [posteriorHigh_closed P false (by rw [mHF]; positivity) (by rw [mLF]; positivity),
    posteriorHigh_closed P true (by rw [mHS]; positivity) (by rw [mLS]; positivity),
    mHF, mLF, mHS, mLS, gt_iff_lt, gt_iff_lt, div_lt_div_iff₀ (by positivity) (by positivity),
    div_mul_div_comm, div_mul_div_comm, div_lt_div_iff₀ (by positivity) (by positivity)]
  constructor <;> intro h <;> nlinarith [mul_pos (mul_pos h1 hs1) (mul_pos l1' lf1),
    mul_pos (mul_pos l1 ls1) (mul_pos h1' hf1)]
