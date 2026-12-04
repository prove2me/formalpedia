-- Prove2me | solution 1 for Underdogs.condition_6_necessary_not_sufficient
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T22:21:27.642589+00:00
-- url     : https://prove2.me/submissions/286b04ac-46e9-4a5f-ae8f-112f40f03293

import Mathlib
import Definitions.hex_2e.hex_c8.Def_Underdogs_Params_Standing
import Definitions.hex_b3.hex_d2.Def_Underdogs_Params_posteriorHigh
import Definitions.hex_35.hex_9d.Def_Underdogs_ofResource
import Definitions.hex_fd.hex_53.Def_Underdogs_Condition6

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

/-- Eq. (4) in cross-multiplied form. -/
private lemma fs_gt_ss_iff (P : Params) (hP : P.Standing) :
    P.posteriorHigh false true > P.posteriorHigh true true ↔
      P.ph * P.phS * ((1 - P.pl) * P.plF) < (1 - P.ph) * P.phF * (P.pl * P.plS) := by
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
    mHF, mLF, mHS, mLS, gt_iff_lt, div_lt_div_iff₀ (by positivity) (by positivity)]
  constructor <;> intro h <;> nlinarith

theorem solution :
    (∀ (g : ℝ → ℝ → ℝ) (l h r1 r2 r3 : ℝ),
        (ofResource g l h r1 r2 r3).Standing → g l r2 ≤ g h r2 →
        (ofResource g l h r1 r2 r3).posteriorHigh false true >
          (ofResource g l h r1 r2 r3).posteriorHigh true true →
        Condition6 g l h r1 (r3 - r1)) ∧
    (∃ (g : ℝ → ℝ → ℝ) (l h r1 r2 r3 : ℝ),
        l < h ∧ r1 < r2 ∧ r2 < r3 ∧
        (∀ q r, 0 < g q r ∧ g q r < 1) ∧
        (∀ r, StrictMono fun q => g q r) ∧ (∀ q, StrictMono (g q)) ∧
        Condition6 g l h r1 (r3 - r1) ∧
        ¬ ((ofResource g l h r1 r2 r3).posteriorHigh false true >
            (ofResource g l h r1 r2 r3).posteriorHigh true true)) := by
  refine ⟨fun g l h r1 r2 r3 hP hle hgt => ?_, ?_⟩
  · have hP' := hP
    obtain ⟨⟨h1, h2⟩, ⟨l1, l2⟩, ⟨hs1, -⟩, ⟨ls1, -⟩, ⟨hf1, -⟩, ⟨lf1, -⟩⟩ := hP'
    simp only [ofResource] at h1 h2 l1 l2 hs1 ls1 hf1 lf1
    have key := (fs_gt_ss_iff _ hP).1 hgt
    simp only [ofResource] at key
    unfold Condition6
    rw [add_sub_cancel, gt_iff_lt, div_lt_div_iff₀ hf1 lf1]
    -- (1 - ph) pl ≤ ph (1 - pl), so key forces phS plF < phF plS
    have hA : (1 - g h r2) * g l r2 ≤ g h r2 * (1 - g l r2) := by nlinarith
    by_contra hc
    have hc' : g h r1 * g l r3 ≤ g h r3 * g l r1 := by nlinarith [not_lt.mp hc]
    nlinarith [mul_le_mul hA hc' (by positivity) (by nlinarith),
      mul_pos (mul_pos h1 hs1) (mul_pos (sub_pos.2 l2) lf1)]
  · have hpi := Real.pi_pos
    have hb : ∀ x, -(Real.pi / 2) < Real.arctan x ∧ Real.arctan x < Real.pi / 2 :=
      fun x => ⟨Real.neg_pi_div_two_lt_arctan x, Real.arctan_lt_pi_div_two x⟩
    refine ⟨fun q r => 1 / 2 + (Real.arctan q + Real.arctan r) / (2 * Real.pi),
      -1, 1, -1, 0, 1, by norm_num, by norm_num, by norm_num, fun q r => ?_, fun r => ?_,
      fun q => ?_, ?_, ?_⟩
    · obtain ⟨a1, a2⟩ := hb q
      obtain ⟨b1, b2⟩ := hb r
      constructor
      · have : -Real.pi < Real.arctan q + Real.arctan r := by linarith
        have : -(1 / 2 : ℝ) < (Real.arctan q + Real.arctan r) / (2 * Real.pi) := by
          rw [lt_div_iff₀ (by positivity)]; linarith
        linarith
      · have : (Real.arctan q + Real.arctan r) / (2 * Real.pi) < 1 / 2 := by
          rw [div_lt_iff₀ (by positivity)]; linarith
        linarith
    · intro a b hab
      have := Real.arctan_strictMono hab
      simp only
      gcongr
    · intro a b hab
      have := Real.arctan_strictMono hab
      simp only
      gcongr
    · unfold Condition6
      simp only [Real.arctan_one, Real.arctan_neg]
      norm_num
      field_simp
      norm_num
    · rw [fs_gt_ss_iff]
      · simp only [ofResource, Real.arctan_one, Real.arctan_neg, Real.arctan_zero]
        field_simp
        nlinarith [mul_pos hpi hpi]
      · refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
          simp only [ofResource, Real.arctan_one, Real.arctan_neg, Real.arctan_zero] <;>
          field_simp <;> nlinarith [mul_pos hpi hpi]
