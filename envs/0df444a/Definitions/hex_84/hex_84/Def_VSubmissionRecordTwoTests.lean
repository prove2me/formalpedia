-- Prove2me | Definitions.hex_84.hex_84.Def_VSubmissionRecordTwoTests
-- name    : VSubmissionRecordTwoTests
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T08:41:23.081219+00:00
-- url     : https://prove2.me/theorems/84846ae6-9c0b-530b-b73a-b15de93c50bb
-- title:
--   Van der Waerden module Submission.Record.TwoTests
-- statement:
--   Module `Submission.Record.TwoTests` of the uniform van der Waerden lower-bound construction (anchored repeats; every real coefficient c<1/8 works with a threshold uniform in the number of colors). Definitions and proved lemmas from mvp593/math van-der-waerden, retargeted to Lean v4.33.1.
-- source:
--   mvp593/math van-der-waerden/publish (Apache-2.0). Retargeted v4.34.1->v4.33.1 (Basic imports, ite/dite/prod renames incl. GroupWithZero import, convert and gcongr fixes).

import Definitions.hex_2b.hex_91.Def_VSubmissionRecordShortPeriodEvents
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

namespace OAI.QuantitativeVanDerWaerden

open scoped Classical

/-- Indices for the two-test family: words from `words` with at least half
their positions light at cutoff `M`. -/
abbrev fixedTwoIndex {L : Type} [Fintype L] [DecidableEq L] {k : ℕ}
    (words : Finset (Fin k → L)) (M : ℕ) : Type :=
  {w // w ∈ words.filter fun w => (k : ℝ) / 2 ≤ (lightPositions w M).card}

theorem fixed_two_tests {L : Type} [Fintype L] [DecidableEq L] {k M N : ℕ}
    (words : Finset (Fin k → L)) (hk : 0 < k) (hM : 0 < M) (hMk : M ≤ k)
    (ε : ℝ) (he : 0 < ε) (hlarge : 2 + Real.log 2 ≤ ε ^ 2 * M / 2)
    (hfirst : (words.card : ℝ) * Real.exp (-(ε ^ 2 * k / 2)) ≤ 1 / (8 * k))
    (hsecond : (N : ℝ) * Real.exp (-(ε ^ 2 * M / 2)) ≤ 1 / (8 * k))
    (hinc : ∀ β, (words.filter fun w => ¬ Function.Injective w ∧
      β ∈ Finset.univ.image w).card ≤ N) :
    ∃ color : L → Bool, ∀ w ∈ words, (k : ℝ) / 2 ≤ (lightPositions w M).card →
      color ∉ shortBad w M ε := by
  classical
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hkne : (k : ℝ) ≠ 0 := ne_of_gt hkR
  have hε2 : (0 : ℝ) ≤ ε ^ 2 := by positivity
  -- The large-deviation hypothesis at scale `M` implies the same lower bound
  -- at any larger scale.
  have ht : ∀ X : ℕ, M ≤ X → 2 + Real.log 2 ≤ ε ^ 2 * (X : ℝ) / 2 := by
    intro X hX
    have hcast : (M : ℝ) ≤ X := by exact_mod_cast hX
    have hmul := mul_le_mul_of_nonneg_left hcast hε2
    linarith
  -- Halving the exponent still leaves enough room to absorb the factor `2`
  -- and the local-lemma factor `exp (-1/2)`.
  have htwo_exp : ∀ X : ℕ, M ≤ X →
      2 * Real.exp (-(ε ^ 2 * (X : ℝ))) ≤
        Real.exp (-(ε ^ 2 * (X : ℝ) / 2)) * Real.exp (-(1 / 2 : ℝ)) := by
    intro X hX
    have htX := ht X hX
    have heq : (2 : ℝ) * Real.exp (-(ε ^ 2 * (X : ℝ))) =
        Real.exp (Real.log 2 - ε ^ 2 * (X : ℝ)) := by
      rw [Real.exp_sub, Real.exp_log (by norm_num : (0 : ℝ) < 2),
        Real.exp_neg, div_eq_mul_inv]
    calc
      2 * Real.exp (-(ε ^ 2 * (X : ℝ)))
          = Real.exp (Real.log 2 - ε ^ 2 * (X : ℝ)) := heq
      _ ≤ Real.exp (-(ε ^ 2 * (X : ℝ) / 2) - 1 / 2) :=
          Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp (-(ε ^ 2 * (X : ℝ) / 2)) * Real.exp (-(1 / 2 : ℝ)) := by
          rw [← Real.exp_add]
          congr 1
  have hhalf_exp : ∀ X : ℕ, M ≤ X → Real.exp (-(ε ^ 2 * (X : ℝ) / 2)) ≤ 1 / 2 := by
    intro X hX
    have htX := ht X hX
    calc
      Real.exp (-(ε ^ 2 * (X : ℝ) / 2)) ≤ Real.exp (-Real.log 2) :=
        Real.exp_le_exp.mpr (by linarith)
      _ = 1 / 2 := by
          rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
          norm_num
  -- Multiplicities of an injective word are at most one.
  have hmult1 : ∀ w : Fin k → L, Function.Injective w → ∀ b,
      wordMultiplicity w b ≤ 1 := by
    intro w hinj b
    by_contra hgt
    have hcard : 1 < (Finset.univ.filter fun j => w j = b).card :=
      Nat.lt_of_not_ge hgt
    obtain ⟨a, ha, c, hc, hne⟩ := Finset.one_lt_card.mp hcard
    have haw : w a = b := (Finset.mem_filter.mp ha).2
    have hcw : w c = b := (Finset.mem_filter.mp hc).2
    exact hne (hinj (by rw [haw, hcw]))
  -- Dependence of each bad event on its light support.
  have hdep : ∀ i : fixedTwoIndex words M,
      FiniteProbability.DependsOn (lightSupport i.1 M) (shortBad i.1 M ε) := by
    intro i
    exact weightedBad_depends (lightSupport i.1 M)
      (fun b => (wordMultiplicity i.1 b : ℝ)) ε
  -- Weights: one exponential scale for injective words, another for the rest.
  have hz : ∀ i : fixedTwoIndex words M, 0 <
      (if Function.Injective i.1 then Real.exp (-(ε ^ 2 * (k : ℝ) / 2))
       else Real.exp (-(ε ^ 2 * (M : ℝ) / 2))) := by
    intro i
    split <;> exact Real.exp_pos _
  have hzhalf : ∀ i : fixedTwoIndex words M,
      (if Function.Injective i.1 then Real.exp (-(ε ^ 2 * (k : ℝ) / 2))
       else Real.exp (-(ε ^ 2 * (M : ℝ) / 2))) ≤ 1 / 2 := by
    intro i
    split_ifs with hi
    · exact hhalf_exp k hMk
    · exact hhalf_exp M le_rfl
  -- Incidence: at most `words.card` injective indices and at most `N`
  -- non-injective indices can contain a given label.
  have hincident : ∀ β : L,
      ∑ j ∈ Finset.univ.filter (fun j : fixedTwoIndex words M =>
          β ∈ lightSupport j.1 M),
        (if Function.Injective j.1 then Real.exp (-(ε ^ 2 * (k : ℝ) / 2))
         else Real.exp (-(ε ^ 2 * (M : ℝ) / 2))) ≤ 1 / (4 * (k : ℝ)) := by
    intro β
    set S := Finset.univ.filter (fun j : fixedTwoIndex words M =>
      β ∈ lightSupport j.1 M) with hS
    have hcardInj : (S.filter (fun j : fixedTwoIndex words M =>
        Function.Injective j.1)).card ≤ words.card := by
      apply Finset.card_le_card_of_injOn (fun j : fixedTwoIndex words M => j.1)
      · intro j _
        exact (Finset.mem_filter.mp j.2).1
      · intro a _ b _ hab
        exact Subtype.ext hab
    have hcardNon : (S.filter (fun j : fixedTwoIndex words M =>
        ¬ Function.Injective j.1)).card ≤ N := by
      apply le_trans _ (hinc β)
      apply Finset.card_le_card_of_injOn (fun j : fixedTwoIndex words M => j.1)
      · intro j hj
        have hjS : β ∈ lightSupport j.1 M := by
          have hj1 := (Finset.mem_filter.mp hj).1
          exact (Finset.mem_filter.mp hj1).2
        have himage : β ∈ Finset.univ.image j.1 :=
          (Finset.mem_filter.mp hjS).1
        have hjN : ¬ Function.Injective j.1 := (Finset.mem_filter.mp hj).2
        apply Finset.mem_filter.mpr
        exact ⟨(Finset.mem_filter.mp j.2).1, hjN, himage⟩
      · intro a _ b _ hab
        exact Subtype.ext hab
    have hInjSum : (∑ j ∈ S.filter (fun j : fixedTwoIndex words M =>
          Function.Injective j.1),
        (if Function.Injective j.1 then Real.exp (-(ε ^ 2 * (k : ℝ) / 2))
         else Real.exp (-(ε ^ 2 * (M : ℝ) / 2)))) ≤
        (words.card : ℝ) * Real.exp (-(ε ^ 2 * (k : ℝ) / 2)) := by
      calc
        _ = ∑ j ∈ S.filter (fun j : fixedTwoIndex words M =>
              Function.Injective j.1), Real.exp (-(ε ^ 2 * (k : ℝ) / 2)) := by
            apply Finset.sum_congr rfl
            intro j hj
            simp [(Finset.mem_filter.mp hj).2]
        _ = ((S.filter (fun j : fixedTwoIndex words M =>
              Function.Injective j.1)).card : ℝ) *
              Real.exp (-(ε ^ 2 * (k : ℝ) / 2)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (words.card : ℝ) * Real.exp (-(ε ^ 2 * (k : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcardInj)
              (Real.exp_pos _).le
    have hNonSum : (∑ j ∈ S.filter (fun j : fixedTwoIndex words M =>
          ¬ Function.Injective j.1),
        (if Function.Injective j.1 then Real.exp (-(ε ^ 2 * (k : ℝ) / 2))
         else Real.exp (-(ε ^ 2 * (M : ℝ) / 2)))) ≤
        (N : ℝ) * Real.exp (-(ε ^ 2 * (M : ℝ) / 2)) := by
      calc
        _ = ∑ j ∈ S.filter (fun j : fixedTwoIndex words M =>
              ¬ Function.Injective j.1), Real.exp (-(ε ^ 2 * (M : ℝ) / 2)) := by
            apply Finset.sum_congr rfl
            intro j hj
            simp [(Finset.mem_filter.mp hj).2]
        _ = ((S.filter (fun j : fixedTwoIndex words M =>
              ¬ Function.Injective j.1)).card : ℝ) *
              Real.exp (-(ε ^ 2 * (M : ℝ) / 2)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (N : ℝ) * Real.exp (-(ε ^ 2 * (M : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcardNon)
              (Real.exp_pos _).le
    have hsplit :
        (∑ j ∈ S, (if Function.Injective j.1 then
            Real.exp (-(ε ^ 2 * (k : ℝ) / 2))
          else Real.exp (-(ε ^ 2 * (M : ℝ) / 2)))) =
        (∑ j ∈ S.filter (fun j : fixedTwoIndex words M =>
            Function.Injective j.1),
          (if Function.Injective j.1 then Real.exp (-(ε ^ 2 * (k : ℝ) / 2))
           else Real.exp (-(ε ^ 2 * (M : ℝ) / 2)))) +
        (∑ j ∈ S.filter (fun j : fixedTwoIndex words M =>
            ¬ Function.Injective j.1),
          (if Function.Injective j.1 then Real.exp (-(ε ^ 2 * (k : ℝ) / 2))
           else Real.exp (-(ε ^ 2 * (M : ℝ) / 2)))) :=
      (Finset.sum_filter_add_sum_filter_not S
        (fun j : fixedTwoIndex words M => Function.Injective j.1)
        (fun j : fixedTwoIndex words M =>
          if Function.Injective j.1 then Real.exp (-(ε ^ 2 * (k : ℝ) / 2))
          else Real.exp (-(ε ^ 2 * (M : ℝ) / 2)))).symm
    rw [hsplit]
    have hquarter : (1 : ℝ) / (8 * k) + 1 / (8 * k) = 1 / (4 * (k : ℝ)) := by
      field_simp
      ring
    calc
      _ ≤ (words.card : ℝ) * Real.exp (-(ε ^ 2 * (k : ℝ) / 2)) +
            (N : ℝ) * Real.exp (-(ε ^ 2 * (M : ℝ) / 2)) :=
          add_le_add hInjSum hNonSum
      _ ≤ 1 / (8 * (k : ℝ)) + 1 / (8 * (k : ℝ)) := add_le_add hfirst hsecond
      _ = 1 / (4 * (k : ℝ)) := hquarter
  -- Margins: each tail is absorbed by its weight and the factor
  -- `exp (-2 * card * B) ≥ exp (-1/2)`.
  have hmargin : ∀ i : fixedTwoIndex words M,
      FiniteProbability.prob (FiniteProbability.bernoulliWeight (1 / 2))
          (shortBad i.1 M ε) ≤
        (if Function.Injective i.1 then Real.exp (-(ε ^ 2 * (k : ℝ) / 2))
         else Real.exp (-(ε ^ 2 * (M : ℝ) / 2))) *
          Real.exp (-2 * (((lightSupport i.1 M).card : ℝ) * (1 / (4 * (k : ℝ))))) := by
    intro i
    have hlight : (k : ℝ) / 2 ≤ (lightPositions i.1 M).card :=
      (Finset.mem_filter.mp i.2).2
    have hmass : (1 / 2 : ℝ) * k ≤
        ∑ b ∈ lightSupport i.1 M, (wordMultiplicity i.1 b : ℝ) := by
      rw [light_positions_count]
      linarith
    have hcardle : ((lightSupport i.1 M).card : ℝ) ≤ k := by
      exact_mod_cast lightSupport_card_le i.1 M
    have hfactor : Real.exp (-(1 / 2 : ℝ)) ≤
        Real.exp (-2 * (((lightSupport i.1 M).card : ℝ) * (1 / (4 * (k : ℝ))))) := by
      apply Real.exp_le_exp.mpr
      have hle : 2 * (((lightSupport i.1 M).card : ℝ) * (1 / (4 * (k : ℝ)))) ≤ 1 / 2 := by
        have heq : 2 * (((lightSupport i.1 M).card : ℝ) * (1 / (4 * (k : ℝ)))) =
            ((lightSupport i.1 M).card : ℝ) / (2 * (k : ℝ)) := by
          field_simp
          ring
        rw [heq, div_le_iff₀ (by positivity : (0 : ℝ) < 2 * k)]
        linarith
      linarith
    by_cases hinj : Function.Injective i.1
    · simp only [hinj, ite_true]
      have hw : ∀ b ∈ lightSupport i.1 M, 0 ≤ (wordMultiplicity i.1 b : ℝ) ∧
          (wordMultiplicity i.1 b : ℝ) ≤ 1 := by
        intro b _
        exact ⟨by positivity, by exact_mod_cast hmult1 i.1 hinj b⟩
      have htailRaw := weightedBad_tail (lightSupport i.1 M)
        (fun b => (wordMultiplicity i.1 b : ℝ)) ε 1 he.le one_pos hw
      have htail : FiniteProbability.prob
            (FiniteProbability.bernoulliWeight (1 / 2)) (shortBad i.1 M ε) ≤
          2 * Real.exp (-(ε ^ 2 * (k : ℝ))) := by
        apply le_trans htailRaw
        apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 2)
        apply Real.exp_le_exp.mpr
        have hsum : (k : ℝ) / 2 ≤
            ∑ b ∈ lightSupport i.1 M, (wordMultiplicity i.1 b : ℝ) := by
          rw [light_positions_count]
          exact hlight
        have hmul := mul_le_mul_of_nonneg_left hsum hε2
        simp only [div_one]
        linarith
      exact htail.trans ((htwo_exp k hMk).trans
        (mul_le_mul_of_nonneg_left hfactor (Real.exp_pos _).le))
    · simp only [hinj, ite_false]
      have htailRaw := shortBad_tail i.1 hk hM ε (1 / 2) he.le hmass
      have htail : FiniteProbability.prob
            (FiniteProbability.bernoulliWeight (1 / 2)) (shortBad i.1 M ε) ≤
          2 * Real.exp (-(ε ^ 2 * (M : ℝ))) := by
        apply le_trans htailRaw
        apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 2)
        exact Real.exp_le_exp.mpr (le_of_eq (by ring))
      exact htail.trans ((htwo_exp M le_rfl).trans
        (mul_le_mul_of_nonneg_left hfactor (Real.exp_pos _).le))
  obtain ⟨color, hcolor⟩ := fair_exists_of_support_margins
    (fun i : fixedTwoIndex words M => lightSupport i.1 M)
    (fun i : fixedTwoIndex words M => shortBad i.1 M ε)
    (fun i : fixedTwoIndex words M =>
      if Function.Injective i.1 then Real.exp (-(ε ^ 2 * (k : ℝ) / 2))
      else Real.exp (-(ε ^ 2 * (M : ℝ) / 2)))
    hdep hz hzhalf (1 / (4 * (k : ℝ))) hincident hmargin
  refine ⟨color, ?_⟩
  intro w hw hlight
  exact hcolor ⟨w, Finset.mem_filter.mpr ⟨hw, hlight⟩⟩

end OAI.QuantitativeVanDerWaerden


