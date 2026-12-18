-- Prove2me | solution 1 for ScreeningTollsDamages.Gen.efficiency
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T06:05:15.669035+00:00
-- url     : https://prove2.me/submissions/3a4fce52-0540-45a0-94bb-134088ac4af3

import Mathlib
import Definitions.hex_62.hex_ec.Def_ScreeningTollsDamages_Mechanism
import Definitions.hex_66.hex_b2.Def_ScreeningTollsDamages_Assumption1
import Definitions.hex_f8.hex_9f.Def_ScreeningTollsDamages_tollMech

open MeasureTheory ScreeningTollsDamages ScreeningTollsDamages.Mechanism

namespace INFTF

theorem choice_A (cA cB : ℝ) (q : ℝ × ℝ) :
    tollChoice cA cB q = some Good.A ↔ (0 < q.1 - cA ∧ q.2 - cB ≤ q.1 - cA) := by
  unfold tollChoice; split_ifs with h1 h2 <;> simp_all

theorem choice_B (cA cB : ℝ) (q : ℝ × ℝ) :
    tollChoice cA cB q = some Good.B ↔
      (¬ (0 < q.1 - cA ∧ q.2 - cB ≤ q.1 - cA) ∧ (0 < q.2 - cB ∧ q.1 - cA < q.2 - cB)) := by
  unfold tollChoice; split_ifs with h1 h2 <;> simp_all

theorem util_eq (cA cB : ℝ) (p q : ℝ × ℝ) :
    (tollMech cA cB).util p q =
      if (0 < q.1 - cA ∧ q.2 - cB ≤ q.1 - cA) then p.1 - cA
      else if (0 < q.2 - cB ∧ q.1 - cA < q.2 - cB) then p.2 - cB else 0 := by
  by_cases h1 : (0 < q.1 - cA ∧ q.2 - cB ≤ q.1 - cA)
  · have hc := (choice_A cA cB q).2 h1
    simp only [Mechanism.util, tollMech, hc, value, if_pos h1]; ring
  · by_cases h2 : (0 < q.2 - cB ∧ q.1 - cA < q.2 - cB)
    · have hc := (choice_B cA cB q).2 ⟨h1, h2⟩
      simp only [Mechanism.util, tollMech, hc, value, if_neg h1, if_pos h2]; ring
    · have hc : tollChoice cA cB q = none := by
        unfold tollChoice; rw [if_neg (by simpa using h1), if_neg (by simpa using h2)]
      simp only [Mechanism.util, tollMech, hc, if_neg h1, if_neg h2]

theorem util_self (cA cB : ℝ) (q : ℝ × ℝ) :
    (tollMech cA cB).util q q = max (max (q.1 - cA) 0) (max (q.2 - cB) 0) := by
  rw [util_eq]
  split_ifs with h1 h2
  · rw [max_eq_left (by rcases h1 with ⟨h1, h1'⟩; exact max_le (le_max_of_le_left h1') (le_trans
      (le_of_lt h1) (le_max_left _ _))), max_eq_left h1.1.le]
  · rcases h2 with ⟨h, h'⟩
    rw [max_eq_left h.le]; exact (max_eq_right (max_le h'.le h.le)).symm
  · push Not at h1 h2
    have ha : q.1 - cA ≤ 0 := by
      by_contra hc; push Not at hc
      have := h1 hc
      have := h2 (by linarith)
      linarith
    have hb : q.2 - cB ≤ 0 := by
      by_contra hc; push Not at hc
      have := h2 hc
      have := h1 (by linarith)
      linarith
    simp [max_eq_right ha, max_eq_right hb]

theorem hsA (cA cB : ℝ) : MeasurableSet {q : ℝ × ℝ | 0 < q.1 - cA ∧ q.2 - cB ≤ q.1 - cA} :=
  (measurableSet_lt measurable_const (measurable_fst.sub_const _)).inter
    (measurableSet_le (measurable_snd.sub_const _) (measurable_fst.sub_const _))

theorem hsB (cA cB : ℝ) : MeasurableSet {q : ℝ × ℝ | 0 < q.2 - cB ∧ q.1 - cA < q.2 - cB} :=
  (measurableSet_lt measurable_const (measurable_snd.sub_const _)).inter
    (measurableSet_lt (measurable_fst.sub_const _) (measurable_snd.sub_const _))

end INFTF

open INFTF in
theorem INFTF.toll_feasible' {L : ℝ} (μ : Measure (ℝ × ℝ)) (sA sB cA cB : ℝ)
    (hmc : IsMarketClearing (typeSquare L) μ sA sB cA cB) :
    (tollMech cA cB).Feasible (typeSquare L) μ sA sB ∧
    ∀ q : ℝ × ℝ, (tollMech cA cB).util q q = max (max (q.1 - cA) 0) (max (q.2 - cB) 0) := by
  obtain ⟨hcA, hcB, hmA, hmB⟩ := hmc
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, hmA.le, hmB.le⟩, util_self cA cB⟩
  · intro q _
    refine ⟨?_, by simp [tollMech], by simp [tollMech]⟩
    simp only [tollMech]
    split <;> simp_all
  · have : (tollMech cA cB).toll = fun q =>
        if (0 < q.1 - cA ∧ q.2 - cB ≤ q.1 - cA) then cA
        else if (0 < q.2 - cB ∧ q.1 - cA < q.2 - cB) then cB else 0 := by
      funext q; simp only [tollMech, tollChoice]; split_ifs <;> rfl
    rw [this]
    exact Measurable.ite (hsA cA cB) measurable_const (Measurable.ite (hsB cA cB) measurable_const measurable_const)
  · simp only [tollMech]; exact measurable_const
  · have : {q : ℝ × ℝ | (tollMech cA cB).good q = some Good.A} =
        {q | 0 < q.1 - cA ∧ q.2 - cB ≤ q.1 - cA} := by
      ext q; simp only [tollMech, Set.mem_setOf_eq, Set.mem_inter_iff]; exact choice_A cA cB q
    rw [this]
    exact hsA cA cB
  · have : {q : ℝ × ℝ | (tollMech cA cB).good q = some Good.B} =
        {q : ℝ × ℝ | 0 < q.1 - cA ∧ q.2 - cB ≤ q.1 - cA}ᶜ ∩
          {q | 0 < q.2 - cB ∧ q.1 - cA < q.2 - cB} := by
      ext q; simp only [tollMech, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_compl_iff]
      exact choice_B cA cB q
    rw [this]
    exact (hsA cA cB).compl.inter (hsB cA cB)
  · intro p _ q _
    rw [util_self, util_eq]
    split_ifs
    · exact le_trans (le_max_left _ _) (le_max_left _ _)
    · exact le_trans (le_max_left _ _) (le_max_right _ _)
    · exact le_trans (le_max_right _ _) (le_max_left _ _)
  · intro p _
    rw [util_self]
    exact le_trans (le_max_right _ _) (le_max_left _ _)

namespace INFEff
open INFTF

theorem phi_eq (M : Mechanism) (q : ℝ × ℝ) :
    M.util q q + M.paid q =
      if M.good q = some Good.A then M.qual q * q.1
      else if M.good q = some Good.B then M.qual q * q.2 else 0 := by
  rcases h : M.good q with _ | g
  · simp [Mechanism.util, Mechanism.paid, h]
  · cases g <;> simp [Mechanism.util, Mechanism.paid, h, value]

end INFEff

open INFTF INFEff in
theorem solution {L : ℝ} (μ : Measure (ℝ × ℝ)) [IsFiniteMeasure μ] (hT : μ (typeSquare L)ᶜ = 0)
    (sA sB cA cB : ℝ) (hmc : IsMarketClearing (typeSquare L) μ sA sB cA cB)
    (M : Mechanism) (hM : M.Feasible (typeSquare L) μ sA sB) :
    ∫ q, (M.util q q + M.paid q) ∂μ ≤ ∫ q, ((tollMech cA cB).util q q + (tollMech cA cB).paid q) ∂μ := by
  set T := typeSquare L with hTdef
  have hTm : MeasurableSet T := measurableSet_Icc.prod measurableSet_Icc
  have hTae : ∀ᵐ q ∂μ, q ∈ T := ae_iff.mpr hT
  obtain ⟨⟨hW1, hWt, hWq, hWA, hWB⟩, hIC, hIR, hSA, hSB⟩ := hM
  obtain ⟨⟨⟨_, _, _, hTA, hTB⟩, _, _, _, _⟩, hu⟩ := toll_feasible' μ sA sB cA cB hmc
  obtain ⟨hcA, hcB, hmA, hmB⟩ := hmc
  set U : ℝ × ℝ → ℝ := fun q => max (max (q.1 - cA) 0) (max (q.2 - cB) 0) with hU
  have hUm : Measurable U := by
    simp only [hU]; fun_prop
  have hUi : Integrable U μ := by
    refine Integrable.of_bound hUm.aestronglyMeasurable (L + |cA| + |cB|) ?_
    filter_upwards [hTae] with q hq
    obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := hq
    have h5 := abs_nonneg cA; have h6 := abs_nonneg cB
    have h7 := neg_abs_le cA; have h8 := neg_abs_le cB
    rw [Real.norm_eq_abs, abs_of_nonneg (le_trans (le_max_right _ _) (le_max_left _ _))]
    refine max_le (max_le (by linarith) (by linarith)) (max_le (by linarith) (by linarith))
  set SA : Set (ℝ × ℝ) := {q | q ∈ T ∧ M.good q = some Good.A}
  set SB : Set (ℝ × ℝ) := {q | q ∈ T ∧ M.good q = some Good.B}
  set AS : Set (ℝ × ℝ) := {q | q ∈ T ∧ (tollMech cA cB).good q = some Good.A}
  set BS : Set (ℝ × ℝ) := {q | q ∈ T ∧ (tollMech cA cB).good q = some Good.B}
  have hSAm : MeasurableSet SA := hTm.inter hWA
  have hSBm : MeasurableSet SB := hTm.inter hWB
  have hASm : MeasurableSet AS := hTm.inter hTA
  have hBSm : MeasurableSet BS := hTm.inter hTB
  have hφm : Measurable (fun q => M.util q q + M.paid q) := by
    have e : (fun q => M.util q q + M.paid q) = fun q =>
        if M.good q = some Good.A then M.qual q * q.1
        else if M.good q = some Good.B then M.qual q * q.2 else 0 := funext (phi_eq M)
    rw [e]
    exact Measurable.ite hWA (hWq.mul measurable_fst)
      (Measurable.ite hWB (hWq.mul measurable_snd) measurable_const)
  have hφi : Integrable (fun q => M.util q q + M.paid q) μ := by
    refine Integrable.of_bound hφm.aestronglyMeasurable L ?_
    filter_upwards [hTae] with q hq
    obtain ⟨_, hx0, hx1⟩ := hW1 q hq
    obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := hq
    rw [phi_eq, Real.norm_eq_abs]
    split_ifs
    · rw [abs_of_nonneg (mul_nonneg hx0 h1)]; nlinarith
    · rw [abs_of_nonneg (mul_nonneg hx0 h3)]; nlinarith
    · simp; linarith
  have hRi : ∀ S : Set (ℝ × ℝ), MeasurableSet S → ∀ c : ℝ, Integrable (fun q => c * S.indicator 1 q) μ :=
    fun S hS c => ((integrable_const (1 : ℝ)).indicator hS).const_mul c
  have hR : ∀ S S' : Set (ℝ × ℝ), MeasurableSet S → MeasurableSet S' →
      ∫ q, (U q + cA * S.indicator 1 q + cB * S'.indicator 1 q) ∂μ =
        ∫ q, U q ∂μ + cA * μ.real S + cB * μ.real S' := by
    intro S S' hS hS'
    have i1 : Integrable (fun q => U q + cA * S.indicator 1 q) μ := hUi.add (hRi S hS cA)
    rw [integral_add i1 (hRi S' hS' cB), integral_add hUi (hRi S hS cA),
      integral_const_mul, integral_const_mul, integral_indicator_one hS, integral_indicator_one hS']
  -- step 1
  have step1 : ∫ q, (M.util q q + M.paid q) ∂μ ≤
      ∫ q, (U q + cA * SA.indicator 1 q + cB * SB.indicator 1 q) ∂μ := by
    refine integral_mono_ae hφi ((hUi.add (hRi SA hSAm cA)).add (hRi SB hSBm cB)) ?_
    filter_upwards [hTae] with q hq
    obtain ⟨_, hx0, hx1⟩ := hW1 q hq
    have hq' := hq
    obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := hq'
    rw [phi_eq]
    have hU0 : 0 ≤ U q := le_trans (le_max_right _ _) (le_max_left _ _)
    have hUa : q.1 - cA ≤ U q := le_trans (le_max_left _ _) (le_max_left _ _)
    have hUb : q.2 - cB ≤ U q := le_trans (le_max_left _ _) (le_max_right _ _)
    by_cases hA : M.good q = some Good.A
    · have i1 : SA.indicator (1 : ℝ × ℝ → ℝ) q = 1 := Set.indicator_of_mem (show q ∈ SA from ⟨hq, hA⟩) _
      have i2 : SB.indicator (1 : ℝ × ℝ → ℝ) q = 0 :=
        Set.indicator_of_notMem (fun h => by rw [h.2] at hA; cases hA) _
      rw [if_pos hA, i1, i2]; nlinarith
    · by_cases hB : M.good q = some Good.B
      · have i1 : SB.indicator (1 : ℝ × ℝ → ℝ) q = 1 := Set.indicator_of_mem (show q ∈ SB from ⟨hq, hB⟩) _
        have i2 : SA.indicator (1 : ℝ × ℝ → ℝ) q = 0 :=
          Set.indicator_of_notMem (fun h => hA h.2) _
        rw [if_neg hA, if_pos hB, i1, i2]; nlinarith
      · rw [if_neg hA, if_neg hB]
        have i1 : 0 ≤ SA.indicator (1 : ℝ × ℝ → ℝ) q :=
          Set.indicator_nonneg (fun _ _ => zero_le_one) _
        have i2 : 0 ≤ SB.indicator (1 : ℝ × ℝ → ℝ) q :=
          Set.indicator_nonneg (fun _ _ => zero_le_one) _
        nlinarith
  -- step 4
  have step4 : ∫ q, ((tollMech cA cB).util q q + (tollMech cA cB).paid q) ∂μ =
      ∫ q, (U q + cA * AS.indicator 1 q + cB * BS.indicator 1 q) ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hTae] with q hq
    rw [hu q]
    rcases h : tollChoice cA cB q with _ | g
    · have i1 : AS.indicator (1 : ℝ × ℝ → ℝ) q = 0 :=
        Set.indicator_of_notMem (fun hh => by
          have := hh.2; simp only [tollMech] at this; rw [h] at this; cases this) _
      have i2 : BS.indicator (1 : ℝ × ℝ → ℝ) q = 0 :=
        Set.indicator_of_notMem (fun hh => by
          have := hh.2; simp only [tollMech] at this; rw [h] at this; cases this) _
      rw [i1, i2]; simp [Mechanism.paid, tollMech, h, hU]
    · cases g
      · have i1 : AS.indicator (1 : ℝ × ℝ → ℝ) q = 1 :=
          Set.indicator_of_mem (show q ∈ AS from ⟨hq, by simp only [tollMech]; exact h⟩) _
        have i2 : BS.indicator (1 : ℝ × ℝ → ℝ) q = 0 :=
          Set.indicator_of_notMem (fun hh => by
            have := hh.2; simp only [tollMech] at this; rw [h] at this; cases this) _
        rw [i1, i2]; simp [Mechanism.paid, tollMech, h, hU]
      · have i1 : AS.indicator (1 : ℝ × ℝ → ℝ) q = 0 :=
          Set.indicator_of_notMem (fun hh => by
            have := hh.2; simp only [tollMech] at this; rw [h] at this; cases this) _
        have i2 : BS.indicator (1 : ℝ × ℝ → ℝ) q = 1 :=
          Set.indicator_of_mem (show q ∈ BS from ⟨hq, by simp only [tollMech]; exact h⟩) _
        rw [i1, i2]; simp [Mechanism.paid, tollMech, h, hU]
  rw [step4, hR AS BS hASm hBSm]
  refine le_trans step1 ?_
  rw [hR SA SB hSAm hSBm]
  have mA : μ.real SA ≤ μ.real AS := by
    unfold Measure.real
    refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
    have : μ AS = ENNReal.ofReal sA := hmA
    rw [this]; exact hSA
  have mB : μ.real SB ≤ μ.real BS := by
    unfold Measure.real
    refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
    have : μ BS = ENNReal.ofReal sB := hmB
    rw [this]; exact hSB
  nlinarith [mul_le_mul_of_nonneg_left mA hcA, mul_le_mul_of_nonneg_left mB hcB]
