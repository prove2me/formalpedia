-- Prove2me | solution 1 for WatsonPseudodeterminism.MASeparation.LB.goodApprox_of_random
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T02:28:48.304045+00:00
-- url     : https://prove2.me/submissions/4e7a6506-3986-4969-91e8-9e233040545c

import Definitions.hex_2a.hex_1d.Def_WatsonPD_LB

open WatsonPseudodeterminism.MASeparation
open WatsonPseudodeterminism.MASeparation.LB
open scoped ENNReal

namespace PROTAvg

theorem exp_err_le {X Y : Type} (D : RandomProtocol X Y)
    (F' : X → Y → Bool) (V : Set (X × Y)) (ε : ℝ)
    (hε : ∀ p ∈ V, (D.toOuterMeasure {P | P.eval p.1 p.2 ≠ F' p.1 p.2}).toReal ≤ ε)
    (T : Finset (X × Y)) (hT : (↑T : Set (X × Y)) ⊆ V) :
    ∑' P, D P * (errCount P F' T : ℝ≥0∞) ≤ T.card * ENNReal.ofReal ε := by
  have h1 : ∀ P : Protocol X Y, (errCount P F' T : ℝ≥0∞) =
      ∑ p ∈ T, (if P.eval p.1 p.2 ≠ F' p.1 p.2 then 1 else 0) := by
    intro P
    unfold errCount
    rw [Finset.card_filter]; push_cast; rfl
  simp_rw [h1, Finset.mul_sum]
  rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  have h2 : ∀ p ∈ T, ∑' P, D P * (if P.eval p.1 p.2 ≠ F' p.1 p.2 then (1 : ℝ≥0∞) else 0) ≤
      ENNReal.ofReal ε := by
    intro p hp
    have e : ∑' P, D P * (if P.eval p.1 p.2 ≠ F' p.1 p.2 then (1 : ℝ≥0∞) else 0) =
        D.toOuterMeasure {P | P.eval p.1 p.2 ≠ F' p.1 p.2} := by
      rw [PMF.toOuterMeasure_apply]
      congr 1; funext P
      by_cases hP : P.eval p.1 p.2 ≠ F' p.1 p.2
      · rw [Set.indicator_of_mem (show P ∈ {P : Protocol X Y | P.eval p.1 p.2 ≠ F' p.1 p.2} from hP)]
        simp [hP]
      · rw [Set.indicator_of_notMem (show P ∉ {P : Protocol X Y | P.eval p.1 p.2 ≠ F' p.1 p.2} from hP)]
        simp [hP]
    rw [e]
    have hne : D.toOuterMeasure {P | P.eval p.1 p.2 ≠ F' p.1 p.2} ≠ ⊤ := by
      rw [PMF.toOuterMeasure_apply]; exact D.tsum_coe_indicator_ne_top _
    rw [← ENNReal.ofReal_toReal hne]
    exact ENNReal.ofReal_le_ofReal (hε p (hT hp))
  calc ∑ p ∈ T, ∑' P, D P * (if P.eval p.1 p.2 ≠ F' p.1 p.2 then (1 : ℝ≥0∞) else 0)
      ≤ ∑ _p ∈ T, ENNReal.ofReal ε := Finset.sum_le_sum h2
    _ = T.card * ENNReal.ofReal ε := by rw [Finset.sum_const, nsmul_eq_mul]

theorem inv_card_mul_le {α : Type} (T : Finset α) :
    (T.card : ℝ≥0∞)⁻¹ * T.card ≤ 1 := by
  by_cases h : T.card = 0
  · simp [h]
  · rw [ENNReal.inv_mul_cancel (by exact_mod_cast h) (by simp)]

theorem conv {α : Type} (T : Finset α) (e : ℕ) (ε : ℝ)
    (hc : (T.card : ℝ≥0∞)⁻¹ * e ≤ 2 * ENNReal.ofReal ε)
    (hε0 : T.Nonempty → 0 ≤ ε) (he0 : T = ∅ → e = 0) : (e : ℝ) ≤ 2 * ε * T.card := by
  rcases T.eq_empty_or_nonempty with h | h
  · simp [he0 h, h]
  · have hε := hε0 h
    have hcard : (T.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Finset.card_pos.2 h).ne'
    have : (e : ℝ≥0∞) ≤ T.card * (2 * ENNReal.ofReal ε) := by
      calc (e : ℝ≥0∞) = T.card * ((T.card : ℝ≥0∞)⁻¹ * e) := by
            rw [← mul_assoc, ENNReal.mul_inv_cancel hcard (by simp), one_mul]
        _ ≤ T.card * (2 * ENNReal.ofReal ε) := by gcongr
    have h2 := ENNReal.toReal_mono (by simp [ENNReal.mul_eq_top]) this
    simp only [ENNReal.toReal_natCast, ENNReal.toReal_mul, ENNReal.toReal_ofReal hε] at h2
    norm_num at h2; linarith

end PROTAvg

theorem solution {X Y : Type} (D : RandomProtocol X Y) (d : ℕ) (hD : DepthBound D d)
    (F' : X → Y → Bool) (V : Set (X × Y)) (ε : ℝ)
    (hε : ∀ p ∈ V, (D.toOuterMeasure {P | P.eval p.1 p.2 ≠ F' p.1 p.2}).toReal ≤ ε) :
    GoodApprox d F' V ε := by
  intro T₁ T₂ h1 h2
  set c1 : ℝ≥0∞ := (T₁.card : ℝ≥0∞)⁻¹
  set c2 : ℝ≥0∞ := (T₂.card : ℝ≥0∞)⁻¹
  let g : Protocol X Y → ℝ≥0∞ := fun P =>
    c1 * (errCount P F' T₁ : ℝ≥0∞) + c2 * (errCount P F' T₂ : ℝ≥0∞)
  have hE : ∑' P, D P * g P ≤ 2 * ENNReal.ofReal ε := by
    have e : ∀ P, D P * g P = c1 * (D P * errCount P F' T₁) + c2 * (D P * errCount P F' T₂) := by
      intro P; simp only [g]; ring
    simp_rw [e]
    rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
    have a1 := PROTAvg.exp_err_le D F' V ε hε T₁ h1
    have a2 := PROTAvg.exp_err_le D F' V ε hε T₂ h2
    calc c1 * ∑' P, D P * (errCount P F' T₁ : ℝ≥0∞) + c2 * ∑' P, D P * (errCount P F' T₂ : ℝ≥0∞)
        ≤ c1 * (T₁.card * ENNReal.ofReal ε) + c2 * (T₂.card * ENNReal.ofReal ε) := by gcongr
      _ = (c1 * T₁.card) * ENNReal.ofReal ε + (c2 * T₂.card) * ENNReal.ofReal ε := by ring
      _ ≤ 1 * ENNReal.ofReal ε + 1 * ENNReal.ofReal ε := by
          gcongr
          · exact PROTAvg.inv_card_mul_le T₁
          · exact PROTAvg.inv_card_mul_le T₂
      _ = 2 * ENNReal.ofReal ε := by ring
  have hex : ∃ P ∈ D.support, g P ≤ 2 * ENNReal.ofReal ε := by
    by_contra hcon
    push Not at hcon
    obtain ⟨P0, hP0⟩ := D.support_nonempty
    have hlt : ∑' P, D P * (2 * ENNReal.ofReal ε) < ∑' P, D P * g P := by
      refine ENNReal.tsum_lt_tsum (i := P0) ?_ ?_ ?_
      · rw [ENNReal.tsum_mul_right, D.tsum_coe, one_mul]; simp [ENNReal.mul_eq_top]
      · intro P
        by_cases hP : P ∈ D.support
        · gcongr; exact (hcon P hP).le
        · rw [PMF.mem_support_iff, not_not] at hP; simp [hP]
      · exact ENNReal.mul_lt_mul_right hP0 (D.apply_ne_top P0) (hcon P0 hP0)
    rw [ENNReal.tsum_mul_right, D.tsum_coe, one_mul] at hlt
    exact absurd (lt_of_lt_of_le hlt hE) (lt_irrefl _)
  obtain ⟨P, hP, hg⟩ := hex
  have hε0 : ∀ T : Finset (X × Y), (↑T : Set (X × Y)) ⊆ V → T.Nonempty → 0 ≤ ε := by
    intro T hT ⟨p, hp⟩
    exact le_trans ENNReal.toReal_nonneg (hε p (hT hp))
  have he0 : ∀ (T : Finset (X × Y)), T = ∅ → errCount P F' T = 0 := by
    intro T hT; subst hT; simp [errCount]
  refine ⟨P, hD P hP, ?_, ?_⟩
  · exact PROTAvg.conv T₁ _ ε (le_trans le_self_add hg) (hε0 T₁ h1) (he0 T₁)
  · exact PROTAvg.conv T₂ _ ε (le_trans le_add_self hg) (hε0 T₂ h2) (he0 T₂)
