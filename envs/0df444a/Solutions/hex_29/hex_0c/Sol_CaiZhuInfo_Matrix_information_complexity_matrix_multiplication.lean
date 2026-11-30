-- Prove2me | solution 1 for CaiZhuInfo.Matrix.information_complexity_matrix_multiplication
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T01:13:08.293912+00:00
-- url     : https://prove2.me/submissions/aa85d744-499c-40a6-b765-f6dec348c87a

import Mathlib
import Definitions.hex_63.hex_b4.Def_CaiZhuInfo_Matrix_matrixProduct
import Theorems.hex_9f.hex_e9.Thm_CaiZhuInfo_Matrix_protocol_cost_formula
import Theorems.hex_cc.hex_4e.Thm_CaiZhuInfo_Matrix_protocol_rectangle_error
import Theorems.hex_bf.hex_f0.Thm_CaiZhuInfo_Matrix_average_error_le_of_pointwise
import Theorems.hex_75.hex_1e.Thm_CaiZhuInfo_Matrix_exact_transcript_protocol
import Theorems.hex_fa.hex_4f.Thm_CaiZhuInfo_Matrix_mixture_protocol_upper
import Theorems.hex_c7.hex_d4.Thm_CaiZhuInfo_Matrix_rect_lower_bound
import Theorems.hex_da.hex_23.Thm_CaiZhuInfo_Matrix_reciprocal_rank_bound

open MeasureTheory
open scoped Classical ENNReal
open CaiZhuInfo.Matrix

namespace CZMainGlue

variable {F : Type} [Field F] [Fintype F]

theorem msc (a b : ℕ) : MeasurableSingletonClass (Mat F a b) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

theorem cost_lower (m t s : ℕ) (hm : 0 < m) (ht : 0 < t) (hts : t ≤ s)
    (P : Protocol (Mat F t m) (Mat F s m) (Mat F t s)) :
    0 ≤ P.informationCost (matrixPrior F t s m) ∧
    (m : ℝ) * t * logTwo (Fintype.card F) *
        (1 - (Fintype.card F : ℝ) ^ (t * s) / ((Fintype.card F : ℝ) ^ (t * s) - 1) *
          P.averageError (matrixPrior F t s m) matrixProduct) - c₀ * kappa F t s ≤
      P.informationCost (matrixPrior F t s m) ∧
    (P.averageError (matrixPrior F t s m) matrixProduct = 0 →
      (m : ℝ) * t * logTwo (Fintype.card F) ≤ P.informationCost (matrixPrior F t s m)) := by
  haveI := msc (F := F) t m
  haveI := msc (F := F) s m
  obtain ⟨hint, hcost⟩ := protocol_cost_formula P (matrixPrior F t s m)
  obtain ⟨a, b, ha, hb, hsum, hK, hEint, hErr⟩ := protocol_rectangle_error P (matrixPrior F t s m) matrixProduct
  have hfin : ∀ r, finiteCost (matrixPrior F t s m) (fun x y h => P.outcomeKernel r x y h) =
      finiteCost (matrixPrior F t s m) (fun x y h => a r h x * ∑ z, b r h z y) := by
    intro r; congr 1; funext x y h; exact hK r x y h
  let e : P.shared.Carrier → ℝ := fun r => ∑ x, ∑ y, mass (matrixPrior F t s m) (x, y) *
      ∑ h, ∑ z, (if z = matrixProduct x y then 0 else a r h x * b r h z y)
  have FL := fun r => rect_lower_bound m t s hm ht hts (a r) (b r) (ha r) (hb r) (hsum r)
  simp only at FL
  let Lc : ℝ := (m : ℝ) * t * logTwo (Fintype.card F)
  let Q : ℝ := (Fintype.card F : ℝ) ^ (t * s)
  have hcost' : P.informationCost (matrixPrior F t s m) =
      ∫ r, finiteCost (matrixPrior F t s m) (fun x y h => a r h x * ∑ z, b r h z y) ∂P.shared.law := by
    rw [hcost]; congr 1; funext r; exact hfin r
  have hint' : Integrable (fun r => finiteCost (matrixPrior F t s m) (fun x y h => a r h x * ∑ z, b r h z y))
      P.shared.law := by
    refine hint.congr (Filter.Eventually.of_forall fun r => hfin r)
  have hEint' : Integrable e P.shared.law := hEint
  have he0 : ∀ r, 0 ≤ e r := by
    intro r
    refine Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => mul_nonneg ?_ ?_
    · exact ENNReal.toReal_nonneg
    · refine Finset.sum_nonneg fun h _ => Finset.sum_nonneg fun z _ => ?_
      split_ifs
      · exact le_refl _
      · exact mul_nonneg (ha r h x) (hb r h z y)
  refine ⟨?_, ?_, ?_⟩
  · rw [hcost']
    exact integral_nonneg fun r => (FL r).1
  · rw [hcost', hErr]
    have h1 : ∫ r, ((Lc - c₀ * kappa F t s) - (Lc * (Q / (Q - 1))) * e r) ∂P.shared.law ≤
        ∫ r, finiteCost (matrixPrior F t s m) (fun x y h => a r h x * ∑ z, b r h z y) ∂P.shared.law := by
      apply integral_mono ((integrable_const _).sub (hEint'.const_mul _)) hint'
      intro r
      have key : ∀ (A c d B X : ℝ), A * (1 - c * d) - B ≤ X → (A - B) - A * c * d ≤ X := by
        intros A c d B X h; linarith
      exact key _ _ _ _ _ (FL r).2.1
    rw [integral_sub (integrable_const _) (hEint'.const_mul _), integral_const,
      integral_const_mul] at h1
    simp only [probReal_univ, one_smul] at h1
    have : ∫ r, e r ∂P.shared.law = ∫ r, ∑ x, ∑ y, mass (matrixPrior F t s m) (x, y) *
        ∑ h, ∑ z, (if z = matrixProduct x y then 0 else a r h x * b r h z y) ∂P.shared.law := rfl
    rw [← this]
    linarith
  · intro h0
    rw [hErr] at h0
    have hae : e =ᵐ[P.shared.law] 0 :=
      (integral_eq_zero_iff_of_nonneg he0 hEint').1 h0
    rw [hcost']
    have h2 : ∫ _r, Lc ∂P.shared.law ≤
        ∫ r, finiteCost (matrixPrior F t s m) (fun x y h => a r h x * ∑ z, b r h z y) ∂P.shared.law := by
      apply integral_mono_ae (integrable_const _) hint'
      filter_upwards [hae] with r hr
      exact (FL r).2.2 hr
    simpa [integral_const] using h2


set_option exponentiation.threshold 2000 in
theorem hnat : (273137088 : ℕ) ^ 250 < 2 ^ 1193 * 10000000 ^ 250 := by norm_num

theorem c0_lt : c₀ < 4.772 := by
  have hx : (16 + 8 * Real.sqrt 2 : ℝ) < 27.3137088 := by
    have h : Real.sqrt 2 < 1.4142136 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith
  have hpow : ((27.3137088 : ℝ)) ^ 250 < 2 ^ 1193 := by
    have : (27.3137088 : ℝ) = (273137088 : ℝ) / 10000000 := by norm_num
    rw [this, div_pow, div_lt_iff₀ (by positivity)]
    exact_mod_cast hnat
  have hpos : (0 : ℝ) < 16 + 8 * Real.sqrt 2 := by positivity
  unfold c₀ C₀ logTwo
  rw [Real.logb_lt_iff_lt_rpow (by norm_num) hpos]
  by_contra hcon
  push Not at hcon
  have h1 : ((2 : ℝ) ^ (4.772 : ℝ)) ^ (250 : ℕ) ≤ (16 + 8 * Real.sqrt 2) ^ (250 : ℕ) :=
    pow_le_pow_left₀ (by positivity) hcon _
  have h2 : ((2 : ℝ) ^ (4.772 : ℝ)) ^ (250 : ℕ) = 2 ^ (1193 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have h3 : (16 + 8 * Real.sqrt 2 : ℝ) ^ (250 : ℕ) < 27.3137088 ^ (250 : ℕ) :=
    pow_lt_pow_left₀ hx hpos.le (by norm_num)
  have := h1.trans_lt (h3.trans hpow)
  rw [h2] at this
  exact lt_irrefl _ this

theorem c0_pos : 0 < c₀ := by
  unfold c₀ C₀ logTwo
  apply Real.logb_pos (by norm_num)
  have : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  linarith

theorem kappa_nonneg (t s : ℕ) : 0 ≤ kappa F t s := by
  unfold kappa
  apply div_nonneg _ (Nat.cast_nonneg _)
  exact Finset.sum_nonneg fun A _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem card_gt_one : (1 : ℝ) < (Fintype.card F : ℝ) := by
  exact_mod_cast Fintype.one_lt_card

theorem logTwo_card_nonneg : 0 ≤ logTwo (Fintype.card F : ℝ) := by
  unfold logTwo
  exact Real.logb_nonneg (by norm_num) (le_of_lt card_gt_one)

/-- The constraint set of `informationComplexity`. -/
def S (m t s : ℕ) (ε : ℝ) (pw tr : Bool) : Set ℝ :=
  {c : ℝ | ∃ P : Protocol (Mat F t m) (Mat F s m) (Mat F t s),
    c = P.informationCost (matrixPrior F t s m) ∧
    (if pw then ∀ x y, P.pointwiseError matrixProduct x y ≤ ε
      else P.averageError (matrixPrior F t s m) matrixProduct ≤ ε) ∧
    (if tr then P.TranscriptDetermined else True)}

theorem matrixIC_eq (m t s : ℕ) (ε : ℝ) (pw tr : Bool) :
    matrixIC F t s m ε pw tr = sInf (S (F := F) m t s ε pw tr) := rfl

theorem avg_of_mem (m t s : ℕ) (ε : ℝ) (pw tr : Bool)
    (P : Protocol (Mat F t m) (Mat F s m) (Mat F t s))
    (h : if pw then ∀ x y, P.pointwiseError matrixProduct x y ≤ ε
      else P.averageError (matrixPrior F t s m) matrixProduct ≤ ε) :
    P.averageError (matrixPrior F t s m) matrixProduct ≤ ε := by
  haveI := msc (F := F) t m
  haveI := msc (F := F) s m
  cases pw
  · simpa using h
  · simp only [if_true] at h
    exact average_error_le_of_pointwise P _ _ ε h

theorem mem_bounds (m t s : ℕ) (hm : 0 < m) (ht : 0 < t) (hts : t ≤ s) (ε : ℝ)
    (pw tr : Bool) (c : ℝ) (hc : c ∈ S (F := F) m t s ε pw tr) :
    0 ≤ c ∧
    (m : ℝ) * t * logTwo (Fintype.card F) *
        (1 - (Fintype.card F : ℝ) ^ (t * s) / ((Fintype.card F : ℝ) ^ (t * s) - 1) * ε)
      - c₀ * kappa F t s ≤ c ∧
    (ε = 0 → (m : ℝ) * t * logTwo (Fintype.card F) ≤ c) := by
  obtain ⟨P, rfl, herr, -⟩ := hc
  have havg := avg_of_mem m t s ε pw tr P herr
  obtain ⟨h0, h1, h2⟩ := cost_lower m t s hm ht hts P
  have hnn : 0 ≤ P.averageError (matrixPrior F t s m) matrixProduct := ENNReal.toReal_nonneg
  have hQ : (1 : ℝ) < (Fintype.card F : ℝ) ^ (t * s) :=
    one_lt_pow₀ card_gt_one (Nat.mul_ne_zero (by omega) (by omega))
  have hc : 0 ≤ (Fintype.card F : ℝ) ^ (t * s) / ((Fintype.card F : ℝ) ^ (t * s) - 1) :=
    div_nonneg (by linarith) (by linarith)
  have hL : 0 ≤ (m : ℝ) * t * logTwo (Fintype.card F) :=
    mul_nonneg (by positivity) logTwo_card_nonneg
  refine ⟨h0, ?_, ?_⟩
  · have : (m : ℝ) * t * logTwo (Fintype.card F) *
        (1 - (Fintype.card F : ℝ) ^ (t * s) / ((Fintype.card F : ℝ) ^ (t * s) - 1) * ε) ≤
        (m : ℝ) * t * logTwo (Fintype.card F) *
        (1 - (Fintype.card F : ℝ) ^ (t * s) / ((Fintype.card F : ℝ) ^ (t * s) - 1) *
          P.averageError (matrixPrior F t s m) matrixProduct) := by
      apply mul_le_mul_of_nonneg_left _ hL
      nlinarith
    linarith
  · intro hε
    subst hε
    exact h2 (le_antisymm havg hnn)

theorem S_nonempty (m t s : ℕ) (ε : ℝ) (hε : 0 ≤ ε) (pw tr : Bool) :
    (S (F := F) m t s ε pw tr).Nonempty := by
  haveI := msc (F := F) t m
  haveI := msc (F := F) s m
  obtain ⟨P, hTD, hpw⟩ := exact_transcript_protocol (X := Mat F t m) (Y := Mat F s m)
    (matrixProduct (F := F) (t := t) (s := s) (m := m))
  refine ⟨_, P, rfl, ?_, ?_⟩
  · cases pw
    · simp only [Bool.false_eq_true, if_false]
      exact average_error_le_of_pointwise P _ _ ε (fun x y => by rw [hpw x y]; exact hε)
    · simp only [if_true]
      exact fun x y => by rw [hpw x y]; exact hε
  · cases tr
    · simp
    · simpa using hTD

theorem S_bdd (m t s : ℕ) (hm : 0 < m) (ht : 0 < t) (hts : t ≤ s) (ε : ℝ) (pw tr : Bool) :
    BddBelow (S (F := F) m t s ε pw tr) :=
  ⟨0, fun c hc => (mem_bounds m t s hm ht hts ε pw tr c hc).1⟩

theorem S_mono (m t s : ℕ) (ε : ℝ) (tr : Bool) :
    S (F := F) m t s ε true tr ⊆ S (F := F) m t s ε false tr := by
  rintro c ⟨P, hc, herr, htr⟩
  exact ⟨P, hc, by simpa using avg_of_mem m t s ε true tr P herr, htr⟩

theorem lower_le (m t s : ℕ) (hm : 0 < m) (ht : 0 < t) (hts : t ≤ s) (ε : ℝ) (hε : 0 ≤ ε)
    (pw tr : Bool) :
    max (alpha F t s ε * (m : ℝ) * t * logTwo (Fintype.card F) - c₀ * kappa F t s) 0 ≤
      matrixIC F t s m ε pw tr := by
  rw [matrixIC_eq]
  apply le_csInf (S_nonempty m t s ε hε pw tr)
  intro c hc
  obtain ⟨h0, h1, -⟩ := mem_bounds m t s hm ht hts ε pw tr c hc
  apply max_le _ h0
  unfold alpha
  have hk := kappa_nonneg (F := F) t s
  have hc0 := c0_pos
  rcases le_total 0 (1 - (Fintype.card F : ℝ) ^ (t * s) /
      ((Fintype.card F : ℝ) ^ (t * s) - 1) * ε) with hpos | hneg
  · rw [max_eq_left hpos]
    have : (1 - (Fintype.card F : ℝ) ^ (t * s) / ((Fintype.card F : ℝ) ^ (t * s) - 1) * ε) *
        (m : ℝ) * t * logTwo (Fintype.card F) = (m : ℝ) * t * logTwo (Fintype.card F) *
        (1 - (Fintype.card F : ℝ) ^ (t * s) / ((Fintype.card F : ℝ) ^ (t * s) - 1) * ε) := by
      ring
    rw [this]; exact h1
  · rw [max_eq_right hneg]
    have : 0 ≤ c₀ * kappa F t s := mul_nonneg hc0.le hk
    simp only [zero_mul]
    linarith

theorem upper_ge (m t s : ℕ) (hm : 0 < m) (ht : 0 < t) (hts : t ≤ s) (ε : ℝ) (hε₀ : 0 ≤ ε)
    (hε₁ : ε ≤ 1) :
    matrixIC F t s m ε true false ≤ alpha F t s ε * (m : ℝ) * t * logTwo (Fintype.card F) := by
  obtain ⟨P, hpw, hcost⟩ := mixture_protocol_upper (F := F) m t s hm ht (by omega) ε hε₀ hε₁
  rw [matrixIC_eq]
  refine le_trans (csInf_le (S_bdd m t s hm ht hts ε true false) ⟨P, rfl, ?_, ?_⟩) hcost
  · simpa using hpw
  · simp

end CZMainGlue

open CZMainGlue in
theorem solution
    {F : Type} [Field F] [Fintype F]
    (m t s : ℕ) (hm : 0 < m) (ht : 0 < t) (hts : t ≤ s)
    (ε : ℝ) (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) :
    let upper := alpha F t s ε * (m : ℝ) * t * logTwo (Fintype.card F)
    let lower := max (upper - c₀ * kappa F t s) 0
    (lower ≤ matrixIC F t s m ε false false) ∧
    (matrixIC F t s m ε false false ≤ matrixIC F t s m ε true false) ∧
    (matrixIC F t s m ε true false ≤ upper) ∧
    (lower ≤ matrixIC F t s m ε false true) ∧
    (lower ≤ matrixIC F t s m ε true true) ∧
    (matrixIC F t s m 0 false false = (m : ℝ) * t * logTwo (Fintype.card F)) ∧
    (matrixIC F t s m 0 true false = (m : ℝ) * t * logTwo (Fintype.card F)) ∧
    (upper - lower ≤ 2 * c₀) ∧ (c₀ < 4.772) ∧ (2 * c₀ < 9.544) := by
  intro upper lower
  have hc0 := c0_pos
  have hc0' := c0_lt
  have hk2 := reciprocal_rank_bound (F := F) t s ht hts
  have hk0 := kappa_nonneg (F := F) t s
  have halpha0 : alpha F t s 0 = 1 := by unfold alpha; simp
  have hff_tf : ∀ ε', 0 ≤ ε' → matrixIC F t s m ε' false false ≤ matrixIC F t s m ε' true false := by
    intro ε' hε'
    rw [matrixIC_eq, matrixIC_eq]
    exact csInf_le_csInf (S_bdd m t s hm ht hts ε' false false)
      (S_nonempty m t s ε' hε' true false) (S_mono m t s ε' false)
  have hzero_ge : (m : ℝ) * t * logTwo (Fintype.card F) ≤ matrixIC F t s m 0 false false := by
    rw [matrixIC_eq]
    apply le_csInf (S_nonempty m t s 0 le_rfl false false)
    intro c hc
    exact (mem_bounds m t s hm ht hts 0 false false c hc).2.2 rfl
  have hzero_le : matrixIC F t s m 0 true false ≤ (m : ℝ) * t * logTwo (Fintype.card F) := by
    have := upper_ge (F := F) m t s hm ht hts 0 le_rfl zero_le_one
    rw [halpha0, one_mul] at this
    exact this
  have hff0 := hff_tf 0 le_rfl
  refine ⟨lower_le m t s hm ht hts ε hε₀ false false, hff_tf ε hε₀,
    upper_ge m t s hm ht hts ε hε₀ hε₁, lower_le m t s hm ht hts ε hε₀ false true,
    lower_le m t s hm ht hts ε hε₀ true true, ?_, ?_, ?_, hc0', by linarith⟩
  · linarith
  · linarith
  · have h1 : upper - c₀ * kappa F t s ≤ lower := le_max_left _ _
    nlinarith
