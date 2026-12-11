-- Prove2me | solution 1 for Loeffen2008.Bridges.boundedHorizonFromGridBudgets
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-11T00:00:59.842613+00:00
-- url     : https://prove2.me/submissions/bca4db43-bf18-4d5c-812c-e81e5bed300c

import Theorems.hex_d0.hex_cf.Thm_AvramDividend_Classical_postPaymentReserve_bounded_compact_horizon
import Theorems.hex_f7.hex_ee.Thm_AvramDividend_Classical_avram_wave3_03_dividendStrategy_rightLimit_monotone
import Theorems.hex_4f.hex_22.Thm_AvramDividend_Classical_dividendMeasure_singleton_eq_rightLimit_sub
import Theorems.hex_7e.hex_3e.Thm_Loeffen2008_Bridges_shiftedClockCashLiminf
import Theorems.hex_a2.hex_db.Thm_Loeffen2008_Bridges_safeGridCash
import Mathlib
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Classical Topology
set_option autoImplicit false
universe u

theorem solution {Ω : Type u} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (q x δ : ℝ) (hq : 0 ≤ q) (T : ℝ≥0) (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissible X x D)
    (hRad : Adapted 𝓕 (rightLimit D))
    (hRuin : ∀ t : ℝ≥0, MeasurableSet[𝓕 t] {ω | (t : ℝ≥0∞) < ruinTime X x D ω})
    (α C : ℝ≥0∞) (hα : α ≠ ⊤)
    (h : ℕ → ℝ) (htend : Tendsto h atTop (𝓝 0)) (u : ℕ → ℕ → ℝ≥0) (n : ℕ → ℕ)
    (hu : ∀ k, Monotone (u k)) (hu0 : ∀ k, u k 0 = 0) (hend : ∀ k, u k (n k) = T)
    (hmesh : ∀ k i, i < n k → (u k (i+1):ℝ) ≤ (u k i:ℝ)+h k)
    (hGrid : ∀ B ≥ x+δ, ∀ᶠ k in atTop,
      (∫⁻ ω, α*ENNReal.ofReal (rightLimit D 0 ω) + ∑ i ∈ Finset.range (n k),
        if (∀ j ≤ i+1, (u k j : ℝ≥0∞) < ruinTime X x D ω ∧ x+δ+X.X (u k j) ω ≤ B) then
          ENNReal.ofReal (Real.exp (-(q*(u k (i+1):ℝ))))*
            (α*ENNReal.ofReal (rightLimit D (u k (i+1)) ω-rightLimit D (u k i) ω)) else 0 ∂P) ≤ C) :
    ∃ U : Ω → ℝ≥0∞, Measurable U ∧
      (∀ ω, α*ENNReal.ofReal (rightLimit D 0 ω) +
        α*(∫⁻ s in {s | 0<s ∧ s ≤ (T:ℝ) ∧ ENNReal.ofReal s < ruinTime X x D ω},
          ENNReal.ofReal (Real.exp (-(q*s))) ∂(dividendMeasure D ω)) ≤ U ω) ∧
      (∫⁻ ω, U ω ∂P) ≤ C := by
  classical
  let W := fun s : ℝ => ENNReal.ofReal (Real.exp (-(q*s)))
  let R := fun t => rightLimit D t
  let cap := fun j : ℕ => x+δ+(j:ℝ)
  let A (B : ℝ) (k i : ℕ) : Set Ω := {ω | ∀ m ≤ i,
    (u k m : ℝ≥0∞) < ruinTime X x D ω ∧ x+δ+X.X (u k m) ω ≤ B}
  let Cash (B : ℝ) (k : ℕ) : Ω → ℝ≥0∞ := fun ω =>
    α*ENNReal.ofReal (R 0 ω) + ∑ i ∈ Finset.range (n k),
      if ω ∈ A B k (i+1) then W (u k (i+1) : ℝ)*
        (α*ENNReal.ofReal (R (u k (i+1)) ω-R (u k i) ω)) else 0
  let L (B : ℝ) : Ω → ℝ≥0∞ := fun ω => liminf (fun k => Cash B k ω) atTop
  let U : Ω → ℝ≥0∞ := fun ω => liminf (fun j => L (cap j) ω) atTop
  have hWm : Continuous W := ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp (by fun_prop))
  have hWa : Antitone W := by
    intro s t hst
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (neg_le_neg (mul_le_mul_of_nonneg_left hst hq)))
  have hR (t : ℝ≥0) : Measurable (R t) := (hRad t).mono (𝓕.le _) le_rfl
  have hX (t : ℝ≥0) : Measurable (X.X t) := (X.adapted t).mono (𝓕.le _) le_rfl
  have hA (B : ℝ) (k i : ℕ) : MeasurableSet (A B k i) := by
    have H : A B k i = ⋂ (j : ℕ) (_ : j ≤ i),
        {ω | (u k j : ℝ≥0∞) < ruinTime X x D ω} ∩ {ω | x+δ+X.X (u k j) ω ≤ B} := by
      ext ω
      simp only [A,mem_iInter,mem_inter_iff,mem_setOf_eq]
    rw [H]
    apply MeasurableSet.iInter
    intro j
    apply MeasurableSet.iInter
    intro hj
    exact (𝓕.le _ _ (hRuin (u k j))).inter (measurableSet_le ((hX _).const_add (x+δ)) measurable_const)
  have hcM (B : ℝ) (k : ℕ) : Measurable (Cash B k) := by
    apply (measurable_const.mul (ENNReal.measurable_ofReal.comp (hR 0))).add
    apply Finset.measurable_sum
    intro i hi
    exact (measurable_const.mul (measurable_const.mul
      (ENNReal.measurable_ofReal.comp ((hR _).sub (hR _))))).piecewise (hA B k (i+1)) measurable_const
  have hIntL (B : ℝ) (hB : x+δ ≤ B) : (∫⁻ ω, L B ω ∂P) ≤ C := by
    apply (lintegral_liminf_le (μ := P) (u := atTop) (hcM B)).trans
    apply liminf_le_of_le (hf := by isBoundedDefault)
    intro b hb
    obtain ⟨k,hk,hk'⟩ := (hb.and (hGrid B hB)).exists
    exact hk.trans (by simpa only [Cash,A,W,R,mem_setOf_eq] using hk')
  have hCap (ω : Ω) : ∀ᶠ j in atTop, ∀ t ≤ T, x+δ+X.X t ω ≤ cap j := by
    obtain ⟨M,hM⟩ := (postPaymentReserve_bounded_compact_horizon X x D hD.1 ω T).bddAbove
    have hm := avram_wave3_03_dividendStrategy_rightLimit_monotone D hD.1 ω
    obtain ⟨j,hj⟩ := exists_nat_ge (M+rightLimit D T ω-x)
    filter_upwards [eventually_ge_atTop j] with k hk
    intro t ht
    have HH := hM (mem_image_of_mem _ (show t ∈ Icc (0:ℝ≥0) T from ⟨zero_le,ht⟩))
    have HR := hm ht
    have hcast : (j:ℝ) ≤ k := by exact_mod_cast hk
    dsimp [cap]
    linarith
  let H := fun ω => α*ENNReal.ofReal (R 0 ω) +
    α*(∫⁻ s in {s | 0<s ∧ s ≤ (T:ℝ) ∧ ENNReal.ofReal s < ruinTime X x D ω}, W s ∂(dividendMeasure D ω))
  have hH (B : ℝ) (ω : Ω) (hSafe : ∀ t ≤ T, x+δ+X.X t ω ≤ B) : H ω ≤ L B ω := by
    let μ := dividendMeasure D ω
    let K : ℝ → ℝ≥0∞ := ({0} : Set ℝ).indicator (fun _ => α)
    have hK : Measurable K := measurable_const.indicator (measurableSet_singleton 0)
    have hAtom : (∫⁻ s, K s ∂μ) = α*ENNReal.ofReal (R 0 ω) := by
      rw [show K = ({0} : Set ℝ).indicator (fun _ => α) from rfl,lintegral_indicator (measurableSet_singleton 0),
        lintegral_const,Measure.restrict_apply_univ]
      have HS := dividendMeasure_singleton_eq_rightLimit_sub D hD.1 ω 0
      simpa only [μ,NNReal.coe_zero,hD.1.1 ω,sub_zero,R] using congrArg (α*·) HS
    have Hf := Loeffen2008.Bridges.shiftedClockCashLiminf μ W hWm K hK α hα (T:ℝ) (ruinTime X x D ω) h htend
    rw [hAtom] at Hf
    simp only [add_zero] at Hf
    have HH (k : ℕ) :
        α*ENNReal.ofReal (R 0 ω) +
          α*(∫⁻ s in {s | 0<s ∧ s ≤ (T:ℝ) ∧ ENNReal.ofReal (s+h k) < ruinTime X x D ω},
            W (s+h k) ∂μ) ≤ Cash B k ω := by
      apply add_le_add le_rfl
      have HC := Loeffen2008.Bridges.safeGridCash X x δ B D hD.1 ω (u k) (n k) (hu k) (hu0 k)
        (h k) (hmesh k) (by intro t ht'; exact hSafe t (ht'.trans_eq (hend k))) α W hWa
      rw [hend k] at HC
      have HE : (∑ i ∈ Finset.range (n k),
          if ω ∈ A B k (i+1) then W (u k (i+1):ℝ)*
            (α*ENNReal.ofReal (R (u k (i+1)) ω-R (u k i) ω)) else 0) =
          ∑ i ∈ Finset.range (n k), if (∀ j ≤ i+1, (u k j:ℝ≥0∞) < ruinTime X x D ω ∧
            x+δ+X.X (u k j) ω ≤ B) then W (u k (i+1):ℝ)*
            (α*ENNReal.ofReal (rightLimit D (u k (i+1)) ω-rightLimit D (u k i) ω)) else 0 := by
        apply Finset.sum_congr rfl
        intro i hi
        by_cases H : ∀ j ≤ i+1, (u k j:ℝ≥0∞) < ruinTime X x D ω ∧ x+δ+X.X (u k j) ω ≤ B
        · have HH : ω ∈ A B k (i+1) := H
          simp only [if_pos H,if_pos HH,R]
        · have HH : ω ∉ A B k (i+1) := H
          simp only [if_neg H,if_neg HH]
      exact HC.trans_eq HE.symm
    exact Hf.trans (liminf_le_liminf (Eventually.of_forall HH))
  refine ⟨U,Measurable.liminf (fun j => Measurable.liminf (hcM (cap j))),?_,?_⟩
  · intro ω
    exact le_liminf_of_le (h := (hCap ω).mono (fun j hj => hH (cap j) ω hj))
  · apply (lintegral_liminf_le (μ := P) (u := atTop) (fun j => Measurable.liminf (hcM (cap j)))).trans
    apply liminf_le_of_le (hf := by isBoundedDefault)
    intro b hb
    obtain ⟨j,hj⟩ := hb.exists
    exact hj.trans (hIntL (cap j) (by dsimp [cap]; exact le_add_of_nonneg_right (by positivity)))
