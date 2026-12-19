-- Prove2me | solution 1 for OptGaussTomo.corollary_C_6
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T12:47:18.246318+00:00
-- url     : https://prove2.me/submissions/1f1fb34f-8237-4ea9-9b64-ef2666221551
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_a8.hex_86.Thm_OptGaussTomo_lemma_C_5

open FermiCap.Gaussian (Qubits Op)
open MeasureTheory
open scoped ENNReal NNReal

open OptGaussTomo

namespace C6

lemma pair_den_pos (m : ℕ) (p : ℕ × ℕ)
    (hp : p ∈ (Finset.Icc 1 m ×ˢ Finset.Icc 1 m).filter (fun p => p.1 < p.2)) :
    (1 : ℝ) ≤ (2 * m : ℝ) - (p.1 + p.2) := by
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
  obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩ := hp
  have h6 : p.1 + p.2 + 1 ≤ 2 * m := by omega
  have h7 : ((p.1 + p.2 + 1 : ℕ) : ℝ) ≤ ((2 * m : ℕ) : ℝ) := by exact_mod_cast h6
  push_cast at h7
  linarith

lemma dFermi_pos (n m : ℕ) : 0 < dFermi n m := by
  unfold dFermi
  apply Finset.prod_pos
  intro p hp
  have h := pair_den_pos m p hp
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  apply div_pos <;> linarith

lemma dFermi_ratio (n m k : ℕ) (hk : n ≤ 2 * k) :
    dFermi n m / dFermi k m ≤ 2 ^ (m * m) := by
  unfold dFermi
  rw [← Finset.prod_div_distrib]
  have hn : (n : ℝ) ≤ 2 * k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  calc ∏ p ∈ (Finset.Icc 1 m ×ˢ Finset.Icc 1 m).filter (fun p => p.1 < p.2),
        ((2 * m + n : ℝ) - (p.1 + p.2)) / ((2 * m : ℝ) - (p.1 + p.2)) /
          (((2 * m + k : ℝ) - (p.1 + p.2)) / ((2 * m : ℝ) - (p.1 + p.2)))
      ≤ ∏ p ∈ (Finset.Icc 1 m ×ˢ Finset.Icc 1 m).filter (fun p => p.1 < p.2), (2 : ℝ) := by
        apply Finset.prod_le_prod
        · intro p hp
          have h := pair_den_pos m p hp
          apply div_nonneg <;> apply div_nonneg <;> linarith
        · intro p hp
          have h := pair_den_pos m p hp
          have key : ((2 * m + n : ℝ) - (p.1 + p.2)) / ((2 * m : ℝ) - (p.1 + p.2)) /
              (((2 * m + k : ℝ) - (p.1 + p.2)) / ((2 * m : ℝ) - (p.1 + p.2))) =
              ((2 * m + n : ℝ) - (p.1 + p.2)) / ((2 * m + k : ℝ) - (p.1 + p.2)) := by
            field_simp
          rw [key, div_le_iff₀ (by linarith)]
          linarith
    _ = 2 ^ ((Finset.Icc 1 m ×ˢ Finset.Icc 1 m).filter (fun p => p.1 < p.2)).card :=
        Finset.prod_const _
    _ ≤ 2 ^ (m * m) := by
        apply pow_le_pow_right₀ (by norm_num)
        calc _ ≤ (Finset.Icc 1 m ×ˢ Finset.Icc 1 m).card := Finset.card_filter_le _ _
          _ = m * m := by simp

lemma meas_F (m : ℕ) (ψ : Qubits m → ℂ) :
    Measurable (fun p : Bool × fermiGaussGroup m =>
      ((‖star ψ ⬝ᵥ (p.2 : Op m).mulVec (gaussRef m p.1)‖₊ : ℝ≥0∞))) := by
  apply measurable_from_prod_countable_right
  intro b
  apply Continuous.measurable
  fun_prop

lemma total_mass (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) (ψ : Qubits m → ℂ)
    (hψ : ψ ∈ gaussVecs m true ∨ ψ ∈ gaussVecs m false) :
    hayashiLaw n m (WildeQIT.Schumacher.tensorPow n (Matrix.vecMulVec ψ (star ψ))) Set.univ = 1 := by
  have h := OptGaussTomo.lemma_C_5 m n n hm hn ψ hψ
  simp only [sub_self, zpow_zero, lintegral_const, one_mul] at h
  rw [h, div_self (dFermi_pos n m).ne', ENNReal.ofReal_one]

lemma bad_bound (m n j : ℕ) (hm : 1 ≤ m) (hjn : 2 * j ≤ n) (hj1 : 1 ≤ j) (hjn' : j < n)
    (ψ : Qubits m → ℂ) (hψ : ψ ∈ gaussVecs m true ∨ ψ ∈ gaussVecs m false)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    hayashiLaw n m (WildeQIT.Schumacher.tensorPow n (Matrix.vecMulVec ψ (star ψ)))
        {p | ‖star ψ ⬝ᵥ (p.2 : Op m).mulVec (gaussRef m p.1)‖ ^ 2 < 1 - ε ^ 2} ≤
      ENNReal.ofReal ((1 - ε ^ 2) ^ j * 2 ^ (m * m)) := by
  set μ := hayashiLaw n m (WildeQIT.Schumacher.tensorPow n (Matrix.vecMulVec ψ (star ψ)))
    with hμ
  have hk1 : 1 ≤ n - j := by omega
  have hC5 := OptGaussTomo.lemma_C_5 m n (n - j) hm hk1 ψ hψ
  have hexp : ((n - j : ℕ) : ℤ) - n = Int.negSucc (j - 1) := by
    rw [Int.negSucc_eq]; push_cast [Nat.cast_sub hjn'.le, Nat.cast_sub hj1]; ring
  rw [hexp] at hC5
  simp only [zpow_negSucc, Nat.sub_add_cancel hj1] at hC5
  set q : ℝ≥0∞ := ENNReal.ofReal (1 - ε ^ 2) with hq
  have hε2 : 0 < 1 - ε ^ 2 := by nlinarith
  have hq0 : q ≠ 0 := by rw [hq]; exact (ENNReal.ofReal_pos.mpr hε2).ne'
  have hqt : q ≠ ⊤ := ENNReal.ofReal_ne_top
  have hqj0 : q ^ j ≠ 0 := pow_ne_zero _ hq0
  have hqjt : q ^ j ≠ ⊤ := ENNReal.pow_ne_top hqt
  set g : Bool × fermiGaussGroup m → ℝ≥0∞ := fun p =>
    (((‖star ψ ⬝ᵥ (p.2 : Op m).mulVec (gaussRef m p.1)‖₊ : ℝ≥0∞) ^ 2) ^ j)⁻¹ with hg
  have hgm : Measurable g := by
    have := meas_F m ψ
    exact ((this.pow_const 2).pow_const j).inv
  have hsub : {p : Bool × fermiGaussGroup m |
      ‖star ψ ⬝ᵥ (p.2 : Op m).mulVec (gaussRef m p.1)‖ ^ 2 < 1 - ε ^ 2} ⊆
      {p | (q ^ j)⁻¹ ≤ g p} := by
    intro p hp
    simp only [Set.mem_ofPred_eq] at hp ⊢
    rw [hg]
    apply ENNReal.inv_le_inv.mpr
    apply pow_le_pow_left₀ (by positivity)
    rw [← ENNReal.ofReal_coe_nnreal, coe_nnnorm, ← ENNReal.ofReal_pow (norm_nonneg _), hq]
    exact ENNReal.ofReal_le_ofReal hp.le
  have hmarkov := MeasureTheory.mul_meas_ge_le_lintegral₀ hgm.aemeasurable (q ^ j)⁻¹ (μ := μ)
  rw [hC5] at hmarkov
  have h1 : (q ^ j)⁻¹ * μ {p | ‖star ψ ⬝ᵥ (p.2 : Op m).mulVec (gaussRef m p.1)‖ ^ 2 < 1 - ε ^ 2}
      ≤ ENNReal.ofReal (dFermi n m / dFermi (n - j) m) :=
    le_trans (mul_le_mul_right (measure_mono hsub) _) hmarkov
  have h2 : μ {p | ‖star ψ ⬝ᵥ (p.2 : Op m).mulVec (gaussRef m p.1)‖ ^ 2 < 1 - ε ^ 2}
      ≤ q ^ j * ENNReal.ofReal (dFermi n m / dFermi (n - j) m) := by
    calc _ = q ^ j * ((q ^ j)⁻¹ * μ {p | ‖star ψ ⬝ᵥ (p.2 : Op m).mulVec (gaussRef m p.1)‖ ^ 2
            < 1 - ε ^ 2}) := by
          rw [← mul_assoc, ENNReal.mul_inv_cancel hqj0 hqjt, one_mul]
      _ ≤ _ := mul_le_mul_right h1 _
  refine h2.trans ?_
  rw [hq, ← ENNReal.ofReal_pow hε2.le, ← ENNReal.ofReal_mul (pow_nonneg hε2.le _)]
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hε2.le _)
  exact dFermi_ratio n m (n - j) (by omega)

end C6

/-- **Corollary C.6**: tomography of pure fermionic Gaussian states with the Hayashi measurement. -/
theorem solution :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 1 ≤ m → ∀ ε δ : ℝ, 0 < ε → ε < 1 → 0 < δ → δ < 1 →
      ∀ n : ℕ, C * (((m : ℝ) ^ 2 + Real.log δ⁻¹) / ε ^ 2) ≤ n →
      ∀ ψ : Qubits m → ℂ, (ψ ∈ gaussVecs m true ∨ ψ ∈ gaussVecs m false) →
        ENNReal.ofReal (1 - δ) ≤
          hayashiLaw n m (WildeQIT.Schumacher.tensorPow n (Matrix.vecMulVec ψ (star ψ)))
            {p | 1 - ε ^ 2 ≤ ‖star ψ ⬝ᵥ (p.2 : Op m).mulVec (gaussRef m p.1)‖ ^ 2} := by
  refine ⟨4, by norm_num, ?_⟩
  intro m hm ε δ hε0 hε1 hδ0 hδ1 n hn ψ hψ
  have hLpos : 0 < Real.log δ⁻¹ := Real.log_pos ((one_lt_inv₀ hδ0).mpr hδ1)
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hε2 : ε ^ 2 < 1 := by nlinarith
  have hε2pos : 0 < ε ^ 2 := by positivity
  have hn' : 4 * ((m : ℝ) ^ 2 + Real.log δ⁻¹) ≤ n * ε ^ 2 := by
    have := hn
    rw [mul_div_assoc', div_le_iff₀ hε2pos] at this
    linarith
  have hn4 : (4 : ℝ) < n := by nlinarith
  have hn5 : 4 < n := by exact_mod_cast hn4
  have hj1 : 1 ≤ n / 2 := by omega
  have hjn : 2 * (n / 2) ≤ n := by omega
  have hjn' : n / 2 < n := by omega
  have hj2 : n ≤ 2 * (n / 2) + 1 := by omega
  have hbad := C6.bad_bound m n (n / 2) hm hjn hj1 hjn' ψ hψ ε hε0 hε1
  have hnum : (1 - ε ^ 2) ^ (n / 2) * 2 ^ (m * m) ≤ δ := by
    have h1 : (1 - ε ^ 2) ^ (n / 2) ≤ Real.exp (-(ε ^ 2)) ^ (n / 2) := by
      apply pow_le_pow_left₀ (by linarith)
      have := Real.add_one_le_exp (-(ε ^ 2)); linarith
    have h2 : Real.exp (-(ε ^ 2)) ^ (n / 2) = Real.exp (((n / 2 : ℕ) : ℝ) * (-(ε ^ 2))) := by
      rw [Real.exp_nat_mul]
    have h3 : (2 : ℝ) ^ (m * m) = Real.exp (((m * m : ℕ) : ℝ) * Real.log 2) := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    have h4 : (1 - ε ^ 2) ^ (n / 2) * 2 ^ (m * m) ≤
        Real.exp (((n / 2 : ℕ) : ℝ) * (-(ε ^ 2)) + ((m * m : ℕ) : ℝ) * Real.log 2) := by
      rw [Real.exp_add, ← h2, ← h3]
      exact mul_le_mul_of_nonneg_right h1 (by positivity)
    have h5 : ((n / 2 : ℕ) : ℝ) * (-(ε ^ 2)) + ((m * m : ℕ) : ℝ) * Real.log 2 ≤ Real.log δ := by
      have hlogδ : Real.log δ = -Real.log δ⁻¹ := by rw [Real.log_inv]; ring
      rw [hlogδ]
      have hlog2 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
      have hjr : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hj2
      have hmm : ((m * m : ℕ) : ℝ) = (m : ℝ) ^ 2 := by push_cast; ring
      rw [hmm]
      have e1 : (n : ℝ) * ε ^ 2 ≤ (2 * ((n / 2 : ℕ) : ℝ) + 1) * ε ^ 2 :=
        mul_le_mul_of_nonneg_right hjr hε2pos.le
      have e2 : (m : ℝ) ^ 2 * Real.log 2 ≤ (m : ℝ) ^ 2 * 1 :=
        mul_le_mul_of_nonneg_left hlog2.le (by positivity)
      have e3 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
      nlinarith
    calc (1 - ε ^ 2) ^ (n / 2) * 2 ^ (m * m) ≤ _ := h4
      _ ≤ Real.exp (Real.log δ) := Real.exp_le_exp.mpr h5
      _ = δ := Real.exp_log hδ0
  have htot := C6.total_mass m n hm (by omega) ψ hψ
  have hunion : (Set.univ : Set (Bool × fermiGaussGroup m)) ⊆
      {p | 1 - ε ^ 2 ≤ ‖star ψ ⬝ᵥ (p.2 : Op m).mulVec (gaussRef m p.1)‖ ^ 2} ∪
      {p | ‖star ψ ⬝ᵥ (p.2 : Op m).mulVec (gaussRef m p.1)‖ ^ 2 < 1 - ε ^ 2} := by
    intro p _
    by_cases h : 1 - ε ^ 2 ≤ ‖star ψ ⬝ᵥ (p.2 : Op m).mulVec (gaussRef m p.1)‖ ^ 2
    · exact Or.inl h
    · exact Or.inr (lt_of_not_ge h)
  have hle : (1 : ℝ≥0∞) ≤
      hayashiLaw n m (WildeQIT.Schumacher.tensorPow n (Matrix.vecMulVec ψ (star ψ)))
          {p | 1 - ε ^ 2 ≤ ‖star ψ ⬝ᵥ (p.2 : Op m).mulVec (gaussRef m p.1)‖ ^ 2} +
        hayashiLaw n m (WildeQIT.Schumacher.tensorPow n (Matrix.vecMulVec ψ (star ψ)))
          {p | ‖star ψ ⬝ᵥ (p.2 : Op m).mulVec (gaussRef m p.1)‖ ^ 2 < 1 - ε ^ 2} := by
    rw [← htot]
    exact (measure_mono hunion).trans (measure_union_le _ _)
  have hbad' := hbad.trans (ENNReal.ofReal_le_ofReal hnum)
  rw [ENNReal.ofReal_sub _ hδ0.le, ENNReal.ofReal_one, tsub_le_iff_right]
  exact hle.trans (add_le_add le_rfl hbad')
