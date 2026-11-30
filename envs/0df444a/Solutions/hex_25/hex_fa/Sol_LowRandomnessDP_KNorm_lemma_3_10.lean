-- Prove2me | solution 1 for LowRandomnessDP.KNorm.lemma_3_10
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T06:00:49.979725+00:00
-- url     : https://prove2.me/submissions/4600ea6c-685c-4ee5-9544-2ff54312a786

import Theorems.hex_a4.hex_c2.Thm_LowRandomnessDP_KNorm_lemma_3_8
import Theorems.hex_24.hex_d8.Thm_LowRandomnessDP_KNorm_lemma_3_9

open MeasureTheory
open scoped ENNReal

set_option autoImplicit false

open LowRandomnessDP.KNorm

namespace LRDP_T10

theorem countLe_finite {ι : Type} {S : Set ι} {b : ℝ} (h : CountLe S b) : S.Finite := by
  by_contra hinf
  obtain ⟨t, hts, htc⟩ := Set.Infinite.exists_subset_card_eq hinf (⌊b⌋₊ + 1)
  have h1 := h t (fun i hi => hts hi)
  rw [htc] at h1
  have h2 := Nat.lt_floor_add_one b
  push_cast at h1
  linarith

theorem countLe_mono {ι : Type} {S : Set ι} {b b' : ℝ} (h : CountLe S b) (hb : b ≤ b') :
    CountLe S b' := fun t ht => (h t ht).trans hb

theorem sum_indicator_le {ι : Type} {S S' : Set ι} {b : ℝ} (h : CountLe S b) (hS' : S' ⊆ S)
    (a : ℝ≥0∞) : ∑' c, S'.indicator (fun _ => a) c ≤ ENNReal.ofReal b * a := by
  have hfin : S'.Finite := (countLe_finite h).subset hS'
  rw [tsum_eq_sum (s := hfin.toFinset)]
  · have hsum : ∑ c ∈ hfin.toFinset, S'.indicator (fun _ => a) c = ∑ c ∈ hfin.toFinset, a := by
      apply Finset.sum_congr rfl
      intro c hc
      rw [Set.indicator_of_mem (hfin.mem_toFinset.mp hc)]
    rw [hsum, Finset.sum_const, nsmul_eq_mul]
    have hcard := h hfin.toFinset (fun i hi => hS' (hfin.mem_toFinset.mp hi))
    have : ((hfin.toFinset.card : ℕ) : ℝ≥0∞) ≤ ENNReal.ofReal b := by
      rw [← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal hcard
    exact mul_le_mul_left this a
  · intro c hc
    rw [Set.indicator_of_notMem]
    intro hc'
    exact hc (hfin.mem_toFinset.mpr hc')

theorem cellDistance_nonneg {d : ℕ} (K : Set (Vec d)) (P : CellPartition d) (c : P.Cell)
    (v : Vec d) : 0 ≤ cellDistance K P c v := by
  unfold cellDistance
  apply Real.sInf_nonneg
  rintro _ ⟨x, -, rfl⟩
  exact gauge_nonneg _

theorem pow_bound (d j : ℕ) (hd : 1 ≤ d) (hdj : d ≤ j) :
    (3 * (((j : ℝ) + 1) / d)) ^ d ≤ Real.exp (3 * j) := by
  have hD : (0 : ℝ) < d := by exact_mod_cast hd
  have hDJ : (d : ℝ) ≤ j := by exact_mod_cast hdj
  have hD1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  set x : ℝ := (j : ℝ) / d with hx
  have hx1 : 1 ≤ x := by rw [hx, le_div_iff₀ hD]; linarith
  have h1 : 3 * (((j : ℝ) + 1) / d) ≤ 6 * x := by
    rw [hx, mul_div_assoc', mul_div_assoc']
    apply div_le_div_of_nonneg_right _ hD.le
    linarith
  have h2 : 6 * x ≤ Real.exp (3 * x) := by
    have := Real.quadratic_le_exp_of_nonneg (show 0 ≤ 3 * x by linarith)
    nlinarith [sq_nonneg (3 * x - 1)]
  have h3 : (3 * (((j : ℝ) + 1) / d)) ^ d ≤ (Real.exp (3 * x)) ^ d :=
    pow_le_pow_left₀ (by positivity) (h1.trans h2) d
  rw [← Real.exp_nat_mul] at h3
  have h4 : (d : ℝ) * (3 * x) = 3 * j := by rw [hx]; field_simp
  rwa [h4] at h3

theorem ringCount {d : ℕ} (K : Set (Vec d)) (hK : IsBody K) (P : CellPartition d)
    (k : ℕ → ℕ) (ρ : ℝ) (hP : IsMSSP K P k ρ) (α M A : ℝ) (hα : 1 ≤ α) (hM : 1 ≤ M)
    (hA : 0 < A)
    (hk : ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ d → (k ℓ : ℝ) ≤ M * Real.exp (A * α * d / ℓ))
    (v : Vec d) (j : ℕ) :
    CountLe (nearCells K P ρ (((j : ℝ) + 1) / d) v)
      (M * Real.exp (2 * A * α) * Real.exp (max (2 * A) (A + 3) * α * j)) := by
  have hd : 0 < d := hP.1
  have hD : (0 : ℝ) < d := by exact_mod_cast hd
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  by_cases hj : j + 1 ≤ d
  · have hjd : (j : ℝ) + 1 ≤ d := by exact_mod_cast hj
    have h := lemma_3_8 K hK P k ρ hP M (A * α * d) (by linarith) (by positivity) hk v
      (((j : ℝ) + 1) / d) (div_le_div_of_nonneg_right (by linarith) hD.le)
      ((div_le_one hD).mpr hjd)
    refine countLe_mono h ?_
    rw [mul_assoc M (Real.exp _) (Real.exp _), ← Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    apply Real.exp_le_exp.mpr
    have e1 : 2 * (A * α * d) * (((j : ℝ) + 1) / d) = 2 * A * α + 2 * A * α * j := by
      field_simp
      ring
    have e2 : 2 * A * α * j ≤ max (2 * A) (A + 3) * α * j := by
      have h1 := le_max_left (2 * A) (A + 3)
      have h2 : 0 ≤ α * j := by positivity
      nlinarith
    linarith
  · have hdj : d ≤ j := by omega
    have hDJ : (d : ℝ) ≤ j := by exact_mod_cast hdj
    have hγ : 1 ≤ ((j : ℝ) + 1) / d := by rw [le_div_iff₀ hD]; linarith
    have h := lemma_3_9 K hK P k ρ hP v _ hγ
    refine countLe_mono h ?_
    have hk1 := hk 1 le_rfl (by omega)
    simp only [Nat.cast_one, div_one] at hk1
    have hpow := pow_bound d j hd hdj
    have hk0 : (0 : ℝ) ≤ k 1 := Nat.cast_nonneg _
    calc (k 1 : ℝ) * (3 * (((j : ℝ) + 1) / d)) ^ d
        ≤ (M * Real.exp (A * α * d)) * Real.exp (3 * j) :=
          mul_le_mul hk1 hpow (by positivity) (by positivity)
      _ ≤ M * Real.exp (2 * A * α) * Real.exp (max (2 * A) (A + 3) * α * j) := by
          rw [mul_assoc M (Real.exp _) (Real.exp _), mul_assoc M (Real.exp _) (Real.exp _),
            ← Real.exp_add, ← Real.exp_add]
          apply mul_le_mul_of_nonneg_left _ (by linarith)
          apply Real.exp_le_exp.mpr
          have h1 : A * α * d ≤ A * α * j := by
            have : 0 ≤ A * α := by positivity
            nlinarith
          have h2 : 3 * (j : ℝ) ≤ 3 * α * j := by nlinarith
          have h3 : (A + 3) * α * j ≤ max (2 * A) (A + 3) * α * j := by
            have h1 := le_max_right (2 * A) (A + 3)
            have h2 : 0 ≤ α * j := by positivity
            nlinarith
          have h4 : 0 ≤ 2 * A * α := by positivity
          nlinarith

theorem weight_arith (C α D ε ρ Δ J : ℝ) (hD : 0 < D) (hε : 0 < ε) (hρ : 0 < ρ)
    (hJ : 0 ≤ J) (hs : C * α * D / ε ≤ ρ) (hJΔ : J ≤ D * Δ / ρ) : C * α * J ≤ ε * Δ := by
  have h1 : C * α * D ≤ ρ * ε := by rwa [div_le_iff₀ hε] at hs
  have h2 : J * ρ ≤ D * Δ := by rwa [le_div_iff₀ hρ] at hJΔ
  have h3 : C * α * D * J ≤ ρ * ε * J := mul_le_mul_of_nonneg_right h1 hJ
  have h4 : ε * (J * ρ) ≤ ε * (D * Δ) := mul_le_mul_of_nonneg_left h2 hε.le
  have : D * (C * α * J) ≤ D * (ε * Δ) := by
    calc D * (C * α * J) = C * α * D * J := by ring
      _ ≤ ρ * ε * J := h3
      _ = ε * (J * ρ) := by ring
      _ ≤ ε * (D * Δ) := h4
      _ = D * (ε * Δ) := by ring
  exact le_of_mul_le_mul_left this hD

theorem exp_neg_le_half (α : ℝ) (hα : 1 ≤ α) : Real.exp (-α) ≤ 1 / 2 := by
  have h1 : Real.exp (-α) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
  have h2 : Real.exp (-1) = (Real.exp 1)⁻¹ := Real.exp_neg 1
  have h3 := Real.exp_one_gt_d9
  have h4 : (Real.exp 1)⁻¹ ≤ 1 / 2 := by
    rw [inv_eq_one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    linarith
  linarith

theorem final_arith (M A α D γ : ℝ) (k0 : ℕ) (hM : 0 ≤ M) (hα : 1 ≤ α)
    (hk : γ * D - 1 < k0) :
    M * Real.exp (2 * A * α) * Real.exp (-α * k0) / (1 - Real.exp (-α)) ≤
      2 * M * Real.exp ((2 * A + 1) * α - α * D * γ) := by
  have h1 := exp_neg_le_half α hα
  have hpos : 0 < 1 - Real.exp (-α) := by linarith
  rw [div_le_iff₀ hpos]
  have h2 : M * Real.exp (2 * A * α) * Real.exp (-α * k0) ≤
      M * Real.exp ((2 * A + 1) * α - α * D * γ) := by
    rw [mul_assoc, ← Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ hM
    apply Real.exp_le_exp.mpr
    nlinarith
  have h3 : 0 ≤ M * Real.exp ((2 * A + 1) * α - α * D * γ) := by positivity
  nlinarith

theorem ringW {d : ℕ} (K : Set (Vec d)) (hK : IsBody K)
    (P : CellPartition d) (k : ℕ → ℕ) (ρ : ℝ) (hP : IsMSSP K P k ρ)
    (ε α M A : ℝ) (hε : 0 < ε) (hα : 1 ≤ α) (hM : 1 ≤ M) (hA : 0 < A)
    (hscale : (2 * max (2 * A) (A + 3) + 2) * α * d / ε ≤ ρ)
    (hk : ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ d →
      (k ℓ : ℝ) ≤ M * Real.exp (A * α * d / ℓ))
    (v : Vec d) (s : P.Cell → ℝ)
    (hdom : ∀ c, cellDistance K P c v ≤ s c) (γ : ℝ) (hγ : 1 / (d : ℝ) ≤ γ) :
    ∑' c, (nearCells K P ρ γ v)ᶜ.indicator (gibbsWeight ε s) c ≤
      ENNReal.ofReal (2 * M * Real.exp ((2 * A + 1) * α - α * d * γ)) := by
  have hd : 0 < d := hP.1
  have hρ : 0 < ρ := hP.2.1
  have hD : (0 : ℝ) < d := by exact_mod_cast hd
  set A' := max (2 * A) (A + 3) with hA'
  set k0 := ⌊γ * d⌋₊ with hk0
  set J : P.Cell → ℕ := fun c => ⌊(d : ℝ) * cellDistance K P c v / ρ⌋₊ with hJdef
  have hw : ∀ c, gibbsWeight ε s c ≤ ENNReal.ofReal (Real.exp (-((A' + 1) * α * (J c)))) := by
    intro c
    unfold gibbsWeight
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    have hΔ := cellDistance_nonneg K P c v
    have hJ0 : (0 : ℝ) ≤ J c := Nat.cast_nonneg _
    have hJΔ : (J c : ℝ) ≤ d * cellDistance K P c v / ρ := Nat.floor_le (by positivity)
    have h := weight_arith (2 * A' + 2) α d ε ρ (cellDistance K P c v) (J c) hD hε hρ hJ0
      hscale hJΔ
    have h2 : ε * cellDistance K P c v ≤ ε * s c := mul_le_mul_of_nonneg_left (hdom c) hε.le
    nlinarith
  have hmemR : ∀ c, c ∈ nearCells K P ρ (((J c : ℝ) + 1) / d) v := by
    intro c
    show cellDistance K P c v < ((J c : ℝ) + 1) / d * ρ
    have h1 : (d : ℝ) * cellDistance K P c v / ρ < J c + 1 := Nat.lt_floor_add_one _
    rw [div_lt_iff₀ hρ] at h1
    rw [div_mul_eq_mul_div, lt_div_iff₀ hD]
    linarith
  have hJge : ∀ c ∈ (nearCells K P ρ γ v)ᶜ, k0 ≤ J c := by
    intro c hc
    have hc' : γ * ρ ≤ cellDistance K P c v := by
      simp only [nearCells, Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt] at hc
      exact hc
    apply Nat.floor_le_floor
    rw [le_div_iff₀ hρ]
    nlinarith
  set G : ℕ → Set P.Cell := fun i => {c | c ∈ (nearCells K P ρ γ v)ᶜ ∧ J c = k0 + i} with hG
  have step1 : ∀ c, (nearCells K P ρ γ v)ᶜ.indicator (gibbsWeight ε s) c ≤
      ∑' i, (G i).indicator
        (fun _ => ENNReal.ofReal (Real.exp (-((A' + 1) * α * ((k0 + i : ℕ) : ℝ))))) c := by
    intro c
    by_cases hc : c ∈ (nearCells K P ρ γ v)ᶜ
    · rw [Set.indicator_of_mem hc]
      have hkc := hJge c hc
      obtain ⟨i, hi⟩ : ∃ i, J c = k0 + i := ⟨J c - k0, by omega⟩
      calc gibbsWeight ε s c ≤ ENNReal.ofReal (Real.exp (-((A' + 1) * α * (J c)))) := hw c
        _ = (G i).indicator
            (fun _ => ENNReal.ofReal (Real.exp (-((A' + 1) * α * ((k0 + i : ℕ) : ℝ))))) c := by
          rw [Set.indicator_of_mem (show c ∈ G i from ⟨hc, hi⟩), hi]
        _ ≤ _ := ENNReal.le_tsum (f := fun i => (G i).indicator
            (fun _ => ENNReal.ofReal (Real.exp (-((A' + 1) * α * ((k0 + i : ℕ) : ℝ))))) c) i
    · rw [Set.indicator_of_notMem hc]
      exact bot_le
  have hsub : ∀ i, G i ⊆ nearCells K P ρ ((((k0 + i : ℕ) : ℝ) + 1) / d) v := by
    intro i c hc
    have := hmemR c
    rw [hc.2] at this
    exact this
  have hr0 : 0 ≤ Real.exp (-α) := (Real.exp_pos _).le
  have hr1 : Real.exp (-α) < 1 := by have := exp_neg_le_half α hα; linarith
  have hB0 : 0 ≤ M * Real.exp (2 * A * α) * Real.exp (-α * k0) := by
    have : 0 ≤ M := by linarith
    positivity
  calc ∑' c, (nearCells K P ρ γ v)ᶜ.indicator (gibbsWeight ε s) c
      ≤ ∑' c, ∑' i, (G i).indicator
        (fun _ => ENNReal.ofReal (Real.exp (-((A' + 1) * α * ((k0 + i : ℕ) : ℝ))))) c :=
        ENNReal.tsum_le_tsum step1
    _ = ∑' i, ∑' c, (G i).indicator
        (fun _ => ENNReal.ofReal (Real.exp (-((A' + 1) * α * ((k0 + i : ℕ) : ℝ))))) c :=
        ENNReal.tsum_comm
    _ ≤ ∑' i, ENNReal.ofReal (M * Real.exp (2 * A * α) * Real.exp (A' * α * ((k0 + i : ℕ) : ℝ)))
          * ENNReal.ofReal (Real.exp (-((A' + 1) * α * ((k0 + i : ℕ) : ℝ)))) :=
        ENNReal.tsum_le_tsum (fun i => sum_indicator_le
          (ringCount K hK P k ρ hP α M A hα hM hA hk v (k0 + i)) (hsub i) _)
    _ = ∑' i : ℕ, ENNReal.ofReal (M * Real.exp (2 * A * α) * Real.exp (-α * k0) *
          (Real.exp (-α)) ^ i) := by
        congr 1
        funext i
        have : 0 ≤ M := by linarith
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [← Real.exp_nat_mul]
        simp only [mul_assoc, ← Real.exp_add]
        congr 2
        push_cast
        ring
    _ = ENNReal.ofReal (∑' i : ℕ, M * Real.exp (2 * A * α) * Real.exp (-α * k0) *
          (Real.exp (-α)) ^ i) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun i => by positivity)
          ((summable_geometric_of_lt_one hr0 hr1).mul_left _)).symm
    _ = ENNReal.ofReal (M * Real.exp (2 * A * α) * Real.exp (-α * k0) /
          (1 - Real.exp (-α))) := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1, div_eq_mul_inv]
    _ ≤ ENNReal.ofReal (2 * M * Real.exp ((2 * A + 1) * α - α * d * γ)) := by
        apply ENNReal.ofReal_le_ofReal
        apply final_arith M A α d γ k0 (by linarith) hα
        exact Nat.sub_one_lt_floor _

end LRDP_T10

open LRDP_T10 in
theorem solution {d : ℕ} (K : Set (Vec d)) (hK : IsBody K)
    (P : CellPartition d) (k : ℕ → ℕ) (ρ : ℝ) (hP : IsMSSP K P k ρ)
    (ε α M A : ℝ) (hε : 0 < ε) (hα : 1 ≤ α) (hM : 1 ≤ M) (hA : 0 < A)
    (hscale : (2 * max (2 * A) (A + 3) + 2) * α * d / ε ≤ ρ)
    (hk : ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ d →
      (k ℓ : ℝ) ≤ M * Real.exp (A * α * d / ℓ))
    (v : Vec d) (s : P.Cell → ℝ) (hs : ∀ c, 0 ≤ s c)
    (hdom : ∀ c, cellDistance K P c v ≤ s c) (hzero : ∃ c, s c = 0) :
    1 ≤ normalizer ε s ∧ Normalizable ε s ∧
    ∃ p : PMF P.Cell, (∀ c, p c = gibbsMass ε s c) ∧
      ∀ γ : ℝ, 1 / (d : ℝ) ≤ γ →
        eventMass p (nearCells K P ρ γ v)ᶜ ≤
          ENNReal.ofReal (2 * M * Real.exp ((2 * A + 1) * α - α * d * γ)) := by
  have hd : 0 < d := hP.1
  have hD : (0 : ℝ) < d := by exact_mod_cast hd
  have hZ1 : 1 ≤ normalizer ε s := by
    obtain ⟨c0, hc0⟩ := hzero
    calc (1 : ℝ≥0∞) = gibbsWeight ε s c0 := by simp [gibbsWeight, hc0]
      _ ≤ ∑' c, gibbsWeight ε s c := ENNReal.le_tsum c0
  have hZtop : normalizer ε s < ⊤ := by
    have hsplit : normalizer ε s =
        ∑' c, (nearCells K P ρ (1 / (d : ℝ)) v).indicator (gibbsWeight ε s) c +
        ∑' c, (nearCells K P ρ (1 / (d : ℝ)) v)ᶜ.indicator (gibbsWeight ε s) c := by
      unfold normalizer
      rw [← ENNReal.tsum_add]
      congr 1
      funext c
      rw [Set.indicator_self_add_compl_apply]
    rw [hsplit]
    apply ENNReal.add_lt_top.mpr
    constructor
    · have h0 := ringCount K hK P k ρ hP α M A hα hM hA hk v 0
      simp only [Nat.cast_zero, zero_add] at h0
      calc ∑' c, (nearCells K P ρ (1 / (d : ℝ)) v).indicator (gibbsWeight ε s) c
          ≤ ∑' c, (nearCells K P ρ (1 / (d : ℝ)) v).indicator (fun _ => (1 : ℝ≥0∞)) c := by
            apply ENNReal.tsum_le_tsum
            intro c
            apply Set.indicator_le_indicator
            unfold gibbsWeight
            apply ENNReal.ofReal_le_one.mpr
            apply Real.exp_le_one_iff.mpr
            have := hs c
            nlinarith
        _ ≤ _ := sum_indicator_le h0 subset_rfl _
        _ < ⊤ := by simp
    · exact lt_of_le_of_lt (ringW K hK P k ρ hP ε α M A hε hα hM hA hscale hk v s hdom
        (1 / (d : ℝ)) le_rfl) ENNReal.ofReal_lt_top
  have hZ0 : (∑' c, gibbsWeight ε s c) ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hZ1)
  have hZt : (∑' c, gibbsWeight ε s c) ≠ ⊤ := hZtop.ne
  refine ⟨hZ1, ⟨lt_of_lt_of_le zero_lt_one hZ1, hZtop⟩, ?_⟩
  refine ⟨PMF.normalize (gibbsWeight ε s) hZ0 hZt, ?_, ?_⟩
  · intro c
    rw [PMF.normalize_apply]
    rfl
  · intro γ hγ
    unfold eventMass
    rw [tsum_subtype (nearCells K P ρ γ v)ᶜ
      (fun c => PMF.normalize (gibbsWeight ε s) hZ0 hZt c)]
    refine le_trans (ENNReal.tsum_le_tsum fun c => Set.indicator_le_indicator ?_)
      (ringW K hK P k ρ hP ε α M A hε hα hM hA hscale hk v s hdom γ hγ)
    rw [PMF.normalize_apply]
    calc gibbsWeight ε s c * (∑' x, gibbsWeight ε s x)⁻¹ ≤ gibbsWeight ε s c * 1 :=
          mul_le_mul_right (ENNReal.inv_le_one.mpr hZ1) _
      _ = gibbsWeight ε s c := mul_one _
