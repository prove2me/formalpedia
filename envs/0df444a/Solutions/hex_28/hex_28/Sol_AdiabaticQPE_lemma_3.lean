-- Prove2me | solution 1 for AdiabaticQPE.lemma_3
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:28:58.765408+00:00
-- url     : https://prove2.me/submissions/79a11f9b-5041-4810-bc1d-a9acbc477c1c

import Mathlib
import Definitions.hex_65.hex_c4.Def_AdiabaticQPE_WeightedOrder
import Theorems.hex_a1.hex_a7.Thm_AdiabaticQPE_lemma_1

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open AdiabaticQPE

namespace AQ3

lemma entry_cd {X : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {s : Set ℝ} (hX : MatContDiffOn X s)
    (i j : Fin 2) (r : ℕ) (z : ℝ) (hz : z ∈ s) :
    ContDiffWithinAt ℝ r (fun w => X w i j) s z :=
  ((hX i j) z hz).of_le (by exact_mod_cast le_top)

lemma mat_leibniz (Z : ℝ) (hZ : 0 < Z) (X Y : ℝ → Matrix (Fin 2) (Fin 2) ℂ)
    (hX : MatContDiffOn X (Set.Icc 0 Z)) (hY : MatContDiffOn Y (Set.Icc 0 Z)) (r : ℕ) (z : ℝ)
    (hz : z ∈ Set.Icc 0 Z) :
    matIterDerivWithin r (fun w => X w * Y w) (Set.Icc 0 Z) z =
      ∑ l ∈ Finset.range (r + 1), ((r.choose l : ℕ) : ℂ) •
        (matIterDerivWithin l X (Set.Icc 0 Z) z * matIterDerivWithin (r - l) Y (Set.Icc 0 Z) z) := by
  have hU : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) Z) := uniqueDiffOn_Icc hZ
  ext i j
  simp only [matIterDerivWithin, Matrix.of_apply, Matrix.mul_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul]
  have h1 : (fun w => ∑ k, X w i k * Y w k j) = ∑ k, (fun w => X w i k) * (fun w => Y w k j) := by
    funext w; simp [Finset.sum_apply]
  rw [h1, iteratedDerivWithin_sum hz hU]
  · simp_rw [iteratedDerivWithin_mul hz hU (entry_cd hX _ _ r z hz) (entry_cd hY _ _ r z hz)]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    ring
  · intro k _
    exact (entry_cd hX i k r z hz).mul (entry_cd hY k j r z hz)

lemma specNorm_nonneg (A : Matrix (Fin 2) (Fin 2) ℂ) : 0 ≤ specNorm A := norm_nonneg _

lemma specNorm_add (A B : Matrix (Fin 2) (Fin 2) ℂ) : specNorm (A + B) ≤ specNorm A + specNorm B := by
  unfold specNorm; rw [map_add]; exact norm_add_le _ _

lemma specNorm_smul (c : ℂ) (A : Matrix (Fin 2) (Fin 2) ℂ) : specNorm (c • A) = ‖c‖ * specNorm A := by
  unfold specNorm; rw [map_smul, norm_smul]

lemma specNorm_mul (A B : Matrix (Fin 2) (Fin 2) ℂ) : specNorm (A * B) ≤ specNorm A * specNorm B := by
  unfold specNorm; rw [map_mul]; exact norm_mul_le _ _

lemma specNorm_sum {α : Type} (t : Finset α) (A : α → Matrix (Fin 2) (Fin 2) ℂ) :
    specNorm (∑ a ∈ t, A a) ≤ ∑ a ∈ t, specNorm (A a) := by
  unfold specNorm; rw [map_sum]; exact norm_sum_le _ _

lemma specNorm_cont : Continuous (fun A : Matrix (Fin 2) (Fin 2) ℂ => specNorm A) := by
  unfold specNorm
  exact continuous_norm.comp
    (LinearMap.continuous_of_finiteDimensional
      (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)).toAlgEquiv.toLinearEquiv.toLinearMap)

lemma mat_cont {Z : ℝ} (hZ : 0 < Z) (X : ℝ → Matrix (Fin 2) (Fin 2) ℂ)
    (hX : MatContDiffOn X (Set.Icc 0 Z)) (l : ℕ) :
    ContinuousOn (fun z => specNorm (matIterDerivWithin l X (Set.Icc 0 Z) z)) (Set.Icc 0 Z) := by
  refine specNorm_cont.comp_continuousOn ?_
  apply continuousOn_pi.mpr; intro i; apply continuousOn_pi.mpr; intro j
  simp only [matIterDerivWithin, Matrix.of_apply]
  exact (hX i j).continuousOn_iteratedDerivWithin (by exact_mod_cast le_top) (uniqueDiffOn_Icc hZ)

lemma Mw_nonneg (q : ℝ) (n : ℕ) : 0 ≤ Mw q n := by
  unfold Mw
  apply mul_nonneg (by positivity)
  apply Real.rpow_nonneg
  apply Real.log_nonneg
  have : (1 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ); linarith
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

lemma weight_term (q : ℝ) (CM : ℝ) (hCM : 1 ≤ CM)
    (h22 : ∀ a b r l : ℕ, l ≤ r →
      (r.choose l : ℝ) * Mw q (a + l) * Mw q (b + r - l) ≤ CM ^ (a + b + r + 1) * Mw q (a + b + r))
    (μ η r l : ℕ) (hl : l ≤ r) (BX RX BY RY : ℝ) (hBX : 0 < BX) (hRX : 0 < RX) (hBY : 0 < BY)
    (hRY : 0 < RY) :
    (r.choose l : ℝ) * ((BX * RX ^ l * Mw q (μ + l)) * (BY * RY ^ (r - l) * Mw q (η + (r - l)))) ≤
      BX * BY * (max RX RY) ^ r * (CM ^ (μ + η + r + 1) * Mw q (μ + η + r)) := by
  have hR1 : RX ^ l ≤ (max RX RY) ^ l := pow_le_pow_left₀ hRX.le (le_max_left _ _) l
  have hR2 : RY ^ (r - l) ≤ (max RX RY) ^ (r - l) := pow_le_pow_left₀ hRY.le (le_max_right _ _) _
  have hRR : (max RX RY) ^ l * (max RX RY) ^ (r - l) = (max RX RY) ^ r := by
    rw [← pow_add, Nat.add_sub_cancel' hl]
  have hidx : η + (r - l) = η + r - l := by omega
  have h := h22 μ η r l hl
  rw [← hidx] at h
  have hM1 := Mw_nonneg q (μ + l)
  have hM2 := Mw_nonneg q (η + (r - l))
  have hC := (Nat.cast_nonneg (α := ℝ) (r.choose l))
  calc (r.choose l : ℝ) * ((BX * RX ^ l * Mw q (μ + l)) * (BY * RY ^ (r - l) * Mw q (η + (r - l))))
      = BX * BY * (RX ^ l * RY ^ (r - l)) * ((r.choose l : ℝ) * Mw q (μ + l) * Mw q (η + (r - l))) := by
        ring
    _ ≤ BX * BY * ((max RX RY) ^ l * (max RX RY) ^ (r - l)) *
        ((r.choose l : ℝ) * Mw q (μ + l) * Mw q (η + (r - l))) := by
        gcongr
    _ ≤ BX * BY * (max RX RY) ^ r * (CM ^ (μ + η + r + 1) * Mw q (μ + η + r)) := by
        rw [hRR]
        gcongr

lemma weight_sum (q : ℝ) (CM : ℝ) (hCM : 1 ≤ CM)
    (h22 : ∀ a b r l : ℕ, l ≤ r →
      (r.choose l : ℝ) * Mw q (a + l) * Mw q (b + r - l) ≤ CM ^ (a + b + r + 1) * Mw q (a + b + r))
    (μ η r : ℕ) (BX RX BY RY : ℝ) (hBX : 0 < BX) (hRX : 0 < RX) (hBY : 0 < BY) (hRY : 0 < RY) :
    ∑ l ∈ Finset.range (r + 1), (r.choose l : ℝ) *
        ((BX * RX ^ l * Mw q (μ + l)) * (BY * RY ^ (r - l) * Mw q (η + (r - l)))) ≤
      BX * BY * CM ^ (μ + η + 1) * (2 * max RX RY * CM) ^ r * Mw q (μ + η + r) := by
  calc ∑ l ∈ Finset.range (r + 1), (r.choose l : ℝ) *
        ((BX * RX ^ l * Mw q (μ + l)) * (BY * RY ^ (r - l) * Mw q (η + (r - l))))
      ≤ ∑ l ∈ Finset.range (r + 1),
          BX * BY * (max RX RY) ^ r * (CM ^ (μ + η + r + 1) * Mw q (μ + η + r)) := by
        refine Finset.sum_le_sum (fun l hl => ?_)
        exact weight_term q CM hCM h22 μ η r l (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))
          BX RX BY RY hBX hRX hBY hRY
    _ = (r + 1 : ℝ) * (BX * BY * (max RX RY) ^ r * (CM ^ (μ + η + r + 1) * Mw q (μ + η + r))) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
    _ ≤ (2 : ℝ) ^ r * (BX * BY * (max RX RY) ^ r * (CM ^ (μ + η + r + 1) * Mw q (μ + η + r))) := by
        have h2 : (r + 1 : ℝ) ≤ 2 ^ r := by
          have := Nat.lt_two_pow_self (n := r)
          exact_mod_cast this
        have hpos : 0 ≤ BX * BY * (max RX RY) ^ r * (CM ^ (μ + η + r + 1) * Mw q (μ + η + r)) := by
          have := Mw_nonneg q (μ + η + r)
          have : (0 : ℝ) < max RX RY := lt_max_of_lt_left hRX
          positivity
        exact mul_le_mul_of_nonneg_right h2 hpos
    _ = BX * BY * CM ^ (μ + η + 1) * (2 * max RX RY * CM) ^ r * Mw q (μ + η + r) := by
        rw [show μ + η + r + 1 = (μ + η + 1) + r by ring, pow_add, mul_pow, mul_pow]
        ring

lemma int_prod_le {Z : ℝ} (hZ : 0 < Z) (f g : ℝ → ℝ) (hf : ContinuousOn f (Set.Icc 0 Z))
    (hg : ContinuousOn g (Set.Icc 0 Z)) (hf0 : ∀ z ∈ Set.Icc (0 : ℝ) Z, 0 ≤ f z)
    (G : ℝ) (hG : ∀ z ∈ Set.Icc (0 : ℝ) Z, g z ≤ G) (Fb : ℝ) (hFb : ∫ z in (0 : ℝ)..Z, f z ≤ Fb)
    (hG0 : 0 ≤ G) :
    ∫ z in (0 : ℝ)..Z, f z * g z ≤ G * Fb := by
  have hfi : IntervalIntegrable f MeasureTheory.volume 0 Z :=
    (hf.mono (by rw [Set.uIcc_of_le hZ.le])).intervalIntegrable
  have hfgi : IntervalIntegrable (fun z => f z * g z) MeasureTheory.volume 0 Z :=
    ((hf.mul hg).mono (by rw [Set.uIcc_of_le hZ.le])).intervalIntegrable
  calc ∫ z in (0 : ℝ)..Z, f z * g z ≤ ∫ z in (0 : ℝ)..Z, G * f z := by
        apply intervalIntegral.integral_mono_on hZ.le hfgi (hfi.const_mul G)
        intro z hz
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (hG z hz) (hf0 z hz)
    _ = G * ∫ z in (0 : ℝ)..Z, f z := intervalIntegral.integral_const_mul G f
    _ ≤ G * Fb := mul_le_mul_of_nonneg_left hFb hG0

lemma part1_core (q : ℝ) (CM : ℝ) (hCM : 1 ≤ CM)
    (h22 : ∀ a b r l : ℕ, l ≤ r →
      (r.choose l : ℝ) * Mw q (a + l) * Mw q (b + r - l) ≤ CM ^ (a + b + r + 1) * Mw q (a + b + r))
    (μ η : ℕ) (BX RX BY RY : ℝ) (hBX : 0 < BX) (hRX : 0 < RX) (hBY : 0 < BY) (hRY : 0 < RY)
    (Z : ℝ) (hZ : 0 < Z) (X Y : ℝ → Matrix (Fin 2) (Fin 2) ℂ)
    (hX : HasWeightedOrder q Z μ BX RX X) (hY : HasWeightedOrder q Z η BY RY Y) :
    HasWeightedOrder q Z (μ + η) (BX * BY * CM ^ (μ + η + 1)) (2 * max RX RY * CM)
      (fun z => X z * Y z) := by
  obtain ⟨hXc, hXs, hXi⟩ := hX
  obtain ⟨hYc, hYs, hYi⟩ := hY
  have hXYc : MatContDiffOn (fun z => X z * Y z) (Set.Icc 0 Z) := by
    intro i j
    have e : (fun z => (X z * Y z) i j) = fun z => ∑ k, X z i k * Y z k j := by
      funext z; rw [Matrix.mul_apply]
    rw [e]
    exact ContDiffOn.sum (fun k _ => (hXc i k).mul (hYc k j))
  -- pointwise bound by the Leibniz sum
  have hpt : ∀ r : ℕ, ∀ z ∈ Set.Icc (0 : ℝ) Z,
      specNorm (matIterDerivWithin r (fun w => X w * Y w) (Set.Icc 0 Z) z) ≤
        ∑ l ∈ Finset.range (r + 1), (r.choose l : ℝ) *
          (specNorm (matIterDerivWithin l X (Set.Icc 0 Z) z) *
            specNorm (matIterDerivWithin (r - l) Y (Set.Icc 0 Z) z)) := by
    intro r z hz
    rw [mat_leibniz Z hZ X Y hXc hYc r z hz]
    refine (specNorm_sum _ _).trans (Finset.sum_le_sum (fun l _ => ?_))
    rw [specNorm_smul, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left (specNorm_mul _ _) (Nat.cast_nonneg _)
  refine ⟨hXYc, ?_, ?_⟩
  · intro r z hz
    refine (hpt r z hz).trans ?_
    refine le_trans ?_ (weight_sum q CM hCM h22 μ η r BX RX BY RY hBX hRX hBY hRY)
    refine Finset.sum_le_sum (fun l _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    have hb : 0 ≤ BY * RY ^ (r - l) * Mw q (η + (r - l)) := by
      have := Mw_nonneg q (η + (r - l)); positivity
    exact mul_le_mul (hXs l z hz) (hYs (r - l) z hz) (specNorm_nonneg _)
      (le_trans (specNorm_nonneg _) (hXs l z hz))
  · intro r hr
    have hcontXY := mat_cont hZ _ hXYc r
    have hsumcont : ContinuousOn (fun z => ∑ l ∈ Finset.range (r + 1), (r.choose l : ℝ) *
          (specNorm (matIterDerivWithin l X (Set.Icc 0 Z) z) *
            specNorm (matIterDerivWithin (r - l) Y (Set.Icc 0 Z) z))) (Set.Icc 0 Z) := by
      apply continuousOn_finset_sum
      intro l _
      exact continuousOn_const.mul ((mat_cont hZ X hXc l).mul (mat_cont hZ Y hYc (r - l)))
    have hI : ∀ {f : ℝ → ℝ}, ContinuousOn f (Set.Icc 0 Z) →
        IntervalIntegrable f MeasureTheory.volume 0 Z := by
      intro f hf
      exact (hf.mono (by rw [Set.uIcc_of_le hZ.le])).intervalIntegrable
    calc ∫ z in (0 : ℝ)..Z, specNorm (matIterDerivWithin r (fun w => X w * Y w) (Set.Icc 0 Z) z)
        ≤ ∫ z in (0 : ℝ)..Z, ∑ l ∈ Finset.range (r + 1), (r.choose l : ℝ) *
          (specNorm (matIterDerivWithin l X (Set.Icc 0 Z) z) *
            specNorm (matIterDerivWithin (r - l) Y (Set.Icc 0 Z) z)) :=
          intervalIntegral.integral_mono_on hZ.le (hI hcontXY) (hI hsumcont) (hpt r)
      _ = ∑ l ∈ Finset.range (r + 1), (r.choose l : ℝ) *
          ∫ z in (0 : ℝ)..Z, (specNorm (matIterDerivWithin l X (Set.Icc 0 Z) z) *
            specNorm (matIterDerivWithin (r - l) Y (Set.Icc 0 Z) z)) := by
          rw [intervalIntegral.integral_finsetSum]
          · refine Finset.sum_congr rfl (fun l _ => ?_)
            exact intervalIntegral.integral_const_mul _ _
          · intro l _
            exact hI (continuousOn_const.mul ((mat_cont hZ X hXc l).mul (mat_cont hZ Y hYc (r - l))))
      _ ≤ ∑ l ∈ Finset.range (r + 1), (r.choose l : ℝ) *
          ((BX * RX ^ l * Mw q (μ + l)) * (BY * RY ^ (r - l) * Mw q (η + (r - l)))) := by
          refine Finset.sum_le_sum (fun l _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
          by_cases hl : 1 ≤ μ + l
          · have h1 := int_prod_le hZ _ _ (mat_cont hZ X hXc l) (mat_cont hZ Y hYc (r - l))
              (fun z _ => specNorm_nonneg _) (BY * RY ^ (r - l) * Mw q (η + (r - l)))
              (fun z hz => hYs (r - l) z hz) _ (hXi l hl)
              (by have := Mw_nonneg q (η + (r - l)); positivity)
            linarith
          · have hμ : μ = 0 := by omega
            have hl0 : l = 0 := by omega
            have hηr : 1 ≤ η + (r - l) := by omega
            have h1 := int_prod_le hZ _ _ (mat_cont hZ Y hYc (r - l)) (mat_cont hZ X hXc l)
              (fun z _ => specNorm_nonneg _) (BX * RX ^ l * Mw q (μ + l))
              (fun z hz => hXs l z hz) _ (hYi (r - l) hηr)
              (by have := Mw_nonneg q (μ + l); positivity)
            have e : ∫ z in (0 : ℝ)..Z, (specNorm (matIterDerivWithin l X (Set.Icc 0 Z) z) *
                specNorm (matIterDerivWithin (r - l) Y (Set.Icc 0 Z) z)) =
                ∫ z in (0 : ℝ)..Z, (specNorm (matIterDerivWithin (r - l) Y (Set.Icc 0 Z) z) *
                specNorm (matIterDerivWithin l X (Set.Icc 0 Z) z)) := by
              congr 1; funext z; ring
            rw [e]
            linarith
      _ ≤ BX * BY * CM ^ (μ + η + 1) * (2 * max RX RY * CM) ^ r * Mw q (μ + η + r) :=
          weight_sum q CM hCM h22 μ η r BX RX BY RY hBX hRX hBY hRY

lemma specNorm_zero : specNorm (0 : Matrix (Fin 2) (Fin 2) ℂ) = 0 := by
  unfold specNorm; rw [map_zero, norm_zero]

lemma specNorm_one_le : specNorm (1 : Matrix (Fin 2) (Fin 2) ℂ) ≤ 1 := by
  unfold specNorm; rw [map_one]; exact ContinuousLinearMap.norm_id_le

lemma Mw_zero (q : ℝ) : Mw q 0 = 1 := by
  unfold Mw; simp

lemma const_one_order (q Z : ℝ) (hZ : 0 < Z) :
    HasWeightedOrder q Z 0 1 1 (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  have hmat : ∀ r z, matIterDerivWithin r (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ)) (Set.Icc 0 Z) z =
      if r = 0 then 1 else 0 := by
    intro r z
    ext i j
    simp only [matIterDerivWithin, Matrix.of_apply, iteratedDerivWithin_const]
    split_ifs <;> simp
  refine ⟨fun i j => contDiffOn_const, ?_, ?_⟩
  · intro r z hz
    rw [hmat]
    split_ifs with h
    · subst h
      rw [Nat.add_zero, Mw_zero, pow_zero, mul_one, mul_one]
      exact specNorm_one_le
    · rw [specNorm_zero]
      have := Mw_nonneg q (0 + r)
      positivity
  · intro r hr
    have hr0 : r ≠ 0 := by omega
    simp only [hmat, hr0, if_false, specNorm_zero, intervalIntegral.integral_zero]
    have := Mw_nonneg q (0 + r)
    positivity

lemma part2 (q : ℝ) (CM : ℝ) (hCM : 1 ≤ CM)
    (h22 : ∀ a b r l : ℕ, l ≤ r →
      (r.choose l : ℝ) * Mw q (a + l) * Mw q (b + r - l) ≤ CM ^ (a + b + r + 1) * Mw q (a + b + r)) :
    ∀ (p : ℕ) (μ : Fin p → ℕ) (Bs Rs : Fin p → ℝ), (∀ i, 0 < Bs i) → (∀ i, 0 < Rs i) →
      ∃ B R : ℝ, 0 < B ∧ 0 < R ∧ ∀ Z : ℝ, 0 < Z →
        ∀ X : Fin p → ℝ → Matrix (Fin 2) (Fin 2) ℂ,
          (∀ i, HasWeightedOrder q Z (μ i) (Bs i) (Rs i) (X i)) →
          HasWeightedOrder q Z (∑ i, μ i) B R (fun z => (List.ofFn fun i => X i z).prod) := by
  intro p
  induction p with
  | zero =>
    intro μ Bs Rs _ _
    refine ⟨1, 1, one_pos, one_pos, fun Z hZ X _ => ?_⟩
    simp only [List.ofFn_zero, List.prod_nil, Finset.univ_eq_empty, Finset.sum_empty]
    exact const_one_order q Z hZ
  | succ p ih =>
    intro μ Bs Rs hB hR
    obtain ⟨B', R', hB', hR', h'⟩ := ih (fun i => μ i.succ) (fun i => Bs i.succ)
      (fun i => Rs i.succ) (fun i => hB _) (fun i => hR _)
    have hmax : 0 < max (Rs 0) R' := lt_max_of_lt_left (hR 0)
    have hCM0 : 0 < CM := by linarith
    refine ⟨Bs 0 * B' * CM ^ (μ 0 + ∑ i : Fin p, μ i.succ + 1), 2 * max (Rs 0) R' * CM,
      by have := hB 0; positivity, by positivity, fun Z hZ X hX => ?_⟩
    have e1 : (fun z => (List.ofFn fun i => X i z).prod) =
        fun z => X 0 z * (List.ofFn fun i : Fin p => X i.succ z).prod := by
      funext z; rw [List.ofFn_succ, List.prod_cons]
    rw [e1, Fin.sum_univ_succ]
    exact part1_core q CM hCM h22 (μ 0) (∑ i : Fin p, μ i.succ) (Bs 0) (Rs 0) B' R' (hB 0) (hR 0)
      hB' hR' Z hZ (X 0) _ (hX 0) (h' Z hZ (fun i => X i.succ) (fun i => hX i.succ))

end AQ3

open AQ3 in
theorem solution (q : ℝ) (hq : 1 < q) :
    (∀ (μ η : ℕ) (BX RX BY RY : ℝ), 0 < BX → 0 < RX → 0 < BY → 0 < RY →
      ∃ B R : ℝ, 0 < B ∧ 0 < R ∧ ∀ Z : ℝ, 0 < Z →
        ∀ X Y : ℝ → Matrix (Fin 2) (Fin 2) ℂ,
          HasWeightedOrder q Z μ BX RX X → HasWeightedOrder q Z η BY RY Y →
          HasWeightedOrder q Z (μ + η) B R (fun z => X z * Y z)) ∧
    (∀ (p : ℕ) (μ : Fin p → ℕ) (Bs Rs : Fin p → ℝ), (∀ i, 0 < Bs i) → (∀ i, 0 < Rs i) →
      ∃ B R : ℝ, 0 < B ∧ 0 < R ∧ ∀ Z : ℝ, 0 < Z →
        ∀ X : Fin p → ℝ → Matrix (Fin 2) (Fin 2) ℂ,
          (∀ i, HasWeightedOrder q Z (μ i) (Bs i) (Rs i) (X i)) →
          HasWeightedOrder q Z (∑ i, μ i) B R (fun z => (List.ofFn fun i => X i z).prod)) := by
  obtain ⟨CM, hCM, h22, -, -⟩ := lemma_1 q hq
  have hCM0 : 0 < CM := by linarith
  refine ⟨fun μ η BX RX BY RY hBX hRX hBY hRY => ?_, part2 q CM hCM h22⟩
  have hmax : 0 < max RX RY := lt_max_of_lt_left hRX
  exact ⟨BX * BY * CM ^ (μ + η + 1), 2 * max RX RY * CM, by positivity, by positivity,
    fun Z hZ X Y hX hY => part1_core q CM hCM h22 μ η BX RX BY RY hBX hRX hBY hRY Z hZ X Y hX hY⟩
