-- Prove2me | solution 1 for GeneralQPA.lemma_S4_27
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:53:24.053456+00:00
-- url     : https://prove2.me/submissions/5f6afc34-4e77-4539-90c3-e510b2621c6e

import Mathlib
import Definitions.hex_e6.hex_4f.Def_GeneralQPA_Diagrams
import Definitions.hex_a6.hex_93.Def_GeneralQPA_Tableaux

open GeneralQPA
open scoped BigOperators
open Finset Filter Topology

attribute [local instance] Classical.propDecidable

namespace S427

/-- The rational function `h ↦ (1/R) Π_j (Δ̄_{ij} + R_j + (j-i) h) / Π_{j≠i} (Δ̄_{ij} + (j-i) h)`. -/
noncomputable def fh {d : ℕ} (x Rv : Fin d → ℝ) (i : Fin d) (h : ℝ) : ℝ :=
  (1 / ∑ j, Rv j) * (∏ j, (x i - x j + Rv j + ((j : ℝ) - (i : ℝ)) * h)) /
    ∏ j ∈ Finset.univ.erase i, (x i - x j + ((j : ℝ) - (i : ℝ)) * h)

lemma fh_zero {d : ℕ} (x Rv : Fin d → ℝ) (i : Fin d) : fh x Rv i 0 = Acoef x Rv i := by
  simp [fh, Acoef, nGap]

lemma fh_differentiable {d : ℕ} (x Rv : Fin d → ℝ) (i : Fin d)
    (hx : ∀ j, j ≠ i → x i - x j ≠ 0) : DifferentiableAt ℝ (fh x Rv i) 0 := by
  unfold fh
  apply DifferentiableAt.div
  · apply DifferentiableAt.mul (differentiableAt_const _)
    apply DifferentiableAt.fun_finsetProd
    intro j _
    fun_prop
  · apply DifferentiableAt.fun_finsetProd
    intro j _
    fun_prop
  · simp only [mul_zero, add_zero]
    rw [Finset.prod_ne_zero_iff]
    intro j hj
    exact hx j (Finset.ne_of_mem_erase hj)

lemma fh_bdd {d : ℕ} (x Rv : Fin d → ℝ) (i : Fin d)
    (hx : ∀ j, j ≠ i → x i - x j ≠ 0) :
    BddAbove (Set.range fun n : ℕ => |slope (fh x Rv i) 0 (1 / (n : ℝ))|) := by
  have hd := (fh_differentiable x Rv i hx).hasDerivAt
  rw [hasDerivAt_iff_tendsto_slope] at hd
  have h1 : Tendsto (fun n : ℕ => (1 / (n : ℝ))) atTop (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · exact tendsto_one_div_atTop_nhds_zero_nat
    · filter_upwards [eventually_gt_atTop 0] with n hn
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff, one_div, inv_eq_zero, Nat.cast_eq_zero]
      omega
  have := (hd.comp h1).abs
  exact this.bddAbove_range

noncomputable def Kfun {d : ℕ} (x Rv : Fin d → ℝ) : ℝ :=
  ∑ i, ⨆ n : ℕ, |slope (fh x Rv i) 0 (1 / (n : ℝ))|

lemma formula_nonneg {d : ℕ} (ς lam : YD d) (m : ℕ) (i : Fin d) (hanti : Antitone ς)
    (hlam : IsValidEnv ς lam m) : 0 ≤ fSymbolSqFormula ς lam m i := by
  unfold fSymbolSqFormula
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  rw [mul_div_assoc, mul_div_assoc, ← Finset.prod_div_distrib]
  apply mul_nonneg (by positivity)
  apply mul_nonneg
  · have := hlam.1 i
    have : (0 : ℤ) ≤ ς i - lam i + ((i : ℤ) - (i : ℤ)) := by omega
    exact_mod_cast this
  · apply Finset.prod_nonneg
    intro j hj
    rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hj) with hji | hji
    · have hj1 : j.val + 1 < d := by have := i.isLt; have : j.val < i.val := hji; omega
      have h1 := hlam.2.1 j hj1
      have h2 : ς i ≤ ς (nextRow j hj1) := hanti (by
        show (nextRow j hj1) ≤ i
        rw [Fin.le_def]; simp [nextRow]; exact hji)
      have h3 : (j : ℕ) < (i : ℕ) := hji
      have h4 : ς i ≤ ς j := hanti (le_of_lt hji)
      apply div_nonneg_of_nonpos
      · have : ς i - lam j + ((j : ℤ) - (i : ℤ)) ≤ 0 := by omega
        exact_mod_cast this
      · have : ς i - ς j + ((j : ℤ) - (i : ℤ)) ≤ 0 := by omega
        exact_mod_cast this
    · have h1 := hlam.1 j
      have h3 : (i : ℕ) < (j : ℕ) := hji
      have h4 : ς j ≤ ς i := hanti (le_of_lt hji)
      apply div_nonneg
      · have : 0 ≤ ς i - lam j + ((j : ℤ) - (i : ℤ)) := by omega
        exact_mod_cast this
      · have : 0 ≤ ς i - ς j + ((j : ℤ) - (i : ℤ)) := by omega
        exact_mod_cast this

end S427

open S427 in
/-- Part (ii) of Lemma S4.27. -/
theorem part2 {d : ℕ} :
    ∃ K : (Fin d → ℝ) → (Fin d → ℝ) → ℝ, ∀ n : ℕ, 1 ≤ n → ∀ ς ∈ partitionsOf d n,
      ∀ m : ℕ, 1 ≤ m → ∀ lam : YD d, IsValidEnv ς lam m → ∀ i : Fin d,
        (∀ j, j ≠ i → nGap (normalized ς n) i j ≠ 0) →
          |fSymbol ς lam m i ^ 2 -
              Acoef (normalized ς n) (fun j => ((ς j - lam j : ℤ) : ℝ) / n) i| ≤
            K (normalized ς n) (fun j => ((ς j - lam j : ℤ) : ℝ) / n) / n := by
  refine ⟨Kfun, ?_⟩
  intro n hn ς hς m hm lam hlam i hgap
  have hpart : IsPartitionOf n ς := (Finset.mem_filter.mp hς).2
  have hanti : Antitone ς := hpart.1
  set x := normalized ς n with hx
  set Rv : Fin d → ℝ := fun j => ((ς j - lam j : ℤ) : ℝ) / n with hRv
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hgap' : ∀ j, j ≠ i → x i - x j ≠ 0 := hgap
  -- removability of the box in row `i`
  have hrem : RemovableAt ς i := by
    intro h
    have h1 : ς (nextRow i h) ≤ ς i := hanti (by
      show i ≤ nextRow i h
      rw [Fin.le_def]; simp [nextRow])
    have h2 : ς (nextRow i h) ≠ ς i := by
      intro heq
      apply hgap (nextRow i h) (by simp [nextRow, Fin.ext_iff])
      simp only [nGap, hx, normalized, heq, sub_self]
    omega
  -- the denominators are nonzero
  have hD : ∀ j ∈ Finset.univ.erase i, (((ς i - ς j + ((j : ℤ) - (i : ℤ)) : ℤ) : ℝ)) ≠ 0 := by
    intro j hj
    rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hj) with hji | hji
    · have h3 : (j : ℕ) < (i : ℕ) := hji
      have h4 : ς i ≤ ς j := hanti (le_of_lt hji)
      have : ς i - ς j + ((j : ℤ) - (i : ℤ)) ≠ 0 := by omega
      exact_mod_cast this
    · have h3 : (i : ℕ) < (j : ℕ) := hji
      have h4 : ς j ≤ ς i := hanti (le_of_lt hji)
      have : ς i - ς j + ((j : ℤ) - (i : ℤ)) ≠ 0 := by omega
      exact_mod_cast this
  have hF : fSymbol ς lam m i ^ 2 = fh x Rv i (1 / n) := by
    unfold fSymbol
    rw [if_pos hrem, Real.sq_sqrt (formula_nonneg ς lam m i hanti hlam)]
    unfold fh fSymbolSqFormula
    have e1 : ∀ j, x i - x j + Rv j + ((j : ℝ) - (i : ℝ)) * (1 / n) =
        (((ς i - lam j + ((j : ℤ) - (i : ℤ)) : ℤ) : ℝ)) / n := by
      intro j
      simp only [hx, hRv, normalized]
      push_cast
      field_simp
      ring
    have e2 : ∀ j, x i - x j + ((j : ℝ) - (i : ℝ)) * (1 / n) =
        (((ς i - ς j + ((j : ℤ) - (i : ℤ)) : ℤ) : ℝ)) / n := by
      intro j
      simp only [hx, normalized]
      push_cast
      field_simp
    have e3 : ∑ j, Rv j = (m : ℝ) / n := by
      simp only [hRv]
      rw [← Finset.sum_div]
      congr 1
      have := hlam.2.2
      exact_mod_cast this
    simp_rw [e1, e2]
    rw [e3, Finset.prod_div_distrib, Finset.prod_div_distrib, Finset.prod_const, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin]
    have hPD := Finset.prod_ne_zero_iff.mpr hD
    have hd1 : 1 ≤ d := by have := i.isLt; omega
    have hpow : (n : ℝ) ^ d = (n : ℝ) ^ (d - 1) * n := by
      rw [← pow_succ]; congr 1; omega
    rw [hpow]
    field_simp
  rw [hF, ← fh_zero]
  have hslope : fh x Rv i (1 / n) - fh x Rv i 0 = slope (fh x Rv i) 0 (1 / n) / n := by
    rw [slope_def_field]
    field_simp
    ring
  rw [hslope, abs_div, abs_of_pos hn']
  apply div_le_div_of_nonneg_right _ hn'.le
  calc |slope (fh x Rv i) 0 (1 / n)| ≤ ⨆ n' : ℕ, |slope (fh x Rv i) 0 (1 / (n' : ℝ))| :=
        le_ciSup (fh_bdd x Rv i hgap') n
    _ ≤ Kfun x Rv := by
        unfold Kfun
        exact Finset.single_le_sum
          (f := fun i => ⨆ n' : ℕ, |slope (fh x Rv i) 0 (1 / (n' : ℝ))|)
          (fun i _ => Real.iSup_nonneg (fun _ => abs_nonneg _)) (Finset.mem_univ i)


/-- Part (i) of Lemma S4.27. -/
theorem part1 {d : ℕ} :
    ∀ n : ℕ, 0 < n → ∀ ς lam : YD d,
      ((∀ i, lam i ≤ ς i) ∧ ∀ i (h : i.val + 1 < d), ς (nextRow i h) ≤ lam i) ↔
        IsValidRates (normalized ς n) (fun j => ((ς j - lam j : ℤ) : ℝ) / n) := by
  intro n hn ς lam
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  constructor
  · rintro ⟨h1, h2⟩ j
    refine ⟨?_, ?_⟩
    · apply div_nonneg _ hn'.le
      have := h1 j
      have : (0 : ℤ) ≤ ς j - lam j := by omega
      exact_mod_cast this
    · intro h
      simp only [normalized]
      rw [div_sub_div_same, div_le_div_iff_of_pos_right hn']
      have := h2 j h
      have : ς j - lam j ≤ ς j - ς (nextRow j h) := by omega
      exact_mod_cast this
  · intro H
    refine ⟨fun j => ?_, fun j h => ?_⟩
    · have := (H j).1
      rw [le_div_iff₀ hn', zero_mul] at this
      have : (0 : ℤ) ≤ ς j - lam j := by exact_mod_cast this
      omega
    · have := (H j).2 h
      simp only [normalized] at this
      rw [div_sub_div_same, div_le_div_iff_of_pos_right hn'] at this
      have : ς j - lam j ≤ ς j - ς (nextRow j h) := by exact_mod_cast this
      omega

/-- The terminal row is at least `k`. -/
lemma terminal_ge {d : ℕ} (k : Fin d) (x : Fin d → ℝ) (hx : Antitone x) (R : ℝ) (hR : 0 < R) :
    k ≤ realTerminal x k R := by
  unfold realTerminal
  split_ifs with hne
  · apply Finset.le_min'
    intro y hy
    rw [Finset.mem_filter] at hy
    by_contra hlt
    push Not at hlt
    have hy1 : y.val + 1 < d := by have := k.isLt; have : y.val < k.val := hlt; omega
    have h1 := hy.2 hy1
    have h2 : x k ≤ x (nextRow y hy1) := hx (by
      show nextRow y hy1 ≤ k
      rw [Fin.le_def]; simp [nextRow]; exact hlt)
    linarith
  · exact le_rfl

/-- The cycle identity behind the telescoping: `Δ̄_{k,j} + R^{[µ]}_j = h(σ j)`. -/
lemma key_cycle {d : ℕ} (k : Fin d) (x : Fin d → ℝ) (hx : Antitone x) (R : ℝ) (hR : 0 < R)
    (j : Fin d) :
    x k - x j + overhangRates x k R j =
      (fun j => if j = k then R else x k - x j) (Fin.cycleIcc k (realTerminal x k R) j) := by
  have hTk := terminal_ge k x hx R hR
  set T := realTerminal x k R with hT
  have : NeZero d := ⟨by have := k.isLt; omega⟩
  by_cases h1 : j < k
  · rw [Fin.cycleIcc_of_lt h1]
    simp [overhangRates, h1, ne_of_lt h1]
  by_cases h2 : j < T
  · rw [Fin.cycleIcc_of_ge_of_lt (not_lt.mp h1) h2]
    have hj1 : j.val + 1 < d := by have := T.isLt; have : j.val < T.val := h2; omega
    have heq : j + 1 = nextRow j hj1 := by
      ext
      rw [Fin.val_add, Fin.val_one', Nat.one_mod_eq_one.mpr (by omega), Nat.mod_eq_of_lt hj1]
      simp [nextRow]
    have hne : nextRow j hj1 ≠ k := by
      intro h
      have : (nextRow j hj1).val = k.val := by rw [h]
      simp [nextRow] at this
      have : k.val ≤ j.val := not_lt.mp h1
      omega
    simp only [heq, if_neg hne]
    simp only [overhangRates, h1, if_false, h2, if_true, dif_pos hj1, ← hT]
    ring
  by_cases h3 : j = T
  · rw [h3, Fin.cycleIcc_of_last hTk]
    have h1' : ¬ T < k := by rw [← h3]; exact h1
    simp only [overhangRates, ← hT, h1', if_false, lt_irrefl, if_true]
    ring
  · have h4 : T < j := lt_of_le_of_ne (not_lt.mp h2) (Ne.symm h3)
    rw [Fin.cycleIcc_of_gt h4]
    have hne : j ≠ k := by
      intro h; rw [h] at h4; exact absurd (lt_of_le_of_lt hTk h4) (lt_irrefl _)
    simp only [overhangRates, ← hT, h1, h2, h3, if_false, if_neg hne]
    ring

/-- Part (iii) of Lemma S4.27. -/
theorem part3 {d : ℕ} (k : Fin d) :
    ∀ x : Fin d → ℝ, Antitone x → (∀ i j, i ≠ j → x i ≠ x j) → ∀ R : ℝ, 0 < R →
      ∀ i, Acoef x (overhangRates x k R) i = if i = k then 1 else 0 := by
  intro x hx hdist R hR i
  have hTk := terminal_ge k x hx R hR
  have hkey := key_cycle k x hx R hR
  set T := realTerminal x k R with hT
  set σ := Fin.cycleIcc k T with hσ
  set h : Fin d → ℝ := fun j => if j = k then R else x k - x j with hh
  -- the rates sum to `R`
  have hsum : ∑ j, overhangRates x k R j = R := by
    have e1 : ∑ j, (x k - x j + overhangRates x k R j) = ∑ j, h (σ j) :=
      Finset.sum_congr rfl (fun j _ => hkey j)
    rw [Equiv.sum_comp σ h, Finset.sum_add_distrib] at e1
    have e2 : ∑ j, h j = R + ∑ j ∈ Finset.univ.erase k, (x k - x j) := by
      rw [← Finset.add_sum_erase Finset.univ h (Finset.mem_univ k)]
      congr 1
      · simp [hh]
      · apply Finset.sum_congr rfl
        intro j hj
        simp [hh, Finset.ne_of_mem_erase hj]
    have e3 : ∑ j, (x k - x j) = ∑ j ∈ Finset.univ.erase k, (x k - x j) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
      simp
    linarith
  have hP : ∏ j ∈ Finset.univ.erase k, (x k - x j) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro j hj
    exact sub_ne_zero.mpr (hdist k j (Ne.symm (Finset.ne_of_mem_erase hj)))
  unfold Acoef
  rw [hsum]
  split_ifs with hik
  · subst hik
    have e1 : ∏ j, (nGap x i j + overhangRates x i R j) = ∏ j, h (σ j) :=
      Finset.prod_congr rfl (fun j _ => by rw [← hkey j]; simp [nGap])
    rw [e1, Equiv.prod_comp σ h, ← Finset.mul_prod_erase Finset.univ h (Finset.mem_univ i)]
    have e2 : ∏ j ∈ Finset.univ.erase i, h j = ∏ j ∈ Finset.univ.erase i, nGap x i j := by
      apply Finset.prod_congr rfl
      intro j hj
      simp [hh, Finset.ne_of_mem_erase hj, nGap]
    rw [e2]
    have hP' : ∏ j ∈ Finset.univ.erase i, nGap x i j ≠ 0 := by simpa [nGap] using hP
    simp only [hh, if_pos rfl]
    field_simp
  · -- some factor vanishes
    have hzero : ∏ j, (nGap x i j + overhangRates x k R j) = 0 := by
      by_cases hik' : i < k
      · apply Finset.prod_eq_zero (Finset.mem_univ i)
        simp [nGap, overhangRates, hik']
      by_cases hiT : T < i
      · apply Finset.prod_eq_zero (Finset.mem_univ i)
        have h1 : ¬ i < T := not_lt.mpr (le_of_lt hiT)
        have h2 : i ≠ T := ne_of_gt hiT
        simp [nGap, overhangRates, hik', ← hT, h1, h2]
      · -- k < i ≤ T: the factor `j = i - 1` vanishes
        have hki : k < i := lt_of_le_of_ne (not_lt.mp hik') (Ne.symm hik)
        have hi0 : 0 < i.val := by have : k.val < i.val := hki; omega
        let j : Fin d := ⟨i.val - 1, by omega⟩
        have hj1 : j.val + 1 < d := by simp [j]; omega
        have hjk : ¬ j < k := by
          intro h; have : j.val < k.val := h; simp [j] at this
          have : k.val < i.val := hki; omega
        have hjT : j < T := by
          have : i ≤ T := not_lt.mp hiT
          show j.val < T.val
          have : i.val ≤ T.val := this
          simp [j]; omega
        have hnext : nextRow j hj1 = i := by ext; simp [nextRow, j]; omega
        apply Finset.prod_eq_zero (Finset.mem_univ j)
        simp only [nGap, overhangRates, hjk, if_false, ← hT, hjT, if_true, dif_pos hj1, hnext]
        ring
    rw [hzero]
    simp

theorem solution {d : ℕ} (k : Fin d) :
    (∀ n : ℕ, 0 < n → ∀ ς lam : YD d,
      ((∀ i, lam i ≤ ς i) ∧ ∀ i (h : i.val + 1 < d), ς (nextRow i h) ≤ lam i) ↔
        IsValidRates (normalized ς n) (fun j => ((ς j - lam j : ℤ) : ℝ) / n)) ∧
    (∃ K : (Fin d → ℝ) → (Fin d → ℝ) → ℝ, ∀ n : ℕ, 1 ≤ n → ∀ ς ∈ partitionsOf d n,
      ∀ m : ℕ, 1 ≤ m → ∀ lam : YD d, IsValidEnv ς lam m → ∀ i : Fin d,
        (∀ j, j ≠ i → nGap (normalized ς n) i j ≠ 0) →
          |fSymbol ς lam m i ^ 2 -
              Acoef (normalized ς n) (fun j => ((ς j - lam j : ℤ) : ℝ) / n) i| ≤
            K (normalized ς n) (fun j => ((ς j - lam j : ℤ) : ℝ) / n) / n) ∧
    (∀ x : Fin d → ℝ, Antitone x → (∀ i j, i ≠ j → x i ≠ x j) → ∀ R : ℝ, 0 < R →
      ∀ i, Acoef x (overhangRates x k R) i = if i = k then 1 else 0) :=
  ⟨part1, part2, part3 k⟩
