-- Prove2me | solution 1 for ParetoIneff.lemma_3
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-11T17:21:51.197785+00:00
-- url     : https://prove2.me/submissions/94a336f3-6e9e-4678-9bf2-7100aa537952

import Mathlib
import Definitions.hex_f2.hex_e0.Def_ParetoIneff_Mech_Q
import Definitions.hex_b9.hex_c2.Def_ParetoIneff_SP
import Theorems.hex_7a.hex_f4.Thm_ParetoIneff_footnote_10

open NNReal ParetoIneff

private lemma sp_isComponents {n : ℕ} (α : ℝ) (τ : TieRule n) (m : ℕ) :
    (SP α τ).IsComponents m (fun j => SPComp α (τ.pick m j)) := by
  intro s
  exact ⟨fun _ => rfl, fun _ => rfl⟩

private lemma spComp_eq_of_xy {n : ℕ} (hn : 2 ≤ n) (α : ℝ) (hα : 1 ≤ α)
    (σ : (Fin n → ℝ≥0) → Fin n) (hσ : ∀ (w : Fin n → ℝ≥0) (i : Fin n), w (σ w) ≤ w i)
    (v : Fin n → ℝ≥0) (k₀ : Fin n) (x y : ℝ≥0)
    (hxy : x < y) (hy_res : (y : ℝ) ≤ α * (x : ℝ))
    (hx_other : ∀ i, i ≠ k₀ → x ≤ v i) (hvk : v k₀ ≤ y) :
    let s : Fin n → ℝ≥0 := fun i => if i = k₀ then x else y
    (SPComp α σ).IsEq v s ∧ σ s = k₀ := by
  intro s
  have : Nonempty (Fin n) := ⟨k₀⟩
  have hne_other : Nonempty {i' : Fin n // i' ≠ k₀} := by
    by_cases h0 : (⟨0, by omega⟩ : Fin n) = k₀
    · refine ⟨⟨⟨1, by omega⟩, ?_⟩⟩
      rw [← h0]
      simp [Fin.ext_iff]
    · exact ⟨⟨⟨0, by omega⟩, h0⟩⟩
  have hwin : σ s = k₀ := by
    by_contra hne
    have hle := hσ s k₀
    simp only [s, if_neg hne, if_pos rfl] at hle
    exact not_lt_of_ge hle hxy
  have hinf_other : (⨅ i' : {i' : Fin n // i' ≠ k₀}, s i') = y := by
    have : ∀ i' : {i' : Fin n // i' ≠ k₀}, s i' = y := fun i' => if_neg i'.2
    simp [this]
  have hinf_all : (⨅ i', s i') = x := by
    apply le_antisymm
    · calc (⨅ i', s i') ≤ s k₀ := ciInf_le (OrderBot.bddBelow _) k₀
        _ = x := if_pos rfl
    · apply le_ciInf
      intro i
      by_cases hi : i = k₀
      · simp [s, hi]
      · simp [s, hi, hxy.le]
  have hpay_k : (SPComp α σ).pay s k₀ = y := by
    change (if k₀ = σ s then min (⨅ i' : {i' : Fin n // i' ≠ σ s}, s i') (α.toNNReal * ⨅ i', s i') else 0) = y
    rw [hwin, if_pos rfl, hinf_other, hinf_all]
    apply min_eq_left
    rw [← NNReal.coe_le_coe, NNReal.coe_mul, Real.coe_toNNReal α (by linarith)]
    exact hy_res
  refine ⟨?_, hwin⟩
  intro i b
  unfold SingleTaskMech.utility
  by_cases hi : i = k₀
  · subst hi
    have hcur : ((SPComp α σ).pay s i : ℝ) - (if (SPComp α σ).alloc s = i then (v i : ℝ) else 0) =
        (y : ℝ) - (v i : ℝ) := by
      rw [hpay_k]
      have ha : (SPComp α σ).alloc s = i := hwin
      rw [if_pos ha]
    rw [hcur]
    by_cases hwin' : (SPComp α σ).alloc (Function.update s i b) = i
    · rw [if_pos hwin']
      have hwin'' : σ (Function.update s i b) = i := hwin'
      have hpay_le : (SPComp α σ).pay (Function.update s i b) i ≤ y := by
        change (if i = σ (Function.update s i b) then
          min (⨅ i' : {i' : Fin n // i' ≠ σ (Function.update s i b)}, Function.update s i b i')
              (α.toNNReal * ⨅ i', Function.update s i b i') else 0) ≤ y
        rw [hwin'', if_pos rfl]
        refine le_trans (min_le_left _ _) ?_
        have hupd : ∀ i' : {i' : Fin n // i' ≠ i}, Function.update s i b i' = y := by
          intro i'
          rw [Function.update_of_ne i'.2]
          exact if_neg i'.2
        simp [hupd]
      have hpay_le' : ((SPComp α σ).pay (Function.update s i b) i : ℝ) ≤ (y : ℝ) := hpay_le
      linarith
    · rw [if_neg hwin']
      have hwin'' : σ (Function.update s i b) ≠ i := hwin'
      have hpay0 : (SPComp α σ).pay (Function.update s i b) i = 0 := by
        change (if i = σ (Function.update s i b) then _ else 0) = 0
        rw [if_neg (Ne.symm hwin'')]
      rw [hpay0]
      have : (v i : ℝ) ≤ (y : ℝ) := hvk
      simp only [NNReal.coe_zero, sub_zero]
      linarith
  · have hcur0 : ((SPComp α σ).pay s i : ℝ) - (if (SPComp α σ).alloc s = i then (v i : ℝ) else 0) = 0 := by
      have ha : (SPComp α σ).alloc s ≠ i := by change σ s ≠ i; rw [hwin]; exact Ne.symm hi
      have hp : (SPComp α σ).pay s i = 0 := by
        change (if i = σ s then _ else 0) = 0
        rw [hwin, if_neg hi]
      rw [hp, if_neg ha]
      simp
    rw [hcur0]
    by_cases hwin' : (SPComp α σ).alloc (Function.update s i b) = i
    · rw [if_pos hwin']
      have hwin'' : σ (Function.update s i b) = i := hwin'
      have hpay_le : (SPComp α σ).pay (Function.update s i b) i ≤ x := by
        change (if i = σ (Function.update s i b) then
          min (⨅ i' : {i' : Fin n // i' ≠ σ (Function.update s i b)}, Function.update s i b i')
              (α.toNNReal * ⨅ i', Function.update s i b i') else 0) ≤ x
        rw [hwin'', if_pos rfl]
        refine le_trans (min_le_left _ _) ?_
        calc (⨅ i' : {i' : Fin n // i' ≠ i}, Function.update s i b i')
            ≤ Function.update s i b k₀ :=
              ciInf_le (OrderBot.bddBelow _) (⟨k₀, Ne.symm hi⟩ : {i' : Fin n // i' ≠ i})
          _ = s k₀ := Function.update_of_ne (Ne.symm hi) _ _
          _ = x := if_pos rfl
      have hpay_le' : ((SPComp α σ).pay (Function.update s i b) i : ℝ) ≤ (x : ℝ) := hpay_le
      have hxv : (x : ℝ) ≤ (v i : ℝ) := hx_other i hi
      linarith
    · rw [if_neg hwin']
      have hwin'' : σ (Function.update s i b) ≠ i := hwin'
      have hpay0 : (SPComp α σ).pay (Function.update s i b) i = 0 := by
        change (if i = σ (Function.update s i b) then _ else 0) = 0
        rw [if_neg (Ne.symm hwin'')]
      simp [hpay0]

private lemma spComp_eq_two_zeros {n : ℕ} (α : ℝ)
    (σ : (Fin n → ℝ≥0) → Fin n) (hσ : ∀ (w : Fin n → ℝ≥0) (i : Fin n), w (σ w) ≤ w i)
    (v : Fin n → ℝ≥0) (k₀ i₁ : Fin n) (hne : i₁ ≠ k₀) (hk₀ : v k₀ = 0) (hi₁ : v i₁ = 0) :
    (SPComp α σ).IsEq v v ∧ v (σ v) = 0 := by
  have hv_win : v (σ v) = 0 := le_antisymm (by simpa [hk₀] using hσ v k₀) bot_le
  have hzero_other : ∀ i : Fin n, ∃ i' : {i' : Fin n // i' ≠ i}, v i' = 0 := by
    intro i
    by_cases h : i = k₀
    · exact ⟨⟨i₁, by rwa [h]⟩, hi₁⟩
    · exact ⟨⟨k₀, Ne.symm h⟩, hk₀⟩
  have hpay_zero : ∀ (i : Fin n) (b : ℝ≥0), (SPComp α σ).pay (Function.update v i b) i = 0 := by
    intro i b
    change (if i = σ (Function.update v i b) then
      min (⨅ j : {j : Fin n // j ≠ σ (Function.update v i b)}, Function.update v i b j)
          (α.toNNReal * ⨅ j, Function.update v i b j) else 0) = 0
    split_ifs with hwin
    · rcases hzero_other i with ⟨i', hi'⟩
      have hinf0 : (⨅ j : {j : Fin n // j ≠ σ (Function.update v i b)}, Function.update v i b j) = 0 := by
        apply le_antisymm _ bot_le
        have hne' : i'.1 ≠ σ (Function.update v i b) := by rw [← hwin]; exact i'.2
        calc (⨅ j : {j : Fin n // j ≠ σ (Function.update v i b)}, Function.update v i b j)
            ≤ Function.update v i b i'.1 :=
              ciInf_le (OrderBot.bddBelow _) (⟨i'.1, hne'⟩ : {j : Fin n // j ≠ σ (Function.update v i b)})
          _ = v i'.1 := Function.update_of_ne i'.2 _ _
          _ = 0 := hi'
      rw [hinf0]
      exact min_eq_left bot_le
    · rfl
  refine ⟨?_, hv_win⟩
  intro i b
  unfold SingleTaskMech.utility
  have hpay_cur : (SPComp α σ).pay v i = 0 := by
    simpa [Function.update_eq_self] using hpay_zero i (v i)
  rw [hpay_zero i b, hpay_cur]
  have hcur_sub : (0 : ℝ) - (if (SPComp α σ).alloc v = i then (v i : ℝ) else 0) = 0 := by
    split_ifs with h
    · change σ v = i at h
      rw [← h, hv_win]
      simp
    · simp
  simp only [NNReal.coe_zero]
  rw [hcur_sub]
  split_ifs
  · linarith [(v i).2]
  · linarith

theorem solution {n : ℕ} (hn : 2 ≤ n) (α : ℝ) (hα : 1 < α) (τ : TieRule n) (m : ℕ)
    (t : Fin n → Fin m → ℝ≥0) (k : Fin m → Fin n)
    (hk : ∀ j, (t (k j) j : ℝ) ≤ α * ((⨅ i, t i j : ℝ≥0) : ℝ)) :
    ∃ s ∈ (SP α τ).Q m t, ∀ j, t ((SP α τ).alloc m s j) j = t (k j) j ∧
      ((0 < ⨅ i, t i j) ∨ (∀ i, t i j = 0 → i = k j) → (SP α τ).alloc m s j = k j) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hper : ∀ j : Fin m, ∃ sj : Fin n → ℝ≥0,
      (SPComp α (τ.pick m j)).IsEq (col t j) sj ∧
      col t j ((SPComp α (τ.pick m j)).alloc sj) = col t j (k j) ∧
      ((0 < ⨅ i, t i j) ∨ (∀ i, t i j = 0 → i = k j) →
        (SPComp α (τ.pick m j)).alloc sj = k j) := by
    intro j
    let v : Fin n → ℝ≥0 := col t j
    let f : ℝ≥0 := ⨅ i, v i
    have hf_le : ∀ i, f ≤ v i := fun i => ciInf_le (OrderBot.bddBelow _) i
    by_cases hlt : f < v (k j)
    · have hres := spComp_eq_of_xy hn α hα.le (τ.pick m j) (τ.pick_min m j) v (k j) f (v (k j))
        hlt (hk j) (fun i _ => hf_le i) le_rfl
      refine ⟨fun i => if i = k j then f else v (k j), hres.1, ?_, fun _ => hres.2⟩
      simp [SPComp, hres.2]
    · have hvk_eq : v (k j) = f := le_antisymm (not_lt.mp hlt) (hf_le (k j))
      by_cases hf_pos : 0 < f
      · let c : ℝ≥0 := ((1 + α) / 2).toNNReal * f
        have hc_gt : f < c := by
          rw [← NNReal.coe_lt_coe]
          simp only [c, NNReal.coe_mul, Real.coe_toNNReal _ (by linarith : 0 ≤ (1 + α) / 2)]
          have hf_pos' : (0 : ℝ) < (f : ℝ) := hf_pos
          nlinarith
        have hc_le : (c : ℝ) ≤ α * (f : ℝ) := by
          simp only [c, NNReal.coe_mul, Real.coe_toNNReal _ (by linarith : 0 ≤ (1 + α) / 2)]
          have hf_nn : (0 : ℝ) ≤ (f : ℝ) := f.2
          nlinarith
        have hres := spComp_eq_of_xy hn α hα.le (τ.pick m j) (τ.pick_min m j) v (k j) f c
          hc_gt hc_le (fun i _ => hf_le i) (by rw [hvk_eq]; exact hc_gt.le)
        refine ⟨fun i => if i = k j then f else c, hres.1, ?_, fun _ => hres.2⟩
        simp [SPComp, hres.2]
      · have hf0 : f = 0 := le_antisymm (not_lt.mp hf_pos) bot_le
        have hvk0 : v (k j) = 0 := by rw [hvk_eq, hf0]
        by_cases huniq : ∀ i, t i j = 0 → i = k j
        · have hne_other : Nonempty {i' : Fin n // i' ≠ k j} := by
            by_cases h0 : (⟨0, by omega⟩ : Fin n) = k j
            · refine ⟨⟨⟨1, by omega⟩, ?_⟩⟩
              rw [← h0]; simp [Fin.ext_iff]
            · exact ⟨⟨⟨0, by omega⟩, h0⟩⟩
          let m2 : ℝ≥0 := ⨅ i' : {i' : Fin n // i' ≠ k j}, v i'
          have hm2_pos : 0 < m2 := by
            obtain ⟨i', hi'⟩ := Finite.exists_min (fun i' : {i' : Fin n // i' ≠ k j} => v i')
            have hm2_eq : m2 = v i' := le_antisymm (ciInf_le (OrderBot.bddBelow _) i') (le_ciInf hi')
            rw [hm2_eq]
            exact pos_iff_ne_zero.mpr (fun h0 => i'.2 (huniq i'.1 h0))
          let c : ℝ≥0 := ((1 + α) / 2).toNNReal * m2
          have hc_gt : m2 < c := by
            rw [← NNReal.coe_lt_coe]
            simp only [c, NNReal.coe_mul, Real.coe_toNNReal _ (by linarith : 0 ≤ (1 + α) / 2)]
            have : (0 : ℝ) < (m2 : ℝ) := hm2_pos
            nlinarith
          have hc_le : (c : ℝ) ≤ α * (m2 : ℝ) := by
            simp only [c, NNReal.coe_mul, Real.coe_toNNReal _ (by linarith : 0 ≤ (1 + α) / 2)]
            have : (0 : ℝ) ≤ (m2 : ℝ) := m2.2
            nlinarith
          have hres := spComp_eq_of_xy hn α hα.le (τ.pick m j) (τ.pick_min m j) v (k j) m2 c
            hc_gt hc_le (fun i hi => ciInf_le (OrderBot.bddBelow _) (⟨i, hi⟩ : {i' : Fin n // i' ≠ k j})) (by rw [hvk0]; exact bot_le)
          refine ⟨fun i => if i = k j then m2 else c, hres.1, ?_, fun _ => hres.2⟩
          simp [SPComp, hres.2]
        · push Not at huniq
          obtain ⟨i₁, hi₁0, hi₁ne⟩ := huniq
          have hres := spComp_eq_two_zeros α (τ.pick m j) (τ.pick_min m j) v (k j) i₁ hi₁ne hvk0 hi₁0
          refine ⟨v, hres.1, ?_, ?_⟩
          · change v (τ.pick m j v) = v (k j)
            rw [hres.2, hvk0]
          · intro hdisj
            rcases hdisj with hpos | hu
            · exact absurd hpos (by change ¬ 0 < f; rw [hf0]; exact lt_irrefl 0)
            · exact absurd (hu i₁ hi₁0) hi₁ne
  choose sj hsj_eq hsj_cost hsj_win using hper
  refine ⟨fun i j => sj j i, ?_, ?_⟩
  · change (SP α τ).IsEq m t (fun i j => sj j i)
    rw [ParetoIneff.footnote_10 (SP α τ) m (fun j => SPComp α (τ.pick m j)) (sp_isComponents α τ m)]
    intro j
    exact hsj_eq j
  · intro j
    exact ⟨hsj_cost j, hsj_win j⟩
