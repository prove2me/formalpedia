-- Prove2me | solution 1 for ParetoIneff.theorem_7
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-11T17:19:53.784678+00:00
-- url     : https://prove2.me/submissions/166ee5a9-4c46-4ebb-bf0e-609a46058486

import Mathlib
import Definitions.hex_65.hex_ad.Def_ParetoIneff_Mech_PoA
import Definitions.hex_b9.hex_c2.Def_ParetoIneff_SP
import Theorems.hex_24.hex_20.Thm_ParetoIneff_lemma_2
import Theorems.hex_00.hex_80.Thm_ParetoIneff_lemma_4

open NNReal ENNReal ParetoIneff

private lemma load_nonneg {n m : ℕ} (t : Fin n → Fin m → ℝ≥0) (y : Fin m → Fin n) (i : Fin n) :
    0 ≤ MatousekLP.Scheduling.load (costMatrix t) y i := by
  unfold MatousekLP.Scheduling.load
  exact Finset.sum_nonneg (fun j _ => (t i j).2)

private lemma makespan_nonneg {n m : ℕ} [Nonempty (Fin n)] (t : Fin n → Fin m → ℝ≥0)
    (y : Fin m → Fin n) : 0 ≤ MatousekLP.Scheduling.makespan (costMatrix t) y := by
  unfold MatousekLP.Scheduling.makespan
  obtain ⟨i₀⟩ := ‹Nonempty (Fin n)›
  exact le_trans (load_nonneg t y i₀) (le_ciSup (Finite.bddAbove_range _) i₀)

private lemma opt_nonneg {n m : ℕ} [Nonempty (Fin n)] (t : Fin n → Fin m → ℝ≥0) :
    0 ≤ OPT t := by
  unfold OPT
  apply le_ciInf
  intro y
  exact makespan_nonneg t y

theorem solution {n : ℕ} (hn : 2 ≤ n) (α : ℝ) (hα : 1 ≤ α) (τ : TieRule n) :
    (SP α τ).PoA ≤ ENNReal.ofReal (((n : ℝ) - 1) * α + 1) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hR_nonneg : 0 ≤ ((n : ℝ) - 1) * α + 1 := by nlinarith
  unfold Mech.PoA
  refine iSup_le fun m => iSup_le fun t => ?_
  have hbound : ∀ s ∈ (SP α τ).Q m t,
      (SP α τ).C m s t ≤ (((n : ℝ) - 1) * α + 1) * OPT t := by
    intro s hs
    obtain ⟨y, hy_min⟩ := Finite.exists_min (fun y : Fin m → Fin n =>
      MatousekLP.Scheduling.makespan (costMatrix t) y)
    have hOPT_eq : OPT t = MatousekLP.Scheduling.makespan (costMatrix t) y :=
      le_antisymm (ciInf_le (Finite.bddBelow_range _) y) (le_ciInf hy_min)
    rw [hOPT_eq]
    unfold Mech.C MatousekLP.Scheduling.makespan
    apply ciSup_le
    intro i₀
    let σ := (SP α τ).alloc m s
    let Kstar : Fin n → ℝ := fun i => MatousekLP.Scheduling.load (costMatrix t) y i
    have hne_other : Nonempty {i : Fin n // i ≠ i₀} := by
      by_cases h0 : (⟨0, by omega⟩ : Fin n) = i₀
      · refine ⟨⟨⟨1, by omega⟩, ?_⟩⟩; rw [← h0]; simp [Fin.ext_iff]
      · exact ⟨⟨⟨0, by omega⟩, h0⟩⟩
    let x : ℝ := Kstar i₀
    let z : ℝ := ⨆ i : {i : Fin n // i ≠ i₀}, Kstar i.1
    have hx_nn : 0 ≤ x := load_nonneg t y i₀
    have hz_nn : 0 ≤ z := by
      obtain ⟨i₁⟩ := hne_other
      exact le_trans (load_nonneg t y i₁.1)
        (le_ciSup (Finite.bddAbove_range (fun i : {i : Fin n // i ≠ i₀} => Kstar i.1)) i₁)
    have hmax_le : max x z ≤ ⨆ i : Fin n, Kstar i := by
      refine max_le (le_ciSup (Finite.bddAbove_range Kstar) i₀) ?_
      exact ciSup_le fun i => le_ciSup (Finite.bddAbove_range Kstar) i.1
    have hload_split : MatousekLP.Scheduling.load (costMatrix t) σ i₀ ≤
        x + (((n : ℝ) - 1) * α) * z := by
      unfold MatousekLP.Scheduling.load
      have hsplit : ∑ j ∈ Finset.univ.filter (fun j => σ j = i₀), costMatrix t i₀ j =
          ∑ j ∈ (Finset.univ.filter (fun j => σ j = i₀)).filter (fun j => y j = i₀), costMatrix t i₀ j +
          ∑ j ∈ (Finset.univ.filter (fun j => σ j = i₀)).filter (fun j => y j ≠ i₀), costMatrix t i₀ j := by
        rw [Finset.sum_filter_add_sum_filter_not]
      rw [hsplit]
      have hpart1 : ∑ j ∈ (Finset.univ.filter (fun j => σ j = i₀)).filter (fun j => y j = i₀),
          costMatrix t i₀ j ≤ x := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ => (t i₀ j).2)
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact hj.2
      have hpart2 : ∑ j ∈ (Finset.univ.filter (fun j => σ j = i₀)).filter (fun j => y j ≠ i₀),
          costMatrix t i₀ j ≤ (((n : ℝ) - 1) * α) * z := by
        have hterm : ∀ j ∈ (Finset.univ.filter (fun j => σ j = i₀)).filter (fun j => y j ≠ i₀),
            costMatrix t i₀ j ≤ α * costMatrix t (y j) j := by
          intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          have hlem2 := ParetoIneff.lemma_2 hn α hα τ m t s hs j
          have hmin : ((⨅ i, t i j : ℝ≥0) : ℝ) ≤ (t (y j) j : ℝ) := by
            exact_mod_cast ciInf_le (OrderBot.bddBelow _) (y j)
          calc costMatrix t i₀ j = (t (σ j) j : ℝ) := by simp [costMatrix, σ, hj.1]
            _ ≤ α * ((⨅ i, t i j : ℝ≥0) : ℝ) := hlem2
            _ ≤ α * (t (y j) j : ℝ) := mul_le_mul_of_nonneg_left hmin (by linarith)
            _ = α * costMatrix t (y j) j := rfl
        have hsum1 : ∑ j ∈ (Finset.univ.filter (fun j => σ j = i₀)).filter (fun j => y j ≠ i₀),
            costMatrix t i₀ j ≤ α * ∑ j ∈ Finset.univ.filter (fun j => y j ≠ i₀), costMatrix t (y j) j := by
          calc ∑ j ∈ (Finset.univ.filter (fun j => σ j = i₀)).filter (fun j => y j ≠ i₀), costMatrix t i₀ j
              ≤ ∑ j ∈ (Finset.univ.filter (fun j => σ j = i₀)).filter (fun j => y j ≠ i₀),
                  α * costMatrix t (y j) j := Finset.sum_le_sum hterm
            _ = α * ∑ j ∈ (Finset.univ.filter (fun j => σ j = i₀)).filter (fun j => y j ≠ i₀),
                  costMatrix t (y j) j := (Finset.mul_sum _ _ _).symm
            _ ≤ α * ∑ j ∈ Finset.univ.filter (fun j => y j ≠ i₀), costMatrix t (y j) j := by
                refine mul_le_mul_of_nonneg_left ?_ (by linarith)
                refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ => (t (y j) j).2)
                intro j hj
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
                exact hj.2
        have hfiber : ∑ j ∈ Finset.univ.filter (fun j => y j ≠ i₀), costMatrix t (y j) j =
            ∑ i ∈ Finset.univ.erase i₀, Kstar i := by
          rw [← Finset.sum_fiberwise_of_maps_to (g := y) (t := Finset.univ.erase i₀)
            (f := fun j => costMatrix t (y j) j)]
          · refine Finset.sum_congr rfl fun i hi => ?_
            have hne : i ≠ i₀ := Finset.ne_of_mem_erase hi
            unfold Kstar MatousekLP.Scheduling.load
            have hfil : (Finset.univ.filter (fun j => y j ≠ i₀)).filter (fun j => y j = i) =
                Finset.univ.filter (fun j => y j = i) := by
              ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨fun h => h.2, fun h => ⟨by rwa [h], h⟩⟩
            rw [hfil]
            refine Finset.sum_congr rfl fun j hj => ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            rw [hj]
          · intro j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            exact Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩
        have hsum_erase : ∑ i ∈ Finset.univ.erase i₀, Kstar i ≤ ((n : ℝ) - 1) * z := by
          have hcard : ((Finset.univ.erase i₀).card : ℝ) = (n : ℝ) - 1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_fin]
            have : 1 ≤ n := by omega
            simp [Nat.cast_sub this]
          calc ∑ i ∈ Finset.univ.erase i₀, Kstar i
              ≤ ∑ _i ∈ Finset.univ.erase i₀, z := by
                refine Finset.sum_le_sum fun i hi => ?_
                exact le_ciSup (Finite.bddAbove_range (fun i' : {i' : Fin n // i' ≠ i₀} => Kstar i'.1))
                  ⟨i, Finset.ne_of_mem_erase hi⟩
            _ = ((Finset.univ.erase i₀).card : ℝ) * z := by simp
            _ = ((n : ℝ) - 1) * z := by rw [hcard]
        calc ∑ j ∈ (Finset.univ.filter (fun j => σ j = i₀)).filter (fun j => y j ≠ i₀), costMatrix t i₀ j
            ≤ α * ∑ i ∈ Finset.univ.erase i₀, Kstar i := by rwa [← hfiber]
          _ ≤ α * (((n : ℝ) - 1) * z) := mul_le_mul_of_nonneg_left hsum_erase (by linarith)
          _ = (((n : ℝ) - 1) * α) * z := by ring
      linarith
    have hlem4 := ParetoIneff.lemma_4 x z (((n : ℝ) - 1) * α) 1 hx_nn hz_nn (by positivity) zero_lt_one
    simp only [div_one, one_mul] at hlem4
    calc MatousekLP.Scheduling.load (costMatrix t) σ i₀
        ≤ x + (((n : ℝ) - 1) * α) * z := hload_split
      _ ≤ (((n : ℝ) - 1) * α + 1) * max x z := hlem4
      _ ≤ (((n : ℝ) - 1) * α + 1) * (⨆ i : Fin n, Kstar i) :=
          mul_le_mul_of_nonneg_left hmax_le hR_nonneg
  by_cases hOPT0 : OPT t = 0
  · have hsup0 : (⨆ s ∈ (SP α τ).Q m t, ENNReal.ofReal ((SP α τ).C m s t)) = 0 := by
      apply le_antisymm _ bot_le
      refine iSup_le fun s => iSup_le fun hs => ?_
      have hle := hbound s hs
      rw [hOPT0, mul_zero] at hle
      simp [ENNReal.ofReal_eq_zero.mpr hle]
    simp [hsup0, hOPT0]
  · have hOPT_pos : 0 < OPT t := lt_of_le_of_ne (opt_nonneg t) (Ne.symm hOPT0)
    have hOPT_ne0 : ENNReal.ofReal (OPT t) ≠ 0 := (ENNReal.ofReal_pos.mpr hOPT_pos).ne'
    rw [ENNReal.div_le_iff_le_mul (Or.inl hOPT_ne0) (Or.inl ENNReal.ofReal_ne_top)]
    refine iSup_le fun s => iSup_le fun hs => ?_
    rw [← ENNReal.ofReal_mul hR_nonneg]
    exact ENNReal.ofReal_le_ofReal (hbound s hs)
