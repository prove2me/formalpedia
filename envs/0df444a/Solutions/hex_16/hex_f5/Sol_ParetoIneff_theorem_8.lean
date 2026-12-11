-- Prove2me | solution 1 for ParetoIneff.theorem_8
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-11T17:22:03.136807+00:00
-- url     : https://prove2.me/submissions/62b4664c-a6dc-4c02-8e1d-541a89fec7bb

import Mathlib
import Definitions.hex_19.hex_18.Def_ParetoIneff_Mech_HasEquilibria
import Definitions.hex_2f.hex_42.Def_ParetoIneff_Mech_PoS
import Definitions.hex_b9.hex_c2.Def_ParetoIneff_SP
import Theorems.hex_42.hex_7b.Thm_ParetoIneff_lemma_3
import Theorems.hex_00.hex_80.Thm_ParetoIneff_lemma_4
import Theorems.hex_3d.hex_d3.Thm_ParetoIneff_theorem_7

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

theorem solution {n : ℕ} (hn : 2 ≤ n) (α : ℝ) (hα : 1 ≤ α) (τ : TieRule n)
    (hEq : (SP α τ).HasEquilibria) :
    (SP α τ).PoS ≤ ENNReal.ofReal (((n : ℝ) - 1) / α + 1) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  rcases hα.eq_or_lt with rfl | hα_gt
  · have hpos_le_poa : (SP 1 τ).PoS ≤ (SP 1 τ).PoA := by
      unfold Mech.PoS Mech.PoA
      refine iSup_mono fun m => iSup_mono fun t => ?_
      refine ENNReal.div_le_div_right ?_ _
      obtain ⟨s, hs⟩ := hEq m t
      exact le_trans (biInf_le (fun s => ENNReal.ofReal ((SP 1 τ).C m s t)) hs)
        (le_biSup (fun s => ENNReal.ofReal ((SP 1 τ).C m s t)) hs)
    simpa using le_trans hpos_le_poa (ParetoIneff.theorem_7 hn 1 le_rfl τ)
  · have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hα_pos : (0 : ℝ) < α := by linarith
    have hR_nonneg : 0 ≤ ((n : ℝ) - 1) / α + 1 := by positivity
    unfold Mech.PoS
    refine iSup_le fun m => iSup_le fun t => ?_
    have hex : ∃ s ∈ (SP α τ).Q m t, (SP α τ).C m s t ≤ (((n : ℝ) - 1) / α + 1) * OPT t := by
      obtain ⟨y, hy_min⟩ := Finite.exists_min (fun y : Fin m → Fin n =>
        MatousekLP.Scheduling.makespan (costMatrix t) y)
      have hOPT_eq : OPT t = MatousekLP.Scheduling.makespan (costMatrix t) y :=
        le_antisymm (ciInf_le (Finite.bddBelow_range _) y) (le_ciInf hy_min)
      have hfast : ∀ j : Fin m, ∃ i : Fin n, t i j = ⨅ i', t i' j := by
        intro j
        obtain ⟨i, hi⟩ := Finite.exists_min (fun i : Fin n => t i j)
        exact ⟨i, le_antisymm (le_ciInf hi) (ciInf_le (OrderBot.bddBelow _) i)⟩
      choose f_idx hf_idx using hfast
      classical
      let isSmall : Fin m → Prop := fun j => (t (y j) j : ℝ) ≤ α * ((⨅ i, t i j : ℝ≥0) : ℝ)
      let k : Fin m → Fin n := fun j => if isSmall j then y j else f_idx j
      have hk : ∀ j, (t (k j) j : ℝ) ≤ α * ((⨅ i, t i j : ℝ≥0) : ℝ) := by
        intro j
        dsimp only [k]
        split_ifs with hs
        · exact hs
        · rw [hf_idx j]
          have hnn : (0 : ℝ) ≤ ((⨅ i, t i j : ℝ≥0) : ℝ) := (⨅ i, t i j).2
          nlinarith
      obtain ⟨s, hsQ, hs_prop⟩ := ParetoIneff.lemma_3 hn α hα_gt τ m t k hk
      refine ⟨s, hsQ, ?_⟩
      rw [hOPT_eq]
      let σ := (SP α τ).alloc m s
      let Jsmall : Finset (Fin m) := Finset.univ.filter isSmall
      let Jlarge : Finset (Fin m) := Finset.univ.filter (fun j => ¬ isSmall j)
      let K : Fin n → ℝ := fun i => ∑ j ∈ Jsmall.filter (fun j => y j = i), (t i j : ℝ)
      let Lstar : Fin n → ℝ := fun i => ∑ j ∈ Jlarge.filter (fun j => y j = i), (t i j : ℝ)
      let L : Fin n → ℝ := fun i => ∑ j ∈ Jlarge.filter (fun j => σ j = i), (t i j : ℝ)
      have hK_nn : ∀ i, 0 ≤ K i := fun i => Finset.sum_nonneg (fun j _ => (t i j).2)
      have hLstar_nn : ∀ i, 0 ≤ Lstar i := fun i => Finset.sum_nonneg (fun j _ => (t i j).2)
      have hL_nn : ∀ i, 0 ≤ L i := fun i => Finset.sum_nonneg (fun j _ => (t i j).2)
      have hload_y : ∀ i, MatousekLP.Scheduling.load (costMatrix t) y i = K i + Lstar i := by
        intro i
        unfold MatousekLP.Scheduling.load K Lstar
        simp only [costMatrix, Jsmall, Jlarge]
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter (fun j => y j = i)) isSmall]
        congr 1 <;> (apply Finset.sum_congr _ (fun _ _ => rfl); ext j; simp [and_comm])
      have hload_σ : ∀ i, MatousekLP.Scheduling.load (costMatrix t) σ i ≤ K i + L i := by
        intro i
        unfold MatousekLP.Scheduling.load K L
        simp only [costMatrix, Jsmall, Jlarge]
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter (fun j => σ j = i)) isSmall]
        have h1 : ∑ j ∈ (Finset.univ.filter (fun j => σ j = i)).filter isSmall, (t i j : ℝ) ≤
            ∑ j ∈ (Finset.univ.filter isSmall).filter (fun j => y j = i), (t i j : ℝ) := by
          have hsub : ∑ j ∈ (Finset.univ.filter (fun j => σ j = i)).filter isSmall, (t i j : ℝ) =
              ∑ j ∈ ((Finset.univ.filter (fun j => σ j = i)).filter isSmall).filter (fun j => y j = i),
                (t i j : ℝ) := by
            rw [← Finset.sum_filter_add_sum_filter_not _ (fun j => y j = i)]
            have hzero : ∑ j ∈ ((Finset.univ.filter (fun j => σ j = i)).filter isSmall).filter
                (fun j => y j ≠ i), (t i j : ℝ) = 0 := by
              refine Finset.sum_eq_zero fun j hj => ?_
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
              have hkj : k j = y j := if_pos hj.1.2
              have hne : σ j ≠ k j := by rw [hj.1.1, hkj]; exact Ne.symm hj.2
              have hnot : ¬ ((0 < ⨅ i', t i' j) ∨ (∀ i', t i' j = 0 → i' = k j)) :=
                fun h => hne ((hs_prop j).2 h)
              have hinf0 : (⨅ i', t i' j) = 0 :=
                le_antisymm (not_lt.mp (fun hp => hnot (Or.inl hp))) bot_le
              have ht0 : t (k j) j = 0 := by
                have hle := hk j
                rw [hinf0] at hle
                simp only [NNReal.coe_zero, mul_zero] at hle
                exact NNReal.coe_eq_zero.mp (le_antisymm hle (t (k j) j).2)
              have hts0 : t i j = 0 := by
                rw [← hj.1.1]
                exact (hs_prop j).1.trans ht0
              simp [hts0]
            linarith
          rw [hsub]
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ => (t i j).2)
          intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          exact ⟨hj.1.2, hj.2⟩
        have h2 : ∑ j ∈ (Finset.univ.filter (fun j => σ j = i)).filter (fun j => ¬ isSmall j), (t i j : ℝ) =
            ∑ j ∈ (Finset.univ.filter (fun j => ¬ isSmall j)).filter (fun j => σ j = i), (t i j : ℝ) := by
          apply Finset.sum_congr _ (fun _ _ => rfl)
          ext j; simp [and_comm]
        linarith
      obtain ⟨i₀, hi₀_max⟩ := Finite.exists_max K
      let x : ℝ := K i₀ + Lstar i₀
      let w : ℝ := ∑ i ∈ Finset.univ.erase i₀, Lstar i
      have hx_nn : 0 ≤ x := add_nonneg (hK_nn i₀) (hLstar_nn i₀)
      have hw_nn : 0 ≤ w := Finset.sum_nonneg (fun i _ => hLstar_nn i)
      have hopt_ge_x : x ≤ MatousekLP.Scheduling.makespan (costMatrix t) y := by
        change K i₀ + Lstar i₀ ≤ MatousekLP.Scheduling.makespan (costMatrix t) y
        rw [← hload_y i₀]
        exact le_ciSup (Finite.bddAbove_range _) i₀
      have hopt_ge_w : (1 / ((n : ℝ) - 1)) * w ≤ MatousekLP.Scheduling.makespan (costMatrix t) y := by
        rw [one_div, inv_mul_le_iff₀ hn1_pos]
        have hcard : ((Finset.univ.erase i₀).card : ℝ) = (n : ℝ) - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_fin]
          have : 1 ≤ n := by omega
          simp [Nat.cast_sub this]
        calc w = ∑ i ∈ Finset.univ.erase i₀, Lstar i := rfl
          _ ≤ ∑ i ∈ Finset.univ.erase i₀, MatousekLP.Scheduling.makespan (costMatrix t) y := by
              refine Finset.sum_le_sum fun i _ => ?_
              calc Lstar i ≤ K i + Lstar i := le_add_of_nonneg_left (hK_nn i)
                _ = MatousekLP.Scheduling.load (costMatrix t) y i := (hload_y i).symm
                _ ≤ MatousekLP.Scheduling.makespan (costMatrix t) y :=
                    le_ciSup (Finite.bddAbove_range _) i
          _ = ((Finset.univ.erase i₀).card : ℝ) * MatousekLP.Scheduling.makespan (costMatrix t) y := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ = ((n : ℝ) - 1) * MatousekLP.Scheduling.makespan (costMatrix t) y := by
              rw [hcard]
      have hsum_L : ∑ i : Fin n, L i ≤ (1 / α) * (Lstar i₀ + w) := by
        have hL_tot : ∑ i : Fin n, L i = ∑ j ∈ Jlarge, (t (σ j) j : ℝ) := by
          symm
          rw [← Finset.sum_fiberwise_of_maps_to (g := σ) (t := Finset.univ)
            (f := fun j => (t (σ j) j : ℝ)) (fun _ _ => Finset.mem_univ _)]
          refine Finset.sum_congr rfl fun i _ => ?_
          unfold L
          refine Finset.sum_congr rfl fun j hj => ?_
          simp only [Finset.mem_filter] at hj
          rw [hj.2]
        have hLstar_tot : Lstar i₀ + w = ∑ j ∈ Jlarge, (t (y j) j : ℝ) := by
          have hadd : Lstar i₀ + w = ∑ i : Fin n, Lstar i :=
            Finset.add_sum_erase Finset.univ Lstar (Finset.mem_univ i₀)
          rw [hadd]
          symm
          rw [← Finset.sum_fiberwise_of_maps_to (g := y) (t := Finset.univ)
            (f := fun j => (t (y j) j : ℝ)) (fun _ _ => Finset.mem_univ _)]
          refine Finset.sum_congr rfl fun i _ => ?_
          unfold Lstar
          refine Finset.sum_congr rfl fun j hj => ?_
          simp only [Finset.mem_filter] at hj
          rw [hj.2]
        rw [hL_tot, hLstar_tot, Finset.mul_sum]
        refine Finset.sum_le_sum fun j hj => ?_
        have hnotSmall : ¬ isSmall j := (Finset.mem_filter.mp hj).2
        have hgt : α * ((⨅ i, t i j : ℝ≥0) : ℝ) < (t (y j) j : ℝ) := not_le.mp hnotSmall
        have hkj : k j = f_idx j := if_neg hnotSmall
        have hts : t (σ j) j = ⨅ i, t i j := by
          rw [(hs_prop j).1, hkj, hf_idx j]
        rw [hts, one_div, inv_mul_eq_div, le_div_iff₀' hα_pos]
        exact hgt.le
      unfold Mech.C MatousekLP.Scheduling.makespan
      apply ciSup_le
      intro i
      have hLi_le : L i ≤ ∑ i' : Fin n, L i' :=
        Finset.single_le_sum (fun i' _ => hL_nn i') (Finset.mem_univ i)
      have h1a_le : 1 / α ≤ 1 := by rw [div_le_one hα_pos]; exact hα_gt.le
      have hstep : MatousekLP.Scheduling.load (costMatrix t) σ i ≤ x + (1 / α) * w := by
        have hKi : K i ≤ K i₀ := hi₀_max i
        have hLstar0 : (1 / α) * Lstar i₀ ≤ Lstar i₀ := by
          calc (1 / α) * Lstar i₀ ≤ 1 * Lstar i₀ := mul_le_mul_of_nonneg_right h1a_le (hLstar_nn i₀)
            _ = Lstar i₀ := one_mul _
        calc MatousekLP.Scheduling.load (costMatrix t) σ i
            ≤ K i + L i := hload_σ i
          _ ≤ K i₀ + ∑ i' : Fin n, L i' := add_le_add hKi hLi_le
          _ ≤ K i₀ + (1 / α) * (Lstar i₀ + w) := add_le_add le_rfl hsum_L
          _ = K i₀ + (1 / α) * Lstar i₀ + (1 / α) * w := by ring
          _ ≤ K i₀ + Lstar i₀ + (1 / α) * w := by linarith
          _ = x + (1 / α) * w := rfl
      have hlem4 := ParetoIneff.lemma_4 x w (1 / α) (1 / ((n : ℝ) - 1)) hx_nn hw_nn
        (by positivity) (by positivity)
      have hcoeff : (1 / α) / (1 / ((n : ℝ) - 1)) + 1 = ((n : ℝ) - 1) / α + 1 := by
        field_simp
      rw [hcoeff] at hlem4
      calc MatousekLP.Scheduling.load (costMatrix t) σ i
          ≤ x + (1 / α) * w := hstep
        _ ≤ (((n : ℝ) - 1) / α + 1) * max x ((1 / ((n : ℝ) - 1)) * w) := hlem4
        _ ≤ (((n : ℝ) - 1) / α + 1) * MatousekLP.Scheduling.makespan (costMatrix t) y :=
            mul_le_mul_of_nonneg_left (max_le hopt_ge_x hopt_ge_w) hR_nonneg
    obtain ⟨s, hsQ, hs_le⟩ := hex
    by_cases hOPT0 : OPT t = 0
    · have hC0 : (SP α τ).C m s t = 0 := by
        rw [hOPT0, mul_zero] at hs_le
        exact le_antisymm hs_le (makespan_nonneg t _)
      have hinf0 : (⨅ s' ∈ (SP α τ).Q m t, ENNReal.ofReal ((SP α τ).C m s' t)) = 0 := by
        apply le_antisymm _ bot_le
        calc (⨅ s' ∈ (SP α τ).Q m t, ENNReal.ofReal ((SP α τ).C m s' t))
            ≤ ENNReal.ofReal ((SP α τ).C m s t) :=
              biInf_le (fun s' => ENNReal.ofReal ((SP α τ).C m s' t)) hsQ
          _ = 0 := by simp [hC0]
      simp [hinf0, hOPT0]
    · have hOPT_pos : 0 < OPT t := lt_of_le_of_ne (opt_nonneg t) (Ne.symm hOPT0)
      have hOPT_ne0 : ENNReal.ofReal (OPT t) ≠ 0 := (ENNReal.ofReal_pos.mpr hOPT_pos).ne'
      rw [ENNReal.div_le_iff_le_mul (Or.inl hOPT_ne0) (Or.inl ENNReal.ofReal_ne_top)]
      calc (⨅ s' ∈ (SP α τ).Q m t, ENNReal.ofReal ((SP α τ).C m s' t))
          ≤ ENNReal.ofReal ((SP α τ).C m s t) :=
            biInf_le (fun s' => ENNReal.ofReal ((SP α τ).C m s' t)) hsQ
        _ ≤ ENNReal.ofReal ((((n : ℝ) - 1) / α + 1) * OPT t) := ENNReal.ofReal_le_ofReal hs_le
        _ = ENNReal.ofReal (((n : ℝ) - 1) / α + 1) * ENNReal.ofReal (OPT t) :=
            ENNReal.ofReal_mul hR_nonneg
