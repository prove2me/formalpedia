-- Prove2me | solution 1 for ParetoIneff.no_dummy_allocation
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-11T17:20:21.261004+00:00
-- url     : https://prove2.me/submissions/0eb2441d-a3fb-4dc9-b009-052bc69b05f7

import Mathlib
import Definitions.hex_19.hex_18.Def_ParetoIneff_Mech_HasEquilibria
import Definitions.hex_65.hex_ad.Def_ParetoIneff_Mech_PoA
import Definitions.hex_c9.hex_c6.Def_ParetoIneff_Mech_IsComponents
import Definitions.hex_67.hex_ba.Def_ParetoIneff_SingleTaskMech_IsEq
import Definitions.hex_4e.hex_19.Def_ParetoIneff_IsDummyList
import Definitions.hex_71.hex_82.Def_ParetoIneff_IsCanonical
import Theorems.hex_7a.hex_f4.Thm_ParetoIneff_footnote_10

open NNReal ENNReal ParetoIneff

theorem solution {n : ℕ} (α : ℝ) (hα : 1 < α) (M : Mech n)
    (hM : M.HasEquilibria) (hPoA : M.PoA < ENNReal.ofReal (((n : ℝ) - 1) * α + 1))
    (m : ℕ) (A : Fin m → SingleTaskMech n) (hA : M.IsComponents m A)
    (d : Fin (n - 2) → ℝ≥0) (hd : IsDummyList α d)
    (j : Fin m) (v : Fin n → ℝ≥0) (fast slow : Fin n) (hv : IsCanonical α d v fast slow)
    (s : Fin n → ℝ≥0) (hs : (A j).IsEq v s) :
    (A j).alloc s = fast ∨ (A j).alloc s = slow := by
  by_contra hcontra
  push Not at hcontra
  rcases hcontra with ⟨hne_fast, hne_slow⟩
  have hn2 : 2 ≤ n := by
    have hcard := Fintype.card_fin n
    have htwo : 2 ≤ Fintype.card (Fin n) :=
      Fintype.one_lt_card_iff.mpr ⟨fast, slow, hv.1⟩
    omega
  have : Nonempty (Fin n) := ⟨fast⟩
  rcases hv with ⟨hfs, hv_fast, hv_slow, e, he⟩
  let w : Fin n := (A j).alloc s
  let k : Fin (n - 2) := e.symm ⟨w, hne_fast, hne_slow⟩
  have hvw_eq : v w = d k := by
    have h1 : (e k : Fin n) = w := by simp [k]
    rw [← h1]
    exact he k
  have hvw_gt : (((n : ℝ) - 1) * α + 1) < (v w : ℝ) := by
    have hd_gt := hd.2 k
    have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      linarith
    have hbound_pos : (0 : ℝ) < ((n : ℝ) - 1) * α + 1 := by nlinarith
    have hmul : ((n : ℝ) - 1) * α + 1 < (((n : ℝ) - 1) * α + 1) * α := by nlinarith
    rw [hvw_eq]
    linarith
  let t : Fin n → Fin m → ℝ≥0 := fun i j' => if j' = j then v i else 0
  obtain ⟨s₀, hs₀⟩ := hM m t
  have hs₀_comp := (ParetoIneff.footnote_10 M m A hA t s₀).mp hs₀
  let s' : Fin n → Fin m → ℝ≥0 := fun i j' => if j' = j then s i else s₀ i j'
  have hs'_Q : s' ∈ M.Q m t := by
    change M.IsEq m t s'
    rw [ParetoIneff.footnote_10 M m A hA t s']
    intro j'
    by_cases hj' : j' = j
    · subst hj'
      have hct : col t j' = v := by ext i; simp [col, t]
      have hcs : col s' j' = s := by ext i; simp [col, s']
      rw [hct, hcs]
      exact hs
    · have hcs : col s' j' = col s₀ j' := by ext i; simp [col, s', hj']
      rw [hcs]
      exact hs₀_comp j'
  have hOPT_le : OPT t ≤ 1 := by
    unfold OPT
    refine le_trans (ciInf_le (Finite.bddBelow_range _) (fun _ => fast)) ?_
    unfold MatousekLP.Scheduling.makespan
    apply ciSup_le
    intro i
    unfold MatousekLP.Scheduling.load
    by_cases hi : i = fast
    · rw [hi]
      have hsub : ∑ j' ∈ Finset.univ.filter (fun _ : Fin m => fast = fast), costMatrix t fast j' =
          (v fast : ℝ) := by
        simp only [costMatrix, t, Finset.filter_true]
        rw [Finset.sum_eq_single j]
        · simp
        · intro j' _ hj'; simp [hj']
        · intro h; exact absurd (Finset.mem_univ j) h
      rw [hsub, hv_fast]
      simp
    · have hfil : Finset.univ.filter (fun _ : Fin m => fast = i) = ∅ := by
        ext j'; simp [Ne.symm hi]
      rw [hfil]
      simp
  have hC_ge : (v w : ℝ) ≤ M.C m s' t := by
    unfold Mech.C MatousekLP.Scheduling.makespan
    refine le_trans ?_ (le_ciSup (Finite.bddAbove_range _) w)
    unfold MatousekLP.Scheduling.load
    have hj_mem : j ∈ Finset.univ.filter (fun j' => M.alloc m s' j' = w) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [(hA s').1 j]
      have hcs : col s' j = s := by ext i; simp [col, s']
      rw [hcs]
    have hle := Finset.single_le_sum (f := fun j' => costMatrix t w j')
      (fun j' _ => (t w j').2) hj_mem
    simpa [costMatrix, t] using hle
  have hC_pos : 0 < M.C m s' t := by
    have : (0 : ℝ) < ((n : ℝ) - 1) * α + 1 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      nlinarith
    linarith
  have hratio_ge : ENNReal.ofReal (M.C m s' t) ≤
      (⨆ s'' ∈ M.Q m t, ENNReal.ofReal (M.C m s'' t)) / ENNReal.ofReal (OPT t) := by
    have hOPT_le1 : ENNReal.ofReal (OPT t) ≤ 1 := by
      simpa using ENNReal.ofReal_le_ofReal hOPT_le
    have hnum_le : ENNReal.ofReal (M.C m s' t) ≤
        ⨆ s'' ∈ M.Q m t, ENNReal.ofReal (M.C m s'' t) :=
      le_biSup (fun s'' => ENNReal.ofReal (M.C m s'' t)) hs'_Q
    calc ENNReal.ofReal (M.C m s' t)
        = ENNReal.ofReal (M.C m s' t) / 1 := (div_one _).symm
      _ ≤ ENNReal.ofReal (M.C m s' t) / ENNReal.ofReal (OPT t) :=
          ENNReal.div_le_div_left hOPT_le1 _
      _ ≤ (⨆ s'' ∈ M.Q m t, ENNReal.ofReal (M.C m s'' t)) / ENNReal.ofReal (OPT t) :=
          ENNReal.div_le_div_right hnum_le _
  have hPoA_ge : ENNReal.ofReal (((n : ℝ) - 1) * α + 1) < M.PoA := by
    have hlt : ENNReal.ofReal (((n : ℝ) - 1) * α + 1) < ENNReal.ofReal (M.C m s' t) :=
      (ENNReal.ofReal_lt_ofReal_iff hC_pos).mpr (lt_of_lt_of_le hvw_gt hC_ge)
    refine lt_of_lt_of_le hlt (le_trans hratio_ge ?_)
    unfold Mech.PoA
    exact le_trans (le_iSup (fun t' => (⨆ s'' ∈ M.Q m t', ENNReal.ofReal (M.C m s'' t')) /
      ENNReal.ofReal (OPT t')) t) (le_iSup (fun m' => ⨆ t', (⨆ s'' ∈ M.Q m' t',
      ENNReal.ofReal (M.C m' s'' t')) / ENNReal.ofReal (OPT t')) m)
  exact not_lt_of_gt hPoA hPoA_ge
