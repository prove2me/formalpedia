-- Prove2me | solution 1 for ParetoIneff.claim_5
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-11T17:22:27.58682+00:00
-- url     : https://prove2.me/submissions/77c86d2e-6238-47de-a296-c9c99bbab5a6

import Mathlib
import Definitions.hex_19.hex_18.Def_ParetoIneff_Mech_HasEquilibria
import Definitions.hex_65.hex_ad.Def_ParetoIneff_Mech_PoA
import Definitions.hex_c9.hex_c6.Def_ParetoIneff_Mech_IsComponents
import Definitions.hex_a2.hex_2c.Def_ParetoIneff_SingleTaskMech_IsAnonymous
import Definitions.hex_4e.hex_19.Def_ParetoIneff_IsDummyList
import Definitions.hex_8c.hex_38.Def_ParetoIneff_IsWellBehaved
import Theorems.hex_7a.hex_f4.Thm_ParetoIneff_footnote_10
import Theorems.hex_36.hex_44.Thm_ParetoIneff_no_dummy_allocation
import Theorems.hex_d1.hex_16.Thm_ParetoIneff_claim_4

open NNReal ENNReal ParetoIneff

private noncomputable def mkCanonical {n : ℕ} (α : ℝ) (d : Fin (n - 2) → ℝ≥0)
    (fast slow : Fin n) (hfs : fast ≠ slow) :
    {v : Fin n → ℝ≥0 // IsCanonical α d v fast slow} := by
  classical
  have hcard : Fintype.card {i : Fin n // i ≠ fast ∧ i ≠ slow} = n - 2 := by
    have hset : ({i : Fin n // i ≠ fast ∧ i ≠ slow} : Type) ≃
        ((Finset.univ.erase fast).erase slow : Finset (Fin n)) :=
      { toFun := fun ⟨i, h1, h2⟩ => ⟨i, Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, Finset.mem_univ i⟩⟩⟩
        invFun := fun ⟨i, hi⟩ =>
          ⟨i, (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1, (Finset.mem_erase.mp hi).1⟩
        left_inv := fun ⟨_, _, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
    rw [Fintype.card_congr hset, Fintype.card_coe]
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hfs.symm, Finset.mem_univ slow⟩)]
    rw [Finset.card_erase_of_mem (Finset.mem_univ fast), Finset.card_fin]
    omega
  let e : Fin (n - 2) ≃ {i : Fin n // i ≠ fast ∧ i ≠ slow} :=
    (Fintype.equivFinOfCardEq hcard).symm
  let v : Fin n → ℝ≥0 := fun i =>
    if h1 : i = fast then 1
    else if h2 : i = slow then α.toNNReal
    else d (e.symm ⟨i, h1, h2⟩)
  refine ⟨v, hfs, ?_, ?_, e, ?_⟩
  · simp [v]
  · simp [v, hfs.symm]
  · intro k
    have h1 : (e k).1 ≠ fast := (e k).2.1
    have h2 : (e k).1 ≠ slow := (e k).2.2
    simp [v, h1, h2]

theorem solution {n : ℕ} (α : ℝ) (hα : 1 < α) (M : Mech n) (hM : M.HasEquilibria)
    (hPoA : M.PoA < ENNReal.ofReal (((n : ℝ) - 1) * α + 1))
    (m : ℕ) (hm : max 2 (2 * n - 3) ≤ m) (A : Fin m → SingleTaskMech n)
    (hA : M.IsComponents m A) (hanon : ∀ j : Fin m, (A j).IsAnonymous)
    (d : Fin (n - 2) → ℝ≥0) (hd : IsDummyList α d) :
    ∃ S : Finset (Fin m), n - 1 ≤ S.card ∧ ∀ j ∈ S, IsWellBehaved α d (A j) := by
  classical
  by_cases hn2 : n < 2
  · refine ⟨∅, by omega, fun j hj => by simp at hj⟩
  push Not at hn2
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let Sgood : Finset (Fin m) := Finset.univ.filter (fun j => IsWellBehaved α d (A j))
  by_cases hcard : n - 1 ≤ Sgood.card
  · exact ⟨Sgood, hcard, fun j hj => (Finset.mem_filter.mp hj).2⟩
  exfalso
  have hSgood_lt : Sgood.card < n - 1 := not_le.mp hcard
  let Sbad : Finset (Fin m) := Finset.univ \ Sgood
  have hSbad_card : Sbad.card = m - Sgood.card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_fin]
  have hn_le_m : n ≤ m := by omega
  have hSbad_ge : n - 1 ≤ Sbad.card := by omega
  obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq hSbad_ge
  have hcompl_ne : (Finset.univ \ T).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff, Finset.inter_univ, Finset.card_fin, hT_card]
    omega
  obtain ⟨j_last, hj_last_mem⟩ := hcompl_ne
  have hj_last_not : j_last ∉ T := (Finset.mem_sdiff.mp hj_last_mem).2
  let eT : Fin (n - 1) ≃ T := (Fintype.equivFinOfCardEq (by simp [hT_card])).symm
  let last : Fin n := ⟨n - 1, by omega⟩
  let fastOf : Fin (n - 1) → Fin n := fun k => ⟨k.1, by omega⟩
  have hfast_ne_last : ∀ k : Fin (n - 1), fastOf k ≠ last := by
    intro k h
    have := congrArg (Fin.val : Fin n → ℕ) h
    simp only [fastOf, last] at this
    omega
  have hfast_inj : Function.Injective fastOf := by
    intro k₁ k₂ h
    exact Fin.ext (congrArg (Fin.val : Fin n → ℕ) h)
  let vOf : (k : Fin (n - 1)) → {v : Fin n → ℝ≥0 // IsCanonical α d v (fastOf k) last} :=
    fun k => mkCanonical α d (fastOf k) last (hfast_ne_last k)
  let Mbig : ℝ≥0 := (((n : ℝ) - 1) * α + 2).toNNReal
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    linarith
  have hMbig_val : (Mbig : ℝ) = ((n : ℝ) - 1) * α + 2 :=
    Real.coe_toNNReal _ (by nlinarith)
  let t : Fin n → Fin m → ℝ≥0 := fun i j =>
    if hj : j ∈ T then (vOf (eT.symm ⟨j, hj⟩)).1 i
    else if j = j_last then (if i = last then 1 else Mbig)
    else 0
  have hOPT_le : OPT t ≤ 1 := by
    let y : Fin m → Fin n := fun j =>
      if hj : j ∈ T then fastOf (eT.symm ⟨j, hj⟩)
      else last
    unfold OPT
    refine le_trans (ciInf_le (Finite.bddBelow_range _) y) ?_
    unfold MatousekLP.Scheduling.makespan
    apply ciSup_le
    intro i
    unfold MatousekLP.Scheduling.load
    by_cases hi : i = last
    · subst hi
      have hsum : ∑ j ∈ Finset.univ.filter (fun j => y j = last), costMatrix t last j = 1 := by
        rw [Finset.sum_eq_single j_last]
        · simp [costMatrix, t, hj_last_not]
        · intro j hj hne
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          by_cases hjT : j ∈ T
          · simp only [y, dif_pos hjT] at hj
            exact absurd hj (hfast_ne_last _)
          · simp [costMatrix, t, hjT, hne]
        · intro hnot
          exfalso
          apply hnot
          simp [y, hj_last_not]
      rw [hsum]
    · have hi_lt : i.1 < n - 1 := by
        have hlt := i.2
        have hne : i.1 ≠ n - 1 := fun h => hi (Fin.ext h)
        omega
      let k₀ : Fin (n - 1) := ⟨i.1, hi_lt⟩
      have hfast_k₀ : fastOf k₀ = i := Fin.ext rfl
      let j₀ : Fin m := (eT k₀).1
      have hj₀_T : j₀ ∈ T := (eT k₀).2
      have hsum : ∑ j ∈ Finset.univ.filter (fun j => y j = i), costMatrix t i j = 1 := by
        rw [Finset.sum_eq_single j₀]
        · simp only [costMatrix, t, dif_pos hj₀_T]
          have hsymm : eT.symm ⟨j₀, hj₀_T⟩ = k₀ := eT.symm_apply_apply k₀
          rw [hsymm, ← hfast_k₀]
          have hvf := (vOf k₀).2.2.1
          simp [hvf]
        · intro j hj hne
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          by_cases hjT : j ∈ T
          · simp only [y, dif_pos hjT] at hj
            rw [← hfast_k₀] at hj
            have hk_eq := hfast_inj hj
            have hjj₀ : (⟨j, hjT⟩ : T) = eT k₀ := by
              rw [← hk_eq, Equiv.apply_symm_apply]
            exact absurd (congrArg Subtype.val hjj₀) hne
          · simp only [y, dif_neg hjT] at hj
            exact absurd hj.symm hi
        · intro hnot
          exfalso
          apply hnot
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, y, dif_pos hj₀_T]
          have hsymm : eT.symm ⟨j₀, hj₀_T⟩ = k₀ := eT.symm_apply_apply k₀
          rw [hsymm, hfast_k₀]
      rw [hsum]
  obtain ⟨s₀, hs₀⟩ := hM m t
  have hs₀_comp := (ParetoIneff.footnote_10 M m A hA t s₀).mp hs₀
  have hlast_win : (A j_last).alloc (col s₀ j_last) = last := by
    by_contra hne
    have hC_ge : (Mbig : ℝ) ≤ M.C m s₀ t := by
      unfold Mech.C MatousekLP.Scheduling.makespan
      let w := (A j_last).alloc (col s₀ j_last)
      have hw_ne : w ≠ last := hne
      refine le_trans ?_ (le_ciSup (Finite.bddAbove_range _) w)
      unfold MatousekLP.Scheduling.load
      have hj_mem : j_last ∈ Finset.univ.filter (fun j => M.alloc m s₀ j = w) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact (hA s₀).1 j_last
      have hle := Finset.single_le_sum (f := fun j => costMatrix t w j)
        (fun j _ => (t w j).2) hj_mem
      simpa [costMatrix, t, hj_last_not, hw_ne] using hle
    have hC_pos : 0 < M.C m s₀ t := by nlinarith
    have hOPT_le1 : ENNReal.ofReal (OPT t) ≤ 1 := by
      simpa using ENNReal.ofReal_le_ofReal hOPT_le
    have hPoA_ge : ENNReal.ofReal (((n : ℝ) - 1) * α + 1) < M.PoA := by
      have hlt : ENNReal.ofReal (((n : ℝ) - 1) * α + 1) < ENNReal.ofReal (M.C m s₀ t) :=
        (ENNReal.ofReal_lt_ofReal_iff hC_pos).mpr (by linarith)
      refine lt_of_lt_of_le hlt ?_
      have hnum : ENNReal.ofReal (M.C m s₀ t) ≤ ⨆ s'' ∈ M.Q m t, ENNReal.ofReal (M.C m s'' t) :=
        le_biSup (fun s'' => ENNReal.ofReal (M.C m s'' t)) hs₀
      have hdiv : ENNReal.ofReal (M.C m s₀ t) ≤
          (⨆ s'' ∈ M.Q m t, ENNReal.ofReal (M.C m s'' t)) / ENNReal.ofReal (OPT t) := by
        calc ENNReal.ofReal (M.C m s₀ t)
            = ENNReal.ofReal (M.C m s₀ t) / 1 := (div_one _).symm
          _ ≤ ENNReal.ofReal (M.C m s₀ t) / ENNReal.ofReal (OPT t) :=
              ENNReal.div_le_div_left hOPT_le1 _
          _ ≤ (⨆ s'' ∈ M.Q m t, ENNReal.ofReal (M.C m s'' t)) / ENNReal.ofReal (OPT t) :=
              ENNReal.div_le_div_right hnum _
      refine le_trans hdiv ?_
      unfold Mech.PoA
      exact le_trans (le_iSup (fun t' => (⨆ s'' ∈ M.Q m t', ENNReal.ofReal (M.C m s'' t')) /
        ENNReal.ofReal (OPT t')) t) (le_iSup (fun m' => ⨆ t', (⨆ s'' ∈ M.Q m' t',
        ENNReal.ofReal (M.C m' s'' t')) / ENNReal.ofReal (OPT t')) m)
    exact not_lt_of_gt hPoA hPoA_ge
  have hbad_eq : ∀ j : T, ∃ sj : Fin n → ℝ≥0,
      (A j.1).IsEq (col t j.1) sj ∧ (A j.1).alloc sj = last := by
    intro j
    have hj_not_good : j.1 ∉ Sgood := (Finset.mem_sdiff.mp (hT_sub j.2)).2
    have hj_bad : ¬ IsWellBehaved α d (A j.1) := by
      intro hwb
      exact hj_not_good (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwb⟩)
    have hcol : col t j.1 = (vOf (eT.symm j)).1 := by
      ext i
      simp only [col, t, dif_pos j.2]
    have hcan : IsCanonical α d (col t j.1) (fastOf (eT.symm j)) last := by
      rw [hcol]
      exact (vOf (eT.symm j)).2
    have hnot_all : ¬ ∀ sj : Fin n → ℝ≥0, (A j.1).IsEq (col t j.1) sj →
        (A j.1).alloc sj = fastOf (eT.symm j) := by
      intro hall
      exact hj_bad (ParetoIneff.claim_4 α hα M hM hPoA m A hA d hd j.1 (hanon j.1)
        ⟨col t j.1, fastOf (eT.symm j), last, hcan, hall⟩)
    push Not at hnot_all
    obtain ⟨sj, hsj_eq, hsj_ne⟩ := hnot_all
    have hor := ParetoIneff.no_dummy_allocation α hα M hM hPoA m A hA d hd j.1
      (col t j.1) (fastOf (eT.symm j)) last hcan sj hsj_eq
    exact ⟨sj, hsj_eq, hor.resolve_left hsj_ne⟩
  choose sj hsj_eq hsj_alloc using hbad_eq
  let s : Fin n → Fin m → ℝ≥0 := fun i j =>
    if hj : j ∈ T then sj ⟨j, hj⟩ i else s₀ i j
  have hs_Q : s ∈ M.Q m t := by
    change M.IsEq m t s
    rw [ParetoIneff.footnote_10 M m A hA t s]
    intro j
    by_cases hj : j ∈ T
    · have hcs : col s j = sj ⟨j, hj⟩ := by ext i; simp [col, s, hj]
      rw [hcs]
      exact hsj_eq ⟨j, hj⟩
    · have hcs : col s j = col s₀ j := by ext i; simp [col, s, hj]
      rw [hcs]
      exact hs₀_comp j
  have hC_ge : ((n : ℝ) - 1) * α + 1 ≤ M.C m s t := by
    unfold Mech.C MatousekLP.Scheduling.makespan
    refine le_trans ?_ (le_ciSup (Finite.bddAbove_range _) last)
    unfold MatousekLP.Scheduling.load
    have hsub : insert j_last T ⊆ Finset.univ.filter (fun j => M.alloc m s j = last) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [(hA s).1 j]
      rcases Finset.mem_insert.mp hj with hjeq | hjT
      · rw [hjeq]
        have hcs : col s j_last = col s₀ j_last := by ext i; simp [col, s, hj_last_not]
        rw [hcs]
        exact hlast_win
      · have hcs : col s j = sj ⟨j, hjT⟩ := by ext i; simp [col, s, hjT]
        rw [hcs]
        exact hsj_alloc ⟨j, hjT⟩
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => (t last j).2)
    rw [Finset.sum_insert hj_last_not] at hle
    have hj_last_val : costMatrix t last j_last = 1 := by
      simp [costMatrix, t, hj_last_not]
    have hT_sum : ∑ j ∈ T, costMatrix t last j = ((n : ℝ) - 1) * α := by
      have hterm : ∀ j ∈ T, costMatrix t last j = α := by
        intro j hj
        simp only [costMatrix, t, dif_pos hj]
        have hvs := (vOf (eT.symm ⟨j, hj⟩)).2.2.2.1
        rw [hvs, Real.coe_toNNReal α (by linarith)]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, hT_card]
      have : 1 ≤ n := by omega
      simp [Nat.cast_sub this]
    change costMatrix t last j_last + ∑ j ∈ T, costMatrix t last j ≤
      ∑ j ∈ Finset.univ.filter (fun j => M.alloc m s j = last), costMatrix t last j at hle
    rw [hj_last_val, hT_sum] at hle
    linarith
  have hOPT_le1 : ENNReal.ofReal (OPT t) ≤ 1 := by
    simpa using ENNReal.ofReal_le_ofReal hOPT_le
  have hPoA_ge : ENNReal.ofReal (((n : ℝ) - 1) * α + 1) ≤ M.PoA := by
    have hnum : ENNReal.ofReal (((n : ℝ) - 1) * α + 1) ≤
        ⨆ s'' ∈ M.Q m t, ENNReal.ofReal (M.C m s'' t) :=
      le_trans (ENNReal.ofReal_le_ofReal hC_ge)
        (le_biSup (fun s'' => ENNReal.ofReal (M.C m s'' t)) hs_Q)
    have hdiv : ENNReal.ofReal (((n : ℝ) - 1) * α + 1) ≤
        (⨆ s'' ∈ M.Q m t, ENNReal.ofReal (M.C m s'' t)) / ENNReal.ofReal (OPT t) := by
      calc ENNReal.ofReal (((n : ℝ) - 1) * α + 1)
          = ENNReal.ofReal (((n : ℝ) - 1) * α + 1) / 1 := (div_one _).symm
        _ ≤ ENNReal.ofReal (((n : ℝ) - 1) * α + 1) / ENNReal.ofReal (OPT t) :=
            ENNReal.div_le_div_left hOPT_le1 _
        _ ≤ (⨆ s'' ∈ M.Q m t, ENNReal.ofReal (M.C m s'' t)) / ENNReal.ofReal (OPT t) :=
            ENNReal.div_le_div_right hnum _
    refine le_trans hdiv ?_
    unfold Mech.PoA
    exact le_trans (le_iSup (fun t' => (⨆ s'' ∈ M.Q m t', ENNReal.ofReal (M.C m s'' t')) /
      ENNReal.ofReal (OPT t')) t) (le_iSup (fun m' => ⨆ t', (⨆ s'' ∈ M.Q m' t',
      ENNReal.ofReal (M.C m' s'' t')) / ENNReal.ofReal (OPT t')) m)
  exact not_lt_of_ge hPoA_ge hPoA
