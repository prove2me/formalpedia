-- Prove2me | solution 1 for MultiSelectPandora.claim_3_30
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T01:22:53.083771+00:00
-- url     : https://prove2.me/submissions/c244e1cf-3e8e-49fc-a7a0-bb8448518ef1

import Mathlib
import Definitions.hex_eb.hex_96.Def_MultiSelectPandora_Inst
import Definitions.hex_b1.hex_85.Def_MultiSelectPandora_Inst_Valid
import Definitions.hex_d0.hex_da.Def_MultiSelectPandora_Inst_dp
import Definitions.hex_e4.hex_ee.Def_MultiSelectPandora_OPT
import Definitions.hex_ec.hex_a1.Def_MultiSelectPandora_ISL
import Definitions.hex_39.hex_6f.Def_MultiSelectPandora_DPData_u
import Definitions.hex_0f.hex_00.Def_MultiSelectPandora_DPPolicy
import Definitions.hex_2f.hex_9d.Def_MultiSelectPandora_stFloor
import Definitions.hex_cf.hex_e5.Def_MultiSelectPandora_theta
import Definitions.hex_6e.hex_18.Def_MultiSelectPandora_DL
import Definitions.hex_1b.hex_b6.Def_MultiSelectPandora_DPAct
import Definitions.hex_2b.hex_ac.Def_MultiSelectPandora_OPThat
import Definitions.hex_26.hex_5b.Def_MultiSelectPandora_W
import Definitions.hex_8b.hex_b4.Def_MultiSelectPandora_optState
import Definitions.hex_63.hex_c6.Def_MultiSelectPandora_OPTC
import Definitions.hex_35.hex_61.Def_MultiSelectPandora_topSum
import Definitions.hex_dc.hex_67.Def_MultiSelectPandora_bVal
import Definitions.hex_4b.hex_32.Def_MultiSelectPandora_DS
import Definitions.hex_b9.hex_e6.Def_MultiSelectPandora_delta
import Definitions.hex_a4.hex_9d.Def_MultiSelectPandora_insertTop
import Definitions.hex_6d.hex_4e.Def_MultiSelectPandora_MaxV
import Definitions.hex_4c.hex_d4.Def_MultiSelectPandora_gridPts
import Definitions.hex_02.hex_09.Def_MultiSelectPandora_thetaSeq
import Definitions.hex_43.hex_fd.Def_MultiSelectPandora_topLevel
import Definitions.hex_2e.hex_87.Def_MultiSelectPandora_DPData_openGain
import Definitions.hex_f9.hex_ec.Def_MultiSelectPandora_DPData_claimGain
import Definitions.hex_9f.hex_c4.Def_MultiSelectPandora_wVal
import Definitions.hex_4e.hex_3d.Def_MultiSelectPandora_Inst_mean
import Definitions.hex_d6.hex_f2.Def_MultiSelectPandora_DPData

open MultiSelectPandora

namespace MSP330

theorem theta_le_MaxV (I : Inst) (k : ℕ) (ε : ℝ) : theta I k ε ≤ MaxV I k ε := by
  unfold MaxV
  exact (Finset.le_fold_max _).mpr (Or.inl le_rfl)

theorem MaxV_lt_top (I : Inst) (k : ℕ) (ε : ℝ) : MaxV I k ε < topLevel I k ε := by
  unfold topLevel
  have : MaxV I k ε ≤ Finset.univ.fold max (MaxV I k ε) (fun i => Finset.univ.fold max 0 (I.val i)) :=
    (Finset.le_fold_max _).mpr (Or.inl le_rfl)
  linarith

theorem MaxV_mem (I : Inst) (k : ℕ) (ε : ℝ) : MaxV I k ε ∈ gridPts I k ε := Or.inr rfl

theorem theta_mem (I : Inst) (k : ℕ) (ε : ℝ) : theta I k ε ∈ gridPts I k ε := Or.inl ⟨0, rfl⟩

theorem DL_small (I : Inst) (k : ℕ) (ε v : ℝ) (h : v < theta I k ε) : DL I k ε v = v := by
  unfold DL; rw [if_pos h]

theorem DL_ge (I : Inst) (k : ℕ) (ε v : ℝ) (h : theta I k ε ≤ v) (h2 : v ≤ MaxV I k ε) :
    v ≤ DL I k ε v := by
  unfold DL
  rw [if_neg (not_lt.mpr h), if_pos h2]
  exact le_csInf ⟨MaxV I k ε, MaxV_mem I k ε, h2⟩ (fun x hx => hx.2)

theorem DL_ge_theta (I : Inst) (k : ℕ) (ε v : ℝ) (h : theta I k ε ≤ v) :
    theta I k ε ≤ DL I k ε v := by
  by_cases h2 : v ≤ MaxV I k ε
  · exact le_trans h (DL_ge I k ε v h h2)
  · unfold DL
    rw [if_neg (not_lt.mpr h), if_neg h2]
    exact le_trans (theta_le_MaxV I k ε) (MaxV_lt_top I k ε).le

theorem W_nonneg (I : Inst) (k : ℕ) : 0 ≤ W I Finset.univ (0 : Fin k → ℝ) := by
  unfold W optState
  cases hm : (Finset.univ : Finset (Fin I.n)).card with
  | zero => simp [optState.go]
  | succ m =>
    rw [optState.go]
    exact (Finset.le_fold_max _).mpr (Or.inl (by simp))

theorem mean_nonneg (I : Inst) (hI : I.Valid) (i : Fin I.n) : 0 ≤ I.mean i := by
  unfold Inst.mean
  exact Finset.sum_nonneg (fun j _ => mul_nonneg (hI.2.2.1 i j) (hI.2.1 i j))

theorem theta_nonneg (I : Inst) (hI : I.Valid) (k : ℕ) (ε : ℝ) (hε : 0 < ε) : 0 ≤ theta I k ε := by
  unfold theta OPThat OPTC
  have h1 := W_nonneg I k
  have h2 : 0 ≤ topSum k (List.ofFn I.mean) := by
    unfold topSum
    apply List.sum_nonneg
    intro y hy
    have hy' := (List.perm_insertionSort _ _).subset (List.mem_of_mem_take hy)
    rcases List.mem_append.mp hy' with h | h
    · obtain ⟨i', rfl⟩ := (List.mem_ofFn' _ _).mp h
      exact mean_nonneg I hI i'
    · rw [List.eq_of_mem_replicate h]
  positivity


theorem DS_le (I : Inst) (hI : I.Valid) (k : ℕ) (ε : ℝ) (hε : 0 < ε) (v : ℝ) (hv : 0 ≤ v) :
    DS I k ε v ≤ v := by
  have hθ := theta_nonneg I hI k ε hε
  have hδ0 : 0 ≤ delta I k ε := by unfold delta; positivity
  unfold DS
  rcases hδ0.eq_or_lt with h | hδ
  · rw [← h]; simpa using hv
  · have := Int.floor_le (v / delta I k ε)
    calc (⌊v / delta I k ε⌋ : ℝ) * delta I k ε
        ≤ (v / delta I k ε) * delta I k ε := mul_le_mul_of_nonneg_right this hδ.le
      _ = v := div_mul_cancel₀ _ hδ.ne'

theorem wVal_le (I : Inst) (hI : I.Valid) (k : ℕ) (ε : ℝ) (hε : 0 < ε) (i : Fin I.n) (j : Fin (I.s i)) :
    wVal I k ε i j ≤ I.val i j := by
  unfold wVal
  split_ifs
  · exact DS_le I hI k ε hε _ (hI.2.1 i j)
  · exact le_rfl

theorem bVal_le (I : Inst) (hI : I.Valid) (k : ℕ) (ε : ℝ) (hε : 0 < ε) (i : Fin I.n) :
    bVal I k ε i ≤ I.mean i := DS_le I hI k ε hε _ (mean_nonneg I hI i)

theorem val_le_top (I : Inst) (k : ℕ) (ε : ℝ) (i : Fin I.n) (j : Fin (I.s i)) :
    I.val i j ≤ topLevel I k ε := by
  unfold topLevel
  have : I.val i j ≤ Finset.univ.fold max (MaxV I k ε) (fun i => Finset.univ.fold max 0 (I.val i)) :=
    (Finset.le_fold_max _).mpr (Or.inr ⟨i, Finset.mem_univ _,
      (Finset.le_fold_max _).mpr (Or.inr ⟨j, Finset.mem_univ _, le_rfl⟩)⟩)
  linarith

theorem w_le_DL (I : Inst) (hI : I.Valid) (k : ℕ) (ε : ℝ) (hε : 0 < ε) (i : Fin I.n) (j : Fin (I.s i)) :
    wVal I k ε i j ≤ DL I k ε (wVal I k ε i j) := by
  by_cases h : wVal I k ε i j < theta I k ε
  · rw [DL_small I k ε _ h]
  · by_cases h2 : wVal I k ε i j ≤ MaxV I k ε
    · exact DL_ge I k ε _ (not_lt.mp h) h2
    · unfold DL
      rw [if_neg h, if_neg h2]
      exact le_trans (wVal_le I hI k ε hε i j) (val_le_top I k ε i j)

theorem insertTop_mono {k : ℕ} (α α' : Fin k → ℝ) (x x' : ℝ) (hα : ∀ j, α j ≤ α' j) (hx : x ≤ x') (j : Fin k) :
    insertTop α x j ≤ insertTop α' x' j := by
  unfold insertTop
  split_ifs with h
  · exact max_le_max (hα j) hx
  · exact max_le_max (hα j) (min_le_min hx (hα _))

theorem insertTop_antitone {k : ℕ} (α : Fin k → ℝ) (x : ℝ) (hα : Antitone α) : Antitone (insertTop α x) := by
  intro j j' hjj
  rcases hjj.eq_or_lt with rfl | hlt
  · exact le_rfl
  have hj' : j'.val ≠ 0 := by have : j.val < j'.val := hlt; omega
  have hle : α j ≤ insertTop α x j := by
    unfold insertTop; split_ifs <;> exact le_max_left _ _
  have h1 : insertTop α x j' = max (α j') (min x (α ⟨j'.val - 1, by omega⟩)) := by
    unfold insertTop; rw [dif_neg hj']
  rw [h1]
  refine max_le (le_trans (hα hjj) hle) (le_trans (min_le_right _ _) (le_trans (hα ?_) hle))
  have : j.val < j'.val := hlt
  exact Fin.mk_le_mk.mpr (by omega)

theorem stFloor_mono {k : ℕ} (α α' : Fin k → ℝ) (hα : ∀ j, α j ≤ α' j) : stFloor α ≤ stFloor α' := by
  unfold stFloor
  split_ifs
  · exact hα _
  · exact le_rfl

theorem insertTop_sum {k : ℕ} (hk : 0 < k) (α : Fin k → ℝ) (x : ℝ) (hα : Antitone α) :
    ∑ j, insertTop α x j = ∑ j, α j + max (x - stFloor α) 0 := by
  let F : ℕ → ℝ := fun n => if n = 0 then x else if h : n - 1 < k then min x (α ⟨n - 1, h⟩) else 0
  have hstep : ∀ j : Fin k, insertTop α x j - α j = F j.val - F (j.val + 1) := by
    intro j
    have hF1 : F (j.val + 1) = min x (α j) := by
      simp only [F]
      rw [if_neg (by omega), dif_pos (by simp)]
      simp
    rw [hF1]
    unfold insertTop
    by_cases h : j.val = 0
    · rw [dif_pos h]
      simp only [F]
      rw [if_pos h]
      rcases le_total x (α j) with h' | h'
      · rw [max_eq_left h', min_eq_left h']; ring
      · rw [max_eq_right h', min_eq_right h']
    · rw [dif_neg h]
      have hF : F j.val = min x (α ⟨j.val - 1, by omega⟩) := by
        simp only [F]
        rw [if_neg h, dif_pos (by omega)]
      rw [hF]
      have hab : α j ≤ α ⟨j.val - 1, by omega⟩ := hα (Fin.mk_le_mk.mpr (by omega))
      rcases le_total x (α j) with h' | h'
      · rw [min_eq_left h', min_eq_left (le_trans h' hab), max_eq_left h']; ring
      · rw [min_eq_right h', max_eq_right (le_min h' hab)]
  have hsum : ∑ j : Fin k, (F j.val - F (j.val + 1)) = F 0 - F k := by
    rw [Fin.sum_univ_eq_sum_range (fun n => F n - F (n + 1)) k]
    exact Finset.sum_range_sub' F k
  have hFk : F k = min x (stFloor α) := by
    simp only [F]
    rw [if_neg (by omega), dif_pos (by omega)]
    unfold stFloor
    rw [dif_pos hk]
  have hF0 : F 0 = x := by simp [F]
  have : ∑ j, insertTop α x j - ∑ j, α j = x - min x (stFloor α) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl (fun j _ => hstep j), hsum, hF0, hFk]
  have h2 : x - min x (stFloor α) = max (x - stFloor α) 0 := by
    rcases le_total x (stFloor α) with h' | h'
    · rw [min_eq_left h', max_eq_right (by linarith)]; ring
    · rw [min_eq_right h', max_eq_left (by linarith)]
  linarith

theorem key (I : Inst) (hI : I.Valid) (k : ℕ) (hk : 1 ≤ k) (ε : ℝ) (hε : 0 < ε) (π : DPPolicy I.n) :
    ∀ (m : ℕ) (U : Finset (Fin I.n)) (β γ α : Fin k → ℝ) (h : List (DPAct I.n × ℕ)),
      (∀ j, γ j ≤ β j) → (∀ j, γ j ≤ α j) → Antitone γ → Antitone α →
      DPData.u.go (ISL I k ε) k π m U β h + ∑ j, γ j ≤ DPData.u.go I.dp k π m U α h + ∑ j, α j := by
  intro m
  induction m with
  | zero =>
    intro U β γ α h hγβ hγα hγ hα
    simp only [DPData.u.go]
    have := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hγα j)
    linarith
  | succ m ih =>
    intro U β γ α h hγβ hγα hγ hα
    have hsum := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hγα j)
    have hfl := stFloor_mono γ β hγβ
    rw [DPData.u.go, DPData.u.go]
    cases hπ : π h with
    | openBox i =>
      simp only
      by_cases hi : i ∈ U
      · rw [if_pos hi, if_pos hi]
        have hp1 : ∑ j, I.prob i j = 1 := hI.2.2.2 i
        have hterm : ∀ j : Fin (I.s i),
            (ISL I k ε).openGain β i j +
              DPData.u.go (ISL I k ε) k π m (U.erase i) (insertTop β ((ISL I k ε).x i j)) (h ++ [(.openBox i, j.val)])
              + ∑ j, γ j ≤
            I.dp.openGain α i j +
              DPData.u.go I.dp k π m (U.erase i) (insertTop α (I.dp.x i j)) (h ++ [(.openBox i, j.val)])
              + ∑ j, α j := by
          intro j
          have hw := w_le_DL I hI k ε hε i j
          have hwv := wVal_le I hI k ε hε i j
          have IH := ih (U.erase i) (insertTop β ((ISL I k ε).x i j)) (insertTop γ (wVal I k ε i j))
            (insertTop α (I.dp.x i j)) (h ++ [(.openBox i, j.val)])
            (fun j' => insertTop_mono _ _ _ _ hγβ hw j')
            (fun j' => insertTop_mono _ _ _ _ hγα hwv j')
            (insertTop_antitone _ _ hγ) (insertTop_antitone _ _ hα)
          have s1 := insertTop_sum hk γ (wVal I k ε i j) hγ
          have s2 := insertTop_sum hk α (I.val i j) hα
          have g1 : (ISL I k ε).openGain β i j ≤ max (wVal I k ε i j - stFloor γ) 0 - I.c i := by
            unfold DPData.openGain
            have : max (wVal I k ε i j - stFloor β) 0 ≤ max (wVal I k ε i j - stFloor γ) 0 :=
              max_le_max (by linarith) le_rfl
            simpa [ISL] using this
          have g2 : I.dp.openGain α i j = max (I.val i j - stFloor α) 0 - I.c i := rfl
          have hx : I.dp.x i j = I.val i j := rfl
          rw [hx] at IH ⊢
          linarith
        have hA : ∀ (A B : Fin (I.s i) → ℝ) (a b : ℝ), (∀ j, A j + a ≤ B j + b) →
            ∑ j, I.prob i j * A j + a ≤ ∑ j, I.prob i j * B j + b := by
          intro A B a b hAB
          have : ∑ j, I.prob i j * (A j + a) ≤ ∑ j, I.prob i j * (B j + b) :=
            Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hAB j) (hI.2.2.1 i j))
          simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hp1, one_mul] at this
          exact this
        exact hA _ _ _ _ hterm
      · rw [if_neg hi, if_neg hi]; linarith
    | claim i =>
      simp only
      by_cases hi : i ∈ U
      · rw [if_pos hi, if_pos hi]
        have hb := bVal_le I hI k ε hε i
        have IH := ih (U.erase i) (insertTop β ((ISL I k ε).b i)) (insertTop γ (bVal I k ε i))
          (insertTop α (I.dp.b i)) (h ++ [(.claim i, 0)])
          (fun j' => insertTop_mono _ _ _ _ hγβ le_rfl j')
          (fun j' => insertTop_mono _ _ _ _ hγα hb j')
          (insertTop_antitone _ _ hγ) (insertTop_antitone _ _ hα)
        have s1 := insertTop_sum hk γ (bVal I k ε i) hγ
        have s2 := insertTop_sum hk α (I.mean i) hα
        have g1 : (ISL I k ε).claimGain β i ≤ max (bVal I k ε i - stFloor γ) 0 := by
          unfold DPData.claimGain
          have : max (bVal I k ε i - stFloor β) 0 ≤ max (bVal I k ε i - stFloor γ) 0 :=
            max_le_max (by linarith) le_rfl
          simpa [ISL] using this
        have g2 : I.dp.claimGain α i = max (I.mean i - stFloor α) 0 := rfl
        have hx : I.dp.b i = I.mean i := rfl
        rw [hx] at IH ⊢
        linarith
      · rw [if_neg hi, if_neg hi]; linarith
    | stop =>
      simp only
      exact ih U β γ α _ hγβ hγα hγ hα

end MSP330

theorem solution (I : Inst) (hI : I.Valid) (k : ℕ) (hk : 1 ≤ k) (ε : ℝ) (hε : 0 < ε) (hOPT : 0 < OPT I k)
    (π : DPPolicy I.n) : (ISL I k ε).u k π ≤ I.dp.u k π := by
  have h := MSP330.key I hI k hk ε hε π I.n Finset.univ (0 : Fin k → ℝ) 0 0 []
    (fun _ => le_rfl) (fun _ => le_rfl) (fun _ _ _ => le_rfl) (fun _ _ _ => le_rfl)
  unfold DPData.u
  linarith
