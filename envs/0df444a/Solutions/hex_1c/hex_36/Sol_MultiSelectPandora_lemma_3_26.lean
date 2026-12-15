-- Prove2me | solution 1 for MultiSelectPandora.lemma_3_26
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T01:21:05.231275+00:00
-- url     : https://prove2.me/submissions/355b984a-7629-4029-9bb4-75287d975394

import Mathlib
import Definitions.hex_eb.hex_96.Def_MultiSelectPandora_Inst
import Definitions.hex_b1.hex_85.Def_MultiSelectPandora_Inst_Valid
import Definitions.hex_e4.hex_ee.Def_MultiSelectPandora_OPT
import Definitions.hex_2f.hex_9d.Def_MultiSelectPandora_stFloor
import Definitions.hex_cf.hex_e5.Def_MultiSelectPandora_theta
import Definitions.hex_6e.hex_18.Def_MultiSelectPandora_DL
import Definitions.hex_12.hex_77.Def_MultiSelectPandora_IS
import Definitions.hex_ec.hex_a1.Def_MultiSelectPandora_ISL
import Definitions.hex_90.hex_bc.Def_MultiSelectPandora_DPData_runTrace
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

namespace MSP326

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

theorem DL_theta (I : Inst) (k : ℕ) (ε : ℝ) : DL I k ε (theta I k ε) = theta I k ε := by
  unfold DL
  rw [if_neg (lt_irrefl _), if_pos (theta_le_MaxV I k ε)]
  exact le_antisymm (csInf_le ⟨theta I k ε, fun x hx => hx.2⟩ ⟨theta_mem I k ε, le_rfl⟩)
    (le_csInf ⟨theta I k ε, theta_mem I k ε, le_rfl⟩ (fun x hx => hx.2))

theorem DL_mono (I : Inst) (k : ℕ) (ε : ℝ) : Monotone (DL I k ε) := by
  intro v v' hvv
  by_cases h1 : v < theta I k ε
  · rw [DL_small I k ε v h1]
    by_cases h1' : v' < theta I k ε
    · rw [DL_small I k ε v' h1']; exact hvv
    · exact le_trans h1.le (DL_ge_theta I k ε v' (not_lt.mp h1'))
  · have h1' : ¬ v' < theta I k ε := fun h => h1 (lt_of_le_of_lt hvv h)
    unfold DL
    rw [if_neg h1, if_neg h1']
    by_cases h2' : v' ≤ MaxV I k ε
    · rw [if_pos h2', if_pos (le_trans hvv h2')]
      exact csInf_le_csInf ⟨v, fun x hx => hx.2⟩ ⟨MaxV I k ε, MaxV_mem I k ε, h2'⟩
        (fun x hx => ⟨hx.1, le_trans hvv hx.2⟩)
    · rw [if_neg h2']
      split_ifs with h2
      · exact le_trans (csInf_le ⟨v, fun x hx => hx.2⟩ ⟨MaxV_mem I k ε, h2⟩) (MaxV_lt_top I k ε).le
      · exact le_rfl

theorem DL_ge_iff (I : Inst) (k : ℕ) (ε v : ℝ) : theta I k ε ≤ v ↔ theta I k ε ≤ DL I k ε v := by
  constructor
  · intro h; exact DL_ge_theta I k ε v h
  · intro h
    by_contra hc
    rw [DL_small I k ε v (not_le.mp hc)] at h
    exact hc h

theorem insertTop_map {k : ℕ} (f : ℝ → ℝ) (hf : Monotone f) (α : Fin k → ℝ) (x : ℝ) :
    insertTop (fun j => f (α j)) (f x) = fun j => f (insertTop α x j) := by
  funext j
  unfold insertTop
  split_ifs with h
  · rw [hf.map_max]
  · rw [hf.map_max, hf.map_min]

theorem stFloor_map {k : ℕ} (f : ℝ → ℝ) (h0 : 0 < k) (α : Fin k → ℝ) :
    stFloor (fun j => f (α j)) = f (stFloor α) := by
  unfold stFloor
  rw [dif_pos h0, dif_pos h0]

/-- `W ≥ 0`. -/
theorem W_nonneg (I : Inst) (k : ℕ) : 0 ≤ W I Finset.univ (0 : Fin k → ℝ) := by
  unfold W optState
  cases hm : (Finset.univ : Finset (Fin I.n)).card with
  | zero => simp [optState.go]
  | succ m =>
    rw [optState.go]
    exact (Finset.le_fold_max _).mpr (Or.inl (by simp))

theorem topSum_ge (k : ℕ) (hk : 1 ≤ k) (L : List ℝ) (hL : ∀ x ∈ L, 0 ≤ x) (x : ℝ) (hx : x ∈ L) :
    x ≤ topSum k L := by
  unfold topSum
  set S := (L ++ List.replicate k 0).insertionSort (· ≥ ·) with hS
  have hperm : S.Perm (L ++ List.replicate k 0) := List.perm_insertionSort _ _
  have hsorted : S.Pairwise (· ≥ ·) := List.pairwise_insertionSort _ _
  have hnn : ∀ y ∈ S, 0 ≤ y := by
    intro y hy
    have := hperm.subset hy
    rcases List.mem_append.mp this with h | h
    · exact hL y h
    · rw [List.eq_of_mem_replicate h]
  have hxS : x ∈ S := hperm.symm.subset (List.mem_append_left _ hx)
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  cases hS' : S with
  | nil => rw [hS'] at hxS; simp at hxS
  | cons a S' =>
    rw [hS'] at hxS hsorted hnn
    rw [List.take_succ_cons, List.sum_cons]
    have h1 : x ≤ a := by
      rcases List.mem_cons.mp hxS with h | h
      · exact h.le
      · exact (List.pairwise_cons.mp hsorted).1 x h
    have h2 : 0 ≤ (S'.take k').sum :=
      List.sum_nonneg (fun y hy => hnn y (List.mem_cons_of_mem _ (List.mem_of_mem_take hy)))
    linarith

theorem mean_nonneg (I : Inst) (hI : I.Valid) (i : Fin I.n) : 0 ≤ I.mean i := by
  unfold Inst.mean
  exact Finset.sum_nonneg (fun j _ => mul_nonneg (hI.2.2.1 i j) (hI.2.1 i j))

theorem mean_le_OPThat (I : Inst) (hI : I.Valid) (k : ℕ) (hk : 1 ≤ k) (i : Fin I.n) :
    I.mean i ≤ OPThat I k := by
  unfold OPThat OPTC
  have h := topSum_ge k hk (List.ofFn I.mean)
    (fun x hx => by
      obtain ⟨i', rfl⟩ := (List.mem_ofFn' _ _).mp hx
      exact mean_nonneg I hI i')
    (I.mean i) ((List.mem_ofFn' _ _).mpr ⟨i, rfl⟩)
  have := W_nonneg I k
  linarith

theorem DL_bVal (I : Inst) (hI : I.Valid) (k : ℕ) (hk : 1 ≤ k) (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1)
    (i : Fin I.n) : DL I k ε (bVal I k ε i) = bVal I k ε i := by
  have hm := mean_le_OPThat I hI k hk i
  have hm0 := mean_nonneg I hI i
  rcases (le_trans hm0 hm).eq_or_lt with h0 | hpos
  · have hth : theta I k ε = 0 := by unfold theta; rw [← h0]; simp
    have hb : bVal I k ε i = 0 := by
      unfold bVal DS delta; rw [hth]; simp
    rw [hb]
    have := DL_theta I k ε
    rw [hth] at this
    exact this
  · have hth : OPThat I k < theta I k ε := by
      unfold theta
      rw [lt_div_iff₀ hε]
      nlinarith
    have hδ : 0 < delta I k ε := by
      unfold delta
      have : 0 < theta I k ε := lt_trans hpos hth
      positivity
    have hb : bVal I k ε i ≤ I.mean i := by
      unfold bVal DS
      have := Int.floor_le (I.mean i / delta I k ε)
      calc (⌊I.mean i / delta I k ε⌋ : ℝ) * delta I k ε
          ≤ (I.mean i / delta I k ε) * delta I k ε := mul_le_mul_of_nonneg_right this hδ.le
        _ = I.mean i := div_mul_cancel₀ _ hδ.ne'
    exact DL_small I k ε _ (by linarith)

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

end MSP326

theorem solution (I : Inst) (hI : I.Valid) (k : ℕ) (hk : 1 ≤ k) (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1)
    (hOPT : 0 < OPT I k) (tr : List (DPAct I.n × ℕ)) (t : ℕ) (ht : t ≤ tr.length)
    (hbefore : ∀ t' < t, stFloor ((IS I k ε).runTrace (tr.take t') (0 : Fin k → ℝ)).1 < theta I k ε) :
    (∀ j, ((ISL I k ε).runTrace (tr.take t) (0 : Fin k → ℝ)).1 j =
      DL I k ε (((IS I k ε).runTrace (tr.take t) (0 : Fin k → ℝ)).1 j)) ∧
    (theta I k ε ≤ stFloor ((IS I k ε).runTrace (tr.take t) (0 : Fin k → ℝ)).1 ↔
      theta I k ε ≤ stFloor ((ISL I k ε).runTrace (tr.take t) (0 : Fin k → ℝ)).1) ∧
    (stFloor ((IS I k ε).runTrace (tr.take t) (0 : Fin k → ℝ)).1 < theta I k ε →
      stFloor ((ISL I k ε).runTrace (tr.take t) (0 : Fin k → ℝ)).1 =
        stFloor ((IS I k ε).runTrace (tr.take t) (0 : Fin k → ℝ)).1 ∧
      ((IS I k ε).runTrace ((tr.drop t).take 1)
          ((IS I k ε).runTrace (tr.take t) (0 : Fin k → ℝ)).1).2 =
        ((ISL I k ε).runTrace ((tr.drop t).take 1)
          ((ISL I k ε).runTrace (tr.take t) (0 : Fin k → ℝ)).1).2) := by
  have hk0 : 0 < k := hk
  have hmono := MSP326.DL_mono I k ε
  -- general invariant
  have key : ∀ (l : List (DPAct I.n × ℕ)) (α : Fin k → ℝ),
      ((ISL I k ε).runTrace l (fun j => DL I k ε (α j))).1 =
        fun j => DL I k ε (((IS I k ε).runTrace l α).1 j) := by
    intro l
    induction l with
    | nil => intro α; simp [DPData.runTrace]
    | cons e l ih =>
      intro α
      obtain ⟨a, j⟩ := e
      cases a with
      | openBox i =>
        simp only [DPData.runTrace]
        by_cases hj : j < I.s i
        · rw [dif_pos hj, dif_pos hj]
          simp only
          have : insertTop (fun j => DL I k ε (α j)) ((ISL I k ε).x i ⟨j, hj⟩) =
              fun j' => DL I k ε (insertTop α ((IS I k ε).x i ⟨j, hj⟩) j') :=
            MSP326.insertTop_map _ hmono α _
          rw [this]
          exact ih _
        · rw [dif_neg hj, dif_neg hj]
          exact ih _
      | claim i =>
        simp only [DPData.runTrace]
        have : insertTop (fun j => DL I k ε (α j)) ((ISL I k ε).b i) =
            fun j' => DL I k ε (insertTop α ((IS I k ε).b i) j') := by
          have h := MSP326.insertTop_map _ hmono α (bVal I k ε i)
          rw [MSP326.DL_bVal I hI k hk ε hε hε1 i] at h
          exact h
        rw [this]
        exact ih _
      | stop =>
        simp only [DPData.runTrace]
        exact ih _
  have hθ0 := MSP326.theta_nonneg I hI k ε hε
  have hDL0 : DL I k ε 0 = 0 := by
    rcases hθ0.eq_or_lt with h | h
    · have := MSP326.DL_theta I k ε
      rw [← h] at this; exact this
    · exact MSP326.DL_small I k ε 0 h
  have h0 : (0 : Fin k → ℝ) = fun j => DL I k ε ((0 : Fin k → ℝ) j) := by
    funext j; simp [hDL0]
  have hst : ((ISL I k ε).runTrace (tr.take t) (0 : Fin k → ℝ)).1 =
      fun j => DL I k ε (((IS I k ε).runTrace (tr.take t) (0 : Fin k → ℝ)).1 j) := by
    conv_lhs => rw [h0]
    exact key _ _
  set α := ((IS I k ε).runTrace (tr.take t) (0 : Fin k → ℝ)).1 with hα
  rw [hst]
  have hfl : stFloor (fun j => DL I k ε (α j)) = DL I k ε (stFloor α) :=
    MSP326.stFloor_map _ hk0 α
  refine ⟨fun j => rfl, ?_, ?_⟩
  · rw [hfl]; exact MSP326.DL_ge_iff I k ε _
  · intro hlt
    have hfe : stFloor (fun j => DL I k ε (α j)) = stFloor α := by
      rw [hfl, MSP326.DL_small I k ε _ hlt]
    refine ⟨hfe, ?_⟩
    cases hd : tr.drop t with
    | nil => simp [DPData.runTrace]
    | cons e rest =>
      obtain ⟨a, j⟩ := e
      cases a with
      | openBox i =>
        simp only [List.take_succ_cons, List.take_zero, DPData.runTrace]
        by_cases hj : j < I.s i
        · rw [dif_pos hj, dif_pos hj]
          simp only [DPData.openGain, hfe]
          rfl
        · rw [dif_neg hj, dif_neg hj]
      | claim i =>
        simp only [List.take_succ_cons, List.take_zero, DPData.runTrace, DPData.claimGain, hfe]
        rfl
      | stop =>
        simp only [List.take_succ_cons, List.take_zero, DPData.runTrace]
