-- Prove2me | solution 1 for SwitchingRegret.Dyadic.run_epoch_agree
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T18:07:29.750866+00:00
-- url     : https://prove2.me/submissions/62dfdf9c-1d42-4991-802c-fb7e5692a272

import Definitions.hex_16.hex_56.Def_SwitchingRegret_Dyadic_Continuation
import Theorems.hex_fa.hex_79.Thm_SwitchingRegret_Dyadic_cont_invariants

open MeasureTheory

noncomputable section

namespace SwitchingRegret.Dyadic.Run
open SwitchingRegret.Dyadic

set_option linter.unusedSectionVars false

variable {K T : ℕ} [NeZero K]

theorem Run_stateAfter_succ (ell : LossTable K) (seeds : ℕ → EpochSeed T) (restart : Bool)
    (tau j n : ℕ) :
    stateAfter ell seeds restart tau j (n + 1) =
      if n + 1 < tau then stateAfter ell seeds restart tau j n else
        update restart (n + 1)
          (choose (stateAfter ell seeds restart tau j n) (n + 1)
            (seeds (stateAfter ell seeds restart tau j n).epoch))
          (ell (n + 1) (choose (stateAfter ell seeds restart tau j n) (n + 1)
            (seeds (stateAfter ell seeds restart tau j n).epoch)).arm) := rfl

theorem Run_trajectory_eq (ell : LossTable K) (seeds : ℕ → EpochSeed T) (restart : Bool)
    (tau j t : ℕ) :
    trajectory ell seeds restart tau j t =
      choose (stateAfter ell seeds restart tau j (t - 1)) t
        (seeds (stateAfter ell seeds restart tau j (t - 1)).epoch) := rfl

theorem Run_update_restart (restart : Bool) (t : ℕ) (c : Choice K T) (obs : ℝ)
    (h : restart = true ∧ 4 * (K : ℝ) * T * eta K T c.state.epoch ≤
      c.state.credit + creditSample c obs ∧ t < T) :
    update restart t c obs = initial K T (c.state.epoch + 1) := by
  unfold update
  simp only
  rw [if_pos h]

theorem Run_update_norestart (restart : Bool) (t : ℕ) (c : Choice K T) (obs : ℝ)
    (h : ¬ (restart = true ∧ 4 * (K : ℝ) * T * eta K T c.state.epoch ≤
      c.state.credit + creditSample c obs ∧ t < T)) :
    (update restart t c obs).epoch = c.state.epoch ∧
      (update restart t c obs).credit = c.state.credit + creditSample c obs ∧
      update restart t c obs = update false t c obs := by
  have h2 : ¬ (false = true ∧ 4 * (K : ℝ) * T * eta K T c.state.epoch ≤
      c.state.credit + creditSample c obs ∧ t < T) := by simp
  unfold update
  simp only
  rw [if_neg h, if_neg h2]
  exact ⟨rfl, rfl, rfl⟩

/-- run states -/
abbrev RS (ell : LossTable K) (omega : RunSeed T) (n : ℕ) : State K T :=
  stateAfter ell (fun e => omega (timeKey T e)) true 1 1 n

abbrev RC (ell : LossTable K) (omega : RunSeed T) (n : ℕ) : Choice K T :=
  choose (RS ell omega n) (n + 1) (omega (timeKey T (RS ell omega n).epoch))

theorem RS_zero (ell : LossTable K) (omega : RunSeed T) : RS ell omega 0 = initial K T 1 := rfl

theorem RS_succ (ell : LossTable K) (omega : RunSeed T) (n : ℕ) :
    RS ell omega (n + 1) = update true (n + 1) (RC ell omega n) (ell (n + 1) (RC ell omega n).arm) := by
  show stateAfter _ _ _ _ _ (n+1) = _
  rw [Run_stateAfter_succ, if_neg (by omega)]

theorem run_eq (ell : LossTable K) (omega : RunSeed T) (n : ℕ) :
    run ell omega (n + 1) = RC ell omega n := rfl

theorem RC_epoch (ell : LossTable K) (omega : RunSeed T) (n : ℕ) :
    (RC ell omega n).state.epoch = (RS ell omega n).epoch := rfl

theorem RC_credit (ell : LossTable K) (omega : RunSeed T) (n : ℕ) :
    (RC ell omega n).state.credit = (RS ell omega n).credit := rfl

/-- one step: either no restart, or restart -/
theorem RS_step (ell : LossTable K) (omega : RunSeed T) (n : ℕ) :
    ((RS ell omega (n + 1)).epoch = (RS ell omega n).epoch ∧
      (RS ell omega (n + 1)).credit = (RS ell omega n).credit +
        creditSample (RC ell omega n) (ell (n + 1) (RC ell omega n).arm) ∧
      ¬ (4 * (K : ℝ) * T * eta K T (RS ell omega n).epoch ≤ (RS ell omega n).credit +
        creditSample (RC ell omega n) (ell (n + 1) (RC ell omega n).arm) ∧ n + 1 < T)) ∨
    (RS ell omega (n + 1) = initial K T ((RS ell omega n).epoch + 1) ∧
      4 * (K : ℝ) * T * eta K T (RS ell omega n).epoch ≤ (RS ell omega n).credit +
        creditSample (RC ell omega n) (ell (n + 1) (RC ell omega n).arm) ∧ n + 1 < T) := by
  rw [RS_succ]
  by_cases h : 4 * (K : ℝ) * T * eta K T (RS ell omega n).epoch ≤ (RS ell omega n).credit +
        creditSample (RC ell omega n) (ell (n + 1) (RC ell omega n).arm) ∧ n + 1 < T
  · right
    refine ⟨?_, h⟩
    rw [Run_update_restart]
    · rfl
    · exact ⟨rfl, h⟩
  · left
    have h' : ¬ (true = true ∧ 4 * (K : ℝ) * T * eta K T (RC ell omega n).state.epoch ≤
        (RC ell omega n).state.credit + creditSample (RC ell omega n)
          (ell (n + 1) (RC ell omega n).arm) ∧ n + 1 < T) := by
      rw [RC_epoch, RC_credit]; simpa using h
    obtain ⟨h1, h2, -⟩ := Run_update_norestart _ _ _ _ h'
    exact ⟨h1, h2, h⟩

theorem RS_epoch_step (ell : LossTable K) (omega : RunSeed T) (n : ℕ) :
    (RS ell omega (n + 1)).epoch = (RS ell omega n).epoch ∨
      (RS ell omega (n + 1)).epoch = (RS ell omega n).epoch + 1 := by
  rcases RS_step ell omega n with h | h
  · exact Or.inl h.1
  · right; rw [h.1]; rfl

theorem RS_epoch_bounds (ell : LossTable K) (omega : RunSeed T) (hT : 1 ≤ T) (n : ℕ) :
    1 ≤ (RS ell omega n).epoch ∧ (RS ell omega n).epoch ≤ n + 1 ∧ (RS ell omega n).epoch ≤ T := by
  induction n with
  | zero => simp [RS_zero, initial]; omega
  | succ n ih =>
    rcases RS_step ell omega n with h | h
    · rw [h.1]; omega
    · rw [h.1]; simp only [initial]; omega

theorem RS_epoch_mono (ell : LossTable K) (omega : RunSeed T) {m n : ℕ} (h : m ≤ n) :
    (RS ell omega m).epoch ≤ (RS ell omega n).epoch := by
  induction h with
  | refl => exact le_refl _
  | step _ ih =>
    rename_i k _
    show (RS ell omega m).epoch ≤ (RS ell omega (k+1)).epoch
    rcases RS_epoch_step ell omega k with h | h <;> omega

/-- the epoch label of round t -/
abbrev lab (ell : LossTable K) (omega : RunSeed T) (t : ℕ) : ℕ := (run ell omega t).state.epoch

theorem lab_eq (ell : LossTable K) (omega : RunSeed T) (t : ℕ) :
    lab ell omega t = (RS ell omega (t - 1)).epoch := rfl

abbrev Zs (ell : LossTable K) (omega : RunSeed T) (t : ℕ) : ℝ :=
  creditSample (run ell omega t) (ell t (run ell omega t).arm)

theorem RS_credit (ell : LossTable K) (omega : RunSeed T) (n : ℕ) :
    (RS ell omega n).credit = ∑ t ∈ (Finset.Icc 1 n).filter
      (fun t => lab ell omega t = (RS ell omega n).epoch), Zs ell omega t := by
  induction n with
  | zero => simp [RS_zero, initial]
  | succ n ih =>
    rcases RS_step ell omega n with h | h
    · rw [h.2.1, h.1, ih, ← Finset.insert_Icc_right_eq_Icc_add_one (by omega), Finset.filter_insert,
        if_pos (by rw [lab_eq]; rfl), Finset.sum_insert (by simp), add_comm]
      rfl
    · rw [h.1]
      show (0:ℝ) = _
      symm
      apply Finset.sum_eq_zero
      intro t ht
      simp only [Finset.mem_filter, Finset.mem_Icc,
        show ∀ e, (initial K T e).epoch = e from fun _ => rfl] at ht
      exfalso
      have := RS_epoch_mono ell omega (show t - 1 ≤ n by omega)
      rw [lab_eq] at ht
      omega

theorem epochStart_le_of_mem {R : Trajectory K T} {j t : ℕ} (ht : t ∈ epochRounds R j) :
    epochStart R j ≤ t := by
  unfold epochStart
  rw [dif_pos ⟨t, ht⟩]
  exact Finset.min'_le _ _ ht

theorem epochStart_mem {R : Trajectory K T} {j : ℕ} (h : epochStart R j ≤ T) :
    epochStart R j ∈ epochRounds R j := by
  unfold epochStart at h ⊢
  by_cases hne : (epochRounds R j).Nonempty
  · rw [dif_pos hne]; exact Finset.min'_mem _ _
  · rw [dif_neg hne] at h; omega

theorem epochStart_le_T_of_mem {R : Trajectory K T} {j t : ℕ} (ht : t ∈ epochRounds R j) :
    epochStart R j ≤ T := by
  have h1 := epochStart_le_of_mem ht
  unfold epochRounds at ht
  simp only [Finset.mem_filter, Finset.mem_Icc] at ht
  omega

theorem mem_epochRounds_run (ell : LossTable K) (omega : RunSeed T) (j t : ℕ) :
    t ∈ epochRounds (run ell omega) j ↔ (1 ≤ t ∧ t ≤ T) ∧ lab ell omega t = j := by
  unfold epochRounds
  simp only [Finset.mem_filter, Finset.mem_Icc]

/-- reaching level j: some round has label j -/
theorem exists_lab_eq (ell : LossTable K) (omega : RunSeed T) (hT : 1 ≤ T) (j : ℕ)
    (hj1 : 1 ≤ j) (hjN : j ≤ (RS ell omega (T - 1)).epoch) :
    ∃ n, n ≤ T - 1 ∧ (RS ell omega n).epoch = j := by
  classical
  have hex : ∃ n, j ≤ (RS ell omega n).epoch := ⟨T - 1, hjN⟩
  refine ⟨Nat.find hex, Nat.find_min' hex hjN, ?_⟩
  have hspec := Nat.find_spec hex
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
  · rw [h0] at hspec ⊢
    have : (RS ell omega 0).epoch = 1 := rfl
    omega
  · have hmin := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
    have hstep := RS_epoch_step ell omega (Nat.find hex - 1)
    rw [Nat.sub_add_cancel hpos] at hstep
    omega

theorem structure_main {K T : ℕ} [NeZero K] (_hK : 2 ≤ K) (hT : K < T)
    (ell : LossTable K) (omega : RunSeed T) :
    let R := run ell omega
    1 ≤ numEpochs R ∧ numEpochs R ≤ T ∧
      (∀ t ∈ Finset.Icc 1 T, (R t).state.epoch ∈ Finset.Icc 1 (numEpochs R)) ∧
      (∀ j ∈ Finset.Icc 1 (numEpochs R), epochStart R j ≤ T) ∧
      (∀ j, j ∉ Finset.Icc 1 (numEpochs R) → epochRounds R j = ∅) ∧
      (∀ j ∈ Finset.Icc 1 (numEpochs R), j < numEpochs R →
        4 * (K : ℝ) * T * eta K T j ≤ epochCredit R ell j) := by
  intro R
  have hT1 : 1 ≤ T := by omega
  have hN : numEpochs R = (RS ell omega (T - 1)).epoch := rfl
  have hb := RS_epoch_bounds ell omega hT1 (T - 1)
  have hlab : ∀ t ∈ Finset.Icc 1 T, (R t).state.epoch ∈ Finset.Icc 1 (numEpochs R) := by
    intro t ht
    simp only [Finset.mem_Icc] at ht ⊢
    have h1 := RS_epoch_bounds ell omega hT1 (t - 1)
    have h2 := RS_epoch_mono ell omega (show t - 1 ≤ T - 1 by omega)
    show 1 ≤ (RS ell omega (t - 1)).epoch ∧ (RS ell omega (t - 1)).epoch ≤ numEpochs R
    rw [hN]; omega
  refine ⟨by rw [hN]; omega, by rw [hN]; omega, hlab, ?_, ?_, ?_⟩
  · intro j hj
    simp only [Finset.mem_Icc] at hj
    obtain ⟨n, hn, hnj⟩ := exists_lab_eq ell omega hT1 j hj.1 (hN ▸ hj.2)
    apply epochStart_le_T_of_mem (t := n + 1)
    rw [mem_epochRounds_run]
    exact ⟨⟨by omega, by omega⟩, hnj⟩
  · intro j hj
    apply Finset.eq_empty_of_forall_notMem
    intro t ht
    rw [mem_epochRounds_run] at ht
    have := hlab t (Finset.mem_Icc.mpr ht.1)
    exact hj (ht.2 ▸ this)
  · intro j hj hjN
    classical
    simp only [Finset.mem_Icc] at hj
    have hex : ∃ n, j + 1 ≤ (RS ell omega n).epoch := ⟨T - 1, by rw [← hN]; omega⟩
    set n0 := Nat.find hex with hn0
    have hspec : j + 1 ≤ (RS ell omega n0).epoch := Nat.find_spec hex
    have hpos : 0 < n0 := by
      rcases Nat.eq_zero_or_pos n0 with h | h
      · rw [h] at hspec; have : (RS ell omega 0).epoch = 1 := rfl; omega
      · exact h
    have hmin : ¬ j + 1 ≤ (RS ell omega (n0 - 1)).epoch :=
      Nat.find_min hex (show n0 - 1 < n0 by omega)
    obtain ⟨n, hn⟩ : ∃ n, n0 = n + 1 := ⟨n0 - 1, by omega⟩
    rw [hn] at hspec hmin
    simp only [Nat.add_sub_cancel] at hmin
    rcases RS_step ell omega n with h | h
    · omega
    · obtain ⟨heq, hthr, hlt⟩ := h
      have hen : (RS ell omega (n + 1)).epoch = (RS ell omega n).epoch + 1 := by rw [heq]; rfl
      have hej : (RS ell omega n).epoch = j := by omega
      rw [hej] at hthr
      have hcr := RS_credit ell omega n
      rw [hej] at hcr
      have hfin : epochCredit R ell j = (RS ell omega n).credit +
          creditSample (RC ell omega n) (ell (n + 1) (RC ell omega n).arm) := by
        rw [hcr]
        unfold epochCredit
        have hset : epochRounds R j = insert (n + 1)
            ((Finset.Icc 1 n).filter fun t => lab ell omega t = j) := by
          ext t
          rw [mem_epochRounds_run, Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc]
          constructor
          · rintro ⟨⟨h1, h2⟩, h3⟩
            by_cases htn : t = n + 1
            · exact Or.inl htn
            · right
              refine ⟨⟨h1, ?_⟩, h3⟩
              by_contra hc
              have := RS_epoch_mono ell omega (show n + 1 ≤ t - 1 by omega)
              rw [lab_eq] at h3
              omega
          · rintro (h | ⟨⟨h1, h2⟩, h3⟩)
            · subst h
              exact ⟨⟨by omega, by omega⟩, by rw [lab_eq]; simpa using hej⟩
            · exact ⟨⟨h1, by omega⟩, h3⟩
        rw [hset, Finset.sum_insert (by simp), add_comm]
        rfl
      rw [hfin]; exact hthr


/-! ### Agreement of a reached epoch with its continuation -/

/-- continuation states -/
abbrev Sc (ell : LossTable K) (xi : EpochSeed T) (j tau n : ℕ) : State K T :=
  stateAfter ell (fun _ => xi) false tau j n

theorem Sc_epoch (ell : LossTable K) (xi : EpochSeed T) (j tau n : ℕ) :
    (Sc ell xi j tau n).epoch = j := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show (stateAfter _ _ _ _ _ (n+1)).epoch = j
    rw [Run_stateAfter_succ]
    split_ifs
    · exact ih
    · have h2 := (Run_update_norestart false (n + 1)
        (choose (Sc ell xi j tau n) (n + 1) xi) (ell (n + 1)
          (choose (Sc ell xi j tau n) (n + 1) xi).arm) (by simp)).1
      rw [h2]; exact ih

theorem Sc_pre (ell : LossTable K) (xi : EpochSeed T) (j tau n : ℕ) (h : n < tau) :
    Sc ell xi j tau n = initial K T j := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show stateAfter _ _ _ _ _ (n+1) = _
    rw [Run_stateAfter_succ, if_pos h]
    exact ih (by omega)

theorem cont_eq_choose (ell : LossTable K) (xi : EpochSeed T) (j tau t : ℕ) :
    cont ell j tau xi t = choose (Sc ell xi j tau (t - 1)) t xi := rfl

theorem Sc_succ_ge (ell : LossTable K) (xi : EpochSeed T) (j tau n : ℕ) (h : tau ≤ n + 1) :
    Sc ell xi j tau (n + 1) = update false (n + 1) (cont ell j tau xi (n + 1))
      (ell (n + 1) (cont ell j tau xi (n + 1)).arm) := by
  show stateAfter _ _ _ _ _ (n+1) = _
  rw [Run_stateAfter_succ, if_neg (by omega)]
  rfl

theorem timeKey_inj {e j : ℕ} (he : e ≤ T) (hj : j ≤ T) (h : timeKey T e = timeKey T j) : e = j := by
  unfold timeKey at h
  rw [Fin.mk.injEq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
  exact h

/-- facts about rho -/
theorem rho_facts (ell : LossTable K) (j tau : ℕ) (xi : EpochSeed T) (htau : tau ≤ T) :
    tau ≤ rho ell j tau xi ∧ rho ell j tau xi ≤ T ∧
      (∀ n, tau ≤ n → n < rho ell j tau xi →
        ¬ 4 * (K : ℝ) * T * eta K T j ≤ continuationCredit ell j tau xi n) ∧
      (rho ell j tau xi < T → 4 * (K : ℝ) * T * eta K T j ≤
        continuationCredit ell j tau xi (rho ell j tau xi)) := by
  unfold rho
  simp only
  split_ifs with hne
  · have hmem := Finset.min'_mem _ hne
    simp only [Finset.mem_filter, Finset.mem_Icc] at hmem
    refine ⟨hmem.1.1, hmem.1.2, ?_, fun _ => hmem.2⟩
    intro n hn hlt hc
    have hle : ((Finset.Icc tau T).filter fun n =>
        4 * (K : ℝ) * T * eta K T j ≤ continuationCredit ell j tau xi n).min' hne ≤ n :=
      Finset.min'_le _ n (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn, by omega⟩, hc⟩)
    omega
  · refine ⟨htau, le_refl _, ?_, fun h => absurd h (lt_irrefl _)⟩
    intro n hn hlt hc
    exact hne ⟨n, by simp only [Finset.mem_filter, Finset.mem_Icc]; exact ⟨⟨hn, by omega⟩, hc⟩⟩

/-- the new credit computed at round n of the continuation is C(n) -/
theorem cont_newCredit {K T : ℕ} [NeZero K] (hK : 2 ≤ K) (hT : K < T)
    (ell : LossTable K) (hell : validLoss T ell)
    (j tau : ℕ) (hj : j ∈ Finset.Icc 1 T) (htau : tau ∈ Finset.Icc 1 T)
    (xi : EpochSeed T) (n : ℕ) (hn : n ∈ Finset.Icc tau T) :
    (cont ell j tau xi n).state.credit + creditSample (cont ell j tau xi n)
      (ell n (cont ell j tau xi n).arm) = continuationCredit ell j tau xi n := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hcr, -⟩ :=
    cont_invariants hK hT ell hell j tau hj htau xi n hn
  rw [hcr]
  simp only [Finset.mem_Icc] at hn htau
  unfold continuationCredit
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Finset.sum_Icc_succ_top (by omega)]
  simp

theorem agree_main {K T : ℕ} [NeZero K] (hK : 2 ≤ K) (hT : K < T)
    (ell : LossTable K) (hell : validLoss T ell) (omega : RunSeed T)
    (j : ℕ) (hj : j ∈ Finset.Icc 1 T) :
    (∀ xi : EpochSeed T, epochStart (run ell (Function.update omega (timeKey T j) xi)) j =
        epochStart (run ell omega) j) ∧
      (epochStart (run ell omega) j ≤ T →
        epochRounds (run ell omega) j = Finset.Icc (epochStart (run ell omega) j)
          (rho ell j (epochStart (run ell omega) j) (omega (timeKey T j))) ∧
        ∀ t ∈ epochRounds (run ell omega) j,
          run ell omega t = cont ell j (epochStart (run ell omega) j) (omega (timeKey T j)) t) := by
  have hT1 : 1 ≤ T := by omega
  have hj' := Finset.mem_Icc.mp hj
  set tau := epochStart (run ell omega) j with htau_def
  clear_value tau
  have htmem : tau ≤ T → tau ∈ epochRounds (run ell omega) j := fun h => by
    rw [htau_def] at h ⊢; exact epochStart_mem h
  have htle : ∀ t, t ∈ epochRounds (run ell omega) j → tau ≤ t := fun t h => by
    rw [htau_def]; exact epochStart_le_of_mem h
  -- rounds before tau have label ≠ j
  have hbefore : ∀ t, 1 ≤ t → t < tau → t ≤ T → lab ell omega t ≠ j := by
    intro t h1 h2 h3 hc
    have : t ∈ epochRounds (run ell omega) j := (mem_epochRounds_run ell omega j t).mpr ⟨⟨h1, h3⟩, hc⟩
    have := epochStart_le_of_mem this
    omega
  have htau1 : 1 ≤ tau := by
    rw [htau_def]; unfold epochStart
    split_ifs with hne
    · have := Finset.min'_mem _ hne
      exact ((mem_epochRounds_run ell omega j _).mp this).1.1
    · omega
  refine ⟨?_, ?_⟩
  · -- independence of the start round from omega_j
    intro xi
    set omega' := Function.update omega (timeKey T j) xi with homega'
    have hRS : ∀ n, n + 1 ≤ tau → RS ell omega' n = RS ell omega n := by
      intro n
      induction n with
      | zero => intro _; rfl
      | succ n ih =>
        intro hn
        have ihn := ih (by omega)
        have hRC : RC ell omega' n = RC ell omega n := by
          show choose (RS ell omega' n) (n + 1) (omega' (timeKey T (RS ell omega' n).epoch)) =
            choose (RS ell omega n) (n + 1) (omega (timeKey T (RS ell omega n).epoch))
          rw [ihn]
          have hne : lab ell omega (n + 1) ≠ j := hbefore (n + 1) (by omega) (by omega) (by
            have : tau ≤ T + 1 := by
              rw [htau_def]; unfold epochStart; split_ifs with hne
              · have := Finset.min'_mem _ hne
                have := ((mem_epochRounds_run ell omega j _).mp this).1.2
                omega
              · omega
            omega)
          rw [lab_eq] at hne
          simp only [Nat.add_sub_cancel] at hne
          have hb := RS_epoch_bounds ell omega hT1 n
          have hk : timeKey T (RS ell omega n).epoch ≠ timeKey T j := fun h =>
            hne (timeKey_inj hb.2.2 hj'.2 h)
          rw [homega', Function.update_of_ne hk]
        rw [RS_succ, RS_succ, hRC]
    have hlab : ∀ t, t ≤ tau → lab ell omega' t = lab ell omega t := by
      intro t ht
      rw [lab_eq, lab_eq, hRS (t - 1) (by omega)]
    have hmem' : ∀ t, t ≤ tau → (t ∈ epochRounds (run ell omega') j ↔
        t ∈ epochRounds (run ell omega) j) := by
      intro t ht
      rw [mem_epochRounds_run, mem_epochRounds_run, hlab t ht]
    by_cases hreach : tau ≤ T
    · have htm : tau ∈ epochRounds (run ell omega) j := htmem hreach
      have htm' : tau ∈ epochRounds (run ell omega') j := (hmem' tau le_rfl).mpr htm
      have hle := epochStart_le_of_mem htm'
      have hmem2 := epochStart_mem (le_trans hle hreach)
      by_contra hne
      have hlt : epochStart (run ell omega') j < tau := lt_of_le_of_ne hle hne
      have := (hmem' _ hlt.le).mp hmem2
      have := epochStart_le_of_mem this
      omega
    · have hempty : ¬ (epochRounds (run ell omega') j).Nonempty := by
        rintro ⟨t, ht⟩
        have ht' := (mem_epochRounds_run ell omega' j t).mp ht
        have := (hmem' t (by omega)).mp ht
        exact hreach (le_trans (htle t this) ht'.1.2)
      have hempty0 : ¬ (epochRounds (run ell omega) j).Nonempty := by
        rintro ⟨t, ht⟩
        exact hreach (le_trans (htle t ht) ((mem_epochRounds_run ell omega j t).mp ht).1.2)
      rw [htau_def]
      unfold epochStart
      rw [dif_neg hempty, dif_neg hempty0]
  · intro hreach
    set xi := omega (timeKey T j) with hxi
    clear_value xi
    have htauT : tau ∈ Finset.Icc 1 T := Finset.mem_Icc.mpr ⟨htau1, hreach⟩
    obtain ⟨hr1, hr2, hr3, hr4⟩ := rho_facts ell j tau xi hreach
    set r := rho ell j tau xi with hr
    clear_value r
    -- the run state just before tau is the initial state of epoch j
    have hlabtau : lab ell omega tau = j :=
      ((mem_epochRounds_run ell omega j tau).mp (htmem hreach)).2
    have hA : RS ell omega (tau - 1) = initial K T j := by
      rw [lab_eq] at hlabtau
      rcases Nat.lt_or_ge tau 2 with h2 | h2
      · have : tau - 1 = 0 := by omega
        rw [this] at hlabtau ⊢
        have h0 : (RS ell omega 0).epoch = 1 := rfl
        have hj1 : j = 1 := by rw [← hlabtau, h0]
        rw [RS_zero, hj1]
      · obtain ⟨m, hm⟩ : ∃ m, tau - 1 = m + 1 := ⟨tau - 2, by omega⟩
        rw [hm] at hlabtau ⊢
        rcases RS_step ell omega m with h | h
        · exfalso
          apply hbefore (m + 1) (by omega) (by omega) (by omega)
          rw [lab_eq]; simp only [Nat.add_sub_cancel]; rw [← h.1]; exact hlabtau
        · rw [h.1]; congr 1
          rw [h.1] at hlabtau; exact hlabtau
    -- run states agree with continuation states on [tau-1, r-1]
    have hB : ∀ m, tau - 1 ≤ m → m ≤ r - 1 → RS ell omega m = Sc ell xi j tau m := by
      intro m hm1
      induction m, hm1 using Nat.le_induction with
      | base => intro _; rw [hA, Sc_pre ell xi j tau (tau - 1) (by omega)]
      | succ m hm ih =>
        intro hm2
        have ihm := ih (by omega)
        have hRC : RC ell omega m = cont ell j tau xi (m + 1) := by
          show choose (RS ell omega m) (m + 1) (omega (timeKey T (RS ell omega m).epoch)) = _
          rw [ihm, Sc_epoch, cont_eq_choose, hxi]; rfl
        rw [RS_succ, hRC, Sc_succ_ge ell xi j tau m (by omega)]
        have hnc := cont_newCredit hK hT ell hell j tau hj htauT xi (m + 1)
          (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        have hcond : ¬ (true = true ∧ 4 * (K : ℝ) * T * eta K T
            (cont ell j tau xi (m + 1)).state.epoch ≤
            (cont ell j tau xi (m + 1)).state.credit + creditSample (cont ell j tau xi (m + 1))
              (ell (m + 1) (cont ell j tau xi (m + 1)).arm) ∧ m + 1 < T) := by
          rintro ⟨-, hc, -⟩
          have hep : (cont ell j tau xi (m + 1)).state.epoch = j := Sc_epoch ell xi j tau m
          rw [hep, hnc] at hc
          exact hr3 (m + 1) (by omega) (by omega) hc
        exact (Run_update_norestart _ _ _ _ hcond).2.2
    have hrun : ∀ t, tau ≤ t → t ≤ r → run ell omega t = cont ell j tau xi t := by
      intro t h1 h2
      obtain ⟨m, rfl⟩ : ∃ m, t = m + 1 := ⟨t - 1, by omega⟩
      rw [run_eq]
      show choose (RS ell omega m) (m + 1) (omega (timeKey T (RS ell omega m).epoch)) = _
      rw [hB m (by omega) (by omega), Sc_epoch, cont_eq_choose, hxi]; rfl
    have hlabin : ∀ t, tau ≤ t → t ≤ r → lab ell omega t = j := by
      intro t h1 h2
      show (run ell omega t).state.epoch = j
      rw [hrun t h1 h2, cont_eq_choose]
      exact Sc_epoch ell xi j tau (t - 1)
    have hafter : ∀ t, r < t → t ≤ T → lab ell omega t ≠ j := by
      intro t h1 h2
      have hrT : r < T := by omega
      obtain ⟨m, hm⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
      have hRC : RC ell omega m = cont ell j tau xi r := by
        have := hrun r hr1 le_rfl
        rw [hm] at this
        rw [hm]
        exact (run_eq ell omega m).symm.trans this
      have hnc := cont_newCredit hK hT ell hell j tau hj htauT xi r
        (Finset.mem_Icc.mpr ⟨hr1, hr2⟩)
      have hep : (cont ell j tau xi r).state.epoch = j := by
        rw [cont_eq_choose]; exact Sc_epoch ell xi j tau (r - 1)
      have hRSr : RS ell omega r = initial K T (j + 1) := by
        have hcond : true = true ∧ 4 * (K : ℝ) * T * eta K T (cont ell j tau xi r).state.epoch ≤
            (cont ell j tau xi r).state.credit + creditSample (cont ell j tau xi r)
              (ell r (cont ell j tau xi r).arm) ∧ r < T := by
          refine ⟨rfl, ?_, hrT⟩
          rw [hep, hnc]; exact hr4 hrT
        have h1 : RS ell omega (m + 1) = update true (m + 1) (RC ell omega m)
            (ell (m + 1) (RC ell omega m).arm) := RS_succ ell omega m
        rw [← hm, hRC] at h1
        rw [h1, Run_update_restart _ _ _ _ hcond, hep]
      have := RS_epoch_mono ell omega (show r ≤ t - 1 by omega)
      rw [hRSr] at this
      rw [lab_eq]
      have h' : (initial K T (j + 1)).epoch = j + 1 := rfl
      omega
    have hset : epochRounds (run ell omega) j = Finset.Icc tau r := by
      ext t
      rw [mem_epochRounds_run, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        by_cases hlt : t < tau
        · exact absurd h3 (hbefore t h1 hlt h2)
        by_cases hgt : r < t
        · exact absurd h3 (hafter t hgt h2)
        omega
      · rintro ⟨h1, h2⟩
        exact ⟨⟨by omega, by omega⟩, hlabin t h1 h2⟩
    refine ⟨hset, ?_⟩
    intro t ht
    rw [hset, Finset.mem_Icc] at ht
    exact hrun t ht.1 ht.2

end SwitchingRegret.Dyadic.Run

end

open SwitchingRegret.Dyadic

theorem solution {K T : ℕ} [NeZero K] (hK : 2 ≤ K) (hT : K < T)
    (ell : LossTable K) (hell : validLoss T ell) (omega : RunSeed T)
    (j : ℕ) (hj : j ∈ Finset.Icc 1 T) :
    (∀ xi : EpochSeed T, epochStart (run ell (Function.update omega (timeKey T j) xi)) j =
        epochStart (run ell omega) j) ∧
      (epochStart (run ell omega) j ≤ T →
        epochRounds (run ell omega) j = Finset.Icc (epochStart (run ell omega) j)
          (rho ell j (epochStart (run ell omega) j) (omega (timeKey T j))) ∧
        ∀ t ∈ epochRounds (run ell omega) j,
          run ell omega t = cont ell j (epochStart (run ell omega) j) (omega (timeKey T j)) t) :=
  SwitchingRegret.Dyadic.Run.agree_main hK hT ell hell omega j hj
