-- Prove2me | solution 1 for SwitchingRegret.Dyadic.trajectory_round_local
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T18:15:35.982919+00:00
-- url     : https://prove2.me/submissions/385a0097-3dd6-4738-92cc-2b101c39f5c1

import Definitions.hex_16.hex_56.Def_SwitchingRegret_Dyadic_Continuation

open MeasureTheory

namespace SwitchingRegret.Dyadic.Loc
open SwitchingRegret.Dyadic

variable {K T : ℕ}

theorem Loc_launch_congr (s : State K T) (t : ℕ) (xi xi' : EpochSeed T)
    (hr : ∀ J, rateSeed xi J = rateSeed xi' J) : launch s t xi = launch s t xi' := by
  unfold launch intervalRate
  simp only [hr]

theorem Loc_choose_congr_pm [NeZero K] (s : State K T) (t : ℕ) (xi xi' : EpochSeed T)
    (hm : mainRound xi t = mainRound xi' t) (hr : ∀ J, rateSeed xi J = rateSeed xi' J) :
    (choose s t xi).state = (choose s t xi').state ∧ (choose s t xi).main = (choose s t xi').main ∧
      (choose s t xi).p = (choose s t xi').p := by
  have hl := Loc_launch_congr s t xi xi' hr
  refine ⟨?_, ?_, ?_⟩
  · show launch s t xi = launch s t xi'
    exact hl
  · show mainRound xi t = mainRound xi' t
    exact hm
  · simp only [choose, hl, hm]

theorem Loc_choose_congr [NeZero K] (s : State K T) (t : ℕ) (xi xi' : EpochSeed T)
    (hm : mainRound xi t = mainRound xi' t) (hms : mainSeed xi t = mainSeed xi' t)
    (hcs : chalSeed xi t = chalSeed xi' t) (hr : ∀ J, rateSeed xi J = rateSeed xi' J) :
    choose s t xi = choose s t xi' := by
  have hl := Loc_launch_congr s t xi xi' hr
  simp only [choose, hl, hm, hms, hcs]

theorem Loc_stateAfter_succ [NeZero K] (ell : LossTable K) (seeds : ℕ → EpochSeed T)
    (restart : Bool) (tau j n : ℕ) :
    stateAfter ell seeds restart tau j (n + 1) =
      if n + 1 < tau then stateAfter ell seeds restart tau j n else
        update restart (n + 1)
          (choose (stateAfter ell seeds restart tau j n) (n + 1)
            (seeds (stateAfter ell seeds restart tau j n).epoch))
          (ell (n + 1) (choose (stateAfter ell seeds restart tau j n) (n + 1)
            (seeds (stateAfter ell seeds restart tau j n).epoch)).arm) := rfl

theorem Loc_timeKey_ne {m t : ℕ} (hm : m ≤ T) (ht : t ≤ T) (hne : m ≠ t) :
    timeKey T m ≠ timeKey T t := by
  intro h
  have := congrArg Fin.val h
  simp only [timeKey] at this
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
  exact hne this


theorem Loc_prefix_eq [NeZero K] (ell : LossTable K)
    (seeds seeds' : ℕ → EpochSeed T) (restart : Bool) (tau j t : ℕ) (ht : t ∈ Finset.Icc 1 T)
    (hagree : ∀ e (k : SeedKey T), k ≠ .inl (timeKey T t) → k ≠ .inr (.inl (timeKey T t)) →
      k ≠ .inr (.inr (.inl (timeKey T t))) → seeds e k = seeds' e k) :
    ∀ n, n + 1 ≤ t → stateAfter ell seeds restart tau j n = stateAfter ell seeds' restart tau j n := by
  have ht' := Finset.mem_Icc.mp ht
  have hrate : ∀ e J, rateSeed (seeds e) J = rateSeed (seeds' e) J := by
    intro e J
    exact hagree e _ (by simp) (by simp) (by simp)
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro hn
    rw [Loc_stateAfter_succ, Loc_stateAfter_succ, ih (by omega)]
    set s := stateAfter ell seeds' restart tau j n
    have hne : timeKey T (n + 1) ≠ timeKey T t := Loc_timeKey_ne (by omega) (by omega) (by omega)
    have hc : choose s (n + 1) (seeds s.epoch) = choose s (n + 1) (seeds' s.epoch) := by
      apply Loc_choose_congr
      · simp only [mainRound]
        rw [hagree _ _ (by simpa using hne) (by simp) (by simp)]
      · simp only [mainSeed]
        exact hagree _ _ (by simp) (by simpa using hne) (by simp)
      · simp only [chalSeed]
        exact hagree _ _ (by simp) (by simp) (by simpa using hne)
      · exact hrate _
    rw [hc]

theorem trajectory_round_local' [NeZero K] (ell : LossTable K)
    (seeds seeds' : ℕ → EpochSeed T) (restart : Bool) (tau j t : ℕ) (ht : t ∈ Finset.Icc 1 T)
    (hagree : ∀ e (k : SeedKey T), k ≠ .inl (timeKey T t) → k ≠ .inr (.inl (timeKey T t)) →
      k ≠ .inr (.inr (.inl (timeKey T t))) → seeds e k = seeds' e k) :
    (trajectory ell seeds restart tau j t).state = (trajectory ell seeds' restart tau j t).state ∧
      ((∀ e, seeds e (.inl (timeKey T t)) = seeds' e (.inl (timeKey T t))) →
        (trajectory ell seeds restart tau j t).main = (trajectory ell seeds' restart tau j t).main ∧
        (trajectory ell seeds restart tau j t).p = (trajectory ell seeds' restart tau j t).p) := by
  have ht' := Finset.mem_Icc.mp ht
  have hpre := Loc_prefix_eq ell seeds seeds' restart tau j t ht hagree (t - 1) (by omega)
  have hrate : ∀ e J, rateSeed (seeds e) J = rateSeed (seeds' e) J := by
    intro e J
    exact hagree e _ (by simp) (by simp) (by simp)
  simp only [trajectory]
  rw [hpre]
  set s := stateAfter ell seeds' restart tau j (t - 1)
  refine ⟨?_, ?_⟩
  · exact Loc_launch_congr s t _ _ (hrate _)
  · intro hr
    have hm : mainRound (seeds s.epoch) t = mainRound (seeds' s.epoch) t := by
      simp only [mainRound, hr]
    have h := Loc_choose_congr_pm s t _ _ hm (hrate _)
    exact ⟨h.2.1, h.2.2⟩


theorem Loc_epoch_false [NeZero K] (ell : LossTable K) (seeds : ℕ → EpochSeed T)
    (tau j : ℕ) : ∀ n, (stateAfter ell seeds false tau j n).epoch = j := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Loc_stateAfter_succ]
    split_ifs
    · exact ih
    · simp only [update]
      simpa [choose, launch] using ih

theorem Loc_update_false_q (t : ℕ) (c : Choice K T) (obs : ℝ) :
    (update false t c obs).q =
      if c.main then mainUpdate T c.state.q (mainEstimate c obs) (eta K T c.state.epoch)
      else c.state.q := by
  simp only [update]
  split_ifs <;> simp_all

theorem Loc_q_path [NeZero K] (ell : LossTable K) (j tau : ℕ) (xi xi' : EpochSeed T)
    (hroute : ∀ k, (xi (.inl k) < 1 / 2 ↔ xi' (.inl k) < 1 / 2))
    (hmain : ∀ k, xi (.inr (.inl k)) = xi' (.inr (.inl k))) :
    ∀ n, (stateAfter ell (fun _ => xi) false tau j n).q =
      (stateAfter ell (fun _ => xi') false tau j n).q := by
  have hmr : ∀ m, mainRound xi m = mainRound xi' m := by
    intro m; simp only [mainRound, hroute]
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Loc_stateAfter_succ, Loc_stateAfter_succ]
    split_ifs
    · exact ih
    · rw [Loc_update_false_q, Loc_update_false_q]
      have hst : ∀ (s : State K T) (x : EpochSeed T), (choose s (n + 1) x).state.q = s.q :=
        fun _ _ => rfl
      have hep : ∀ (s : State K T) (x : EpochSeed T), (choose s (n + 1) x).state.epoch = s.epoch :=
        fun _ _ => rfl
      have hmn : ∀ (s : State K T) (x : EpochSeed T), (choose s (n + 1) x).main = mainRound x (n + 1) :=
        fun _ _ => rfl
      rw [hst, hst, hep, hep, hmn, hmn, hmr, ih, Loc_epoch_false, Loc_epoch_false]
      split_ifs with hb
      · congr 1
        funext i
        have harm : (choose (stateAfter ell (fun _ => xi) false tau j n) (n + 1) xi).arm =
            (choose (stateAfter ell (fun _ => xi') false tau j n) (n + 1) xi').arm := by
          have h1 : (choose (stateAfter ell (fun _ => xi) false tau j n) (n + 1) xi).arm =
              sample (stateAfter ell (fun _ => xi) false tau j n).q (mainSeed xi (n + 1)) := by
            simp [choose, launch, hmr, hb]
          have h2 : (choose (stateAfter ell (fun _ => xi') false tau j n) (n + 1) xi').arm =
              sample (stateAfter ell (fun _ => xi') false tau j n).q (mainSeed xi' (n + 1)) := by
            simp [choose, launch, hb]
          rw [h1, h2, ih]
          simp only [mainSeed, hmain]
        simp only [mainEstimate, harm, hst, ih]
      · rfl

theorem cont_path_eq' [NeZero K] (ell : LossTable K) (j tau : ℕ) (xi xi' : EpochSeed T)
    (hroute : ∀ k, (xi (.inl k) < 1 / 2 ↔ xi' (.inl k) < 1 / 2))
    (hmain : ∀ k, xi (.inr (.inl k)) = xi' (.inr (.inl k))) (t : ℕ) :
    ((cont ell j tau xi t).state.q = (cont ell j tau xi' t).state.q ∧
      (cont ell j tau xi t).main = (cont ell j tau xi' t).main) ∧
      ((∀ k, xi (.inr k) = xi' (.inr k)) → cont ell j tau xi t = cont ell j tau xi' t) := by
  have hmr : ∀ m, mainRound xi m = mainRound xi' m := by
    intro m; simp only [mainRound, hroute]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · show (stateAfter ell (fun _ => xi) false tau j (t - 1)).q =
      (stateAfter ell (fun _ => xi') false tau j (t - 1)).q
    exact Loc_q_path ell j tau xi xi' hroute hmain (t - 1)
  · show mainRound xi t = mainRound xi' t
    exact hmr t
  · intro hr
    have hcc : ∀ (s : State K T) m, choose s m xi = choose s m xi' := by
      intro s m
      apply Loc_choose_congr _ _ _ _ (hmr m)
      · simp only [mainSeed, hr]
      · simp only [chalSeed, hr]
      · intro J; simp only [rateSeed, hr]
    have hst : ∀ n, stateAfter ell (fun _ => xi) false tau j n =
        stateAfter ell (fun _ => xi') false tau j n := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [Loc_stateAfter_succ, Loc_stateAfter_succ, ih, hcc]
    simp only [cont, trajectory]
    rw [hst, hcc]

end SwitchingRegret.Dyadic.Loc

open SwitchingRegret.Dyadic

theorem solution {K T : ℕ} [NeZero K] (ell : LossTable K)
    (seeds seeds' : ℕ → EpochSeed T) (restart : Bool) (tau j t : ℕ) (ht : t ∈ Finset.Icc 1 T)
    (hagree : ∀ e (k : SeedKey T), k ≠ .inl (timeKey T t) → k ≠ .inr (.inl (timeKey T t)) →
      k ≠ .inr (.inr (.inl (timeKey T t))) → seeds e k = seeds' e k) :
    (trajectory ell seeds restart tau j t).state = (trajectory ell seeds' restart tau j t).state ∧
      ((∀ e, seeds e (.inl (timeKey T t)) = seeds' e (.inl (timeKey T t))) →
        (trajectory ell seeds restart tau j t).main = (trajectory ell seeds' restart tau j t).main ∧
        (trajectory ell seeds restart tau j t).p = (trajectory ell seeds' restart tau j t).p) :=
  SwitchingRegret.Dyadic.Loc.trajectory_round_local' ell seeds seeds' restart tau j t ht hagree
