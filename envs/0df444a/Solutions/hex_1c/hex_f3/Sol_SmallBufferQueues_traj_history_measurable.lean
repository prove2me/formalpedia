-- Prove2me | solution 1 for SmallBufferQueues.traj_history_measurable
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T21:51:04.283346+00:00
-- url     : https://prove2.me/submissions/a153148c-6b6a-47ec-9b2b-e07f86536bb7

import Definitions.hex_d5.hex_2e.Def_SmallBufferQueues_HasLowRegretWHP

open SmallBufferQueues MeasureTheory
open scoped unitInterval

private theorem coord {n m t u : ℕ} (h : u < t) :
    Measurable[history n m t] (fun ω : ℕ → Noise n m => ω u) := by
  apply Measurable.of_comap_le
  exact le_iSup_of_le u (le_iSup_of_le (Finset.mem_range.mpr h) le_rfl)

private theorem historyMono {n m s t : ℕ} (h : s ≤ t) : history n m s ≤ history n m t := by
  refine iSup_le fun k => iSup_le fun hk => ?_
  exact (coord (lt_of_lt_of_le (Finset.mem_range.mp hk) h)).comap_le

private theorem boolMeas {Ω : Type} [MeasurableSpace Ω] {P : Ω → Prop} [DecidablePred P]
    (h : MeasurableSet {ω | P ω}) : Measurable (fun ω => decide (P ω)) := by
  apply measurable_to_bool
  simpa [Set.preimage,Set.ofPred_mem_eq] using h

theorem solution {n m : ℕ} (S : System n m) (π : Policy n m) (hπ : π.IsMeasurable)
    (x : State n m) (t : ℕ) :
    (∀ i, Measurable[history n m t] (fun ω => (traj S π x ω t).queue i)) ∧
    (∀ j, Measurable[history n m t] (fun ω => (traj S π x ω t).buf j)) := by
  classical
  induction t with
  | zero =>
    simp only [traj]; exact ⟨fun _ => measurable_const, fun _ => measurable_const⟩
  | succ t ih =>
    let Ω := ℕ → Noise n m
    let _ : MeasurableSpace Ω := history n m (t+1)
    have noise : Measurable (fun ω : Ω => ω t) := coord (Nat.lt_succ_self t)
    have U (c) : Measurable (fun ω : Ω => ((ω t c : I) : ℝ)) :=
      measurable_subtype_coe.comp ((measurable_pi_apply c).comp noise)
    have arr i : Measurable (fun ω : Ω => arrivalVec S (ω t) i) :=
      boolMeas (measurableSet_lt (U _) measurable_const)
    have ch : Measurable (fun ω : Ω => choices S π ω t) := by
      let inp := fun ω : Ω => ((fun k : Fin t => ω k), arrivalVec S (ω t), (ω t).privU)
      change Measurable ((fun z => π.choose t z.1 z.2.1 z.2.2) ∘ inp)
      apply (hπ t).comp
      unfold inp
      apply Measurable.prodMk
      · exact measurable_pi_lambda _ fun k => coord (by omega)
      · exact (measurable_pi_lambda _ arr).prodMk (measurable_pi_lambda _ fun i =>
          (measurable_pi_apply _).comp noise)
    have q (i) : Measurable (fun ω : Ω => (traj S π x ω t).queue i) :=
      (ih.1 i).mono (historyMono (Nat.le_succ t)) le_rfl
    have b (j) : Measurable (fun ω : Ω => (traj S π x ω t).buf j) :=
      (ih.2 j).mono (historyMono (Nat.le_succ t)) le_rfl
    have aa (i) : Measurable (fun ω : Ω => afterArrival S (traj S π x ω t) (ω t) i) :=
      (q i).add (Measurable.ite (measurableSet_lt (U _) measurable_const) measurable_const measurable_const)
    have send (i) : MeasurableSet {ω : Ω | sends S (traj S π x ω t) (ω t) i} :=
      measurableSet_lt measurable_const (aa i)
    have beat (j i l) : MeasurableSet {ω : Ω | beats (ω t) j i l} := by
      unfold beats
      by_cases hi : i < l
      · simpa [hi, Noise.prioU, Set.ofPred_or] using (measurableSet_lt (U _) (U _)).union (measurableSet_eq_fun (U _) (U _))
      · simpa [hi, Noise.prioU] using measurableSet_lt (U _) (U _)
    have acceptAt (i j) : MeasurableSet {ω : Ω | wouldAccept S (traj S π x ω t) (ω t) (choices S π ω t) i j} := by
      refine (send i).inter ((measurableSet_eq_fun (b j) measurable_const).inter ?_)
      apply Measurable.setOf
      apply Measurable.forall
      intro l
      apply measurable_const.imp
      apply (measurableSet_setOfPred.mp (send l)).imp
      apply (measurableSet_setOfPred.mp (measurableSet_eq_fun ((measurable_pi_apply l).comp ch) measurable_const)).imp
      exact measurableSet_setOfPred.mp (beat j i l)
    have ac (i) : MeasurableSet {ω : Ω | accepted S (traj S π x ω t) (ω t) (choices S π ω t) i} := by
      have he : {ω : Ω | accepted S (traj S π x ω t) (ω t) (choices S π ω t) i} =
          ⋃ j, {ω : Ω | choices S π ω t i = j} ∩ {ω | wouldAccept S (traj S π x ω t) (ω t) (choices S π ω t) i j} := by
        ext; simp [accepted]
      rw [he]
      exact MeasurableSet.iUnion fun j => (measurableSet_eq_fun ((measurable_pi_apply i).comp ch) measurable_const).inter (acceptAt i j)
    constructor
    · intro i
      exact (aa i).sub (Measurable.ite (ac i) measurable_const measurable_const)
    · intro j
      have has : MeasurableSet {ω : Ω | ∃ i, accepted S (traj S π x ω t) (ω t) (choices S π ω t) i ∧ choices S π ω t i = j} := by
        simp only [Set.ofPred_exists]
        exact MeasurableSet.iUnion fun i => (ac i).inter (measurableSet_eq_fun ((measurable_pi_apply i).comp ch) measurable_const)
      have serv : MeasurableSet {ω : Ω | served S (ω t) j} := measurableSet_lt (U _) measurable_const
      let F : Bool × Bool × Bool → Bool := fun v => (v.1 || v.2.1) && !v.2.2
      exact (measurable_of_countable F).comp ((b j).prodMk ((boolMeas has).prodMk (boolMeas serv)))
