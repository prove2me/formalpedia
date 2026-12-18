-- Prove2me | solution 1 for SmallBufferQueues.busy_period_packet_decrease
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T21:56:12.063091+00:00
-- url     : https://prove2.me/submissions/89173c35-9e0f-4561-843c-7325dd945a82

import Definitions.hex_4e.hex_dc.Def_SmallBufferQueues_goodPeriod
import Theorems.hex_be.hex_39.Thm_SmallBufferQueues_step_packet_balance

open SmallBufferQueues Classical

private lemma count_eq {l : ℕ} {P : ℕ → Prop} [DecidablePred P] :
    (((Finset.range l).filter P).card : ℝ) =
      ∑ u ∈ Finset.range l, (if P u then 1 else 0 : ℝ) := by
  simp

theorem solution {n m : ℕ} (S : System n m) (π : Policy n m) (x : State n m)
    (ω : ℕ → Noise n m) (s T : ℕ) (δ : ℝ) (hg : goodPeriod S π x s T δ ω)
    (hw : ∀ j, (T : ℝ)/2 ≤ ((Finset.range T).filter fun u =>
      busy S (traj S π x ω (s+u)) (ω (s+u)) (choices S π ω (s+u)) j).card) :
    ((traj S π x ω (s+T)).packets : ℝ) - (traj S π x ω s).packets ≤
      ((∑ i, S.lam i) - (∑ j, S.mu j)/2 + (n+m : ℕ)*δ)*T := by
  let arr := fun u (i : Fin n) => (if arrives S (ω (s+u)) i then 1 else 0 : ℝ)
  let svc := fun u (j : Fin m) => (if busy S (traj S π x ω (s+u)) (ω (s+u)) (choices S π ω (s+u)) j ∧
    served S (ω (s+u)) j then 1 else 0 : ℝ)
  let P := fun u => ((traj S π x ω (s+u)).packets : ℝ)
  have eqn u : P (u+1) + ∑ j, svc u j = P u + ∑ i, arr u i := by
    have eq := step_packet_balance S (traj S π x ω (s+u)) (ω (s+u)) (choices S π ω (s+u))
    dsimp only [P,arr,svc,busy]
    rw [← Nat.add_assoc,traj]
    exact_mod_cast eq
  have total (v : ℕ) : P v + ∑ u ∈ Finset.range v, ∑ j, svc u j =
      P 0 + ∑ u ∈ Finset.range v, ∑ i, arr u i := by
    induction v with
    | zero => simp
    | succ u ih => rw [Finset.sum_range_succ, Finset.sum_range_succ]; linarith [eqn u]
  have ha i : ∑ u ∈ Finset.range T, arr u i ≤ S.lam i*T+δ*T := by
    simpa only [arr,Nat.add_zero,count_eq] using hg.1 i 0 T (by omega)
  have hs j : (S.mu j/2-δ)*T ≤ ∑ u ∈ Finset.range T, svc u j := by
    simpa only [svc,count_eq] using hg.2.1 j (hw j)
  have has := Finset.sum_le_sum (s := Finset.univ) fun i _ => ha i
  have hss := Finset.sum_le_sum (s := Finset.univ) fun j _ => hs j
  rw [Finset.sum_comm] at has
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.range T)] at hss
  simp only [Finset.sum_add_distrib,← Finset.sum_mul,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at has
  simp only [← Finset.sum_mul,Finset.sum_sub_distrib,← Finset.sum_div,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hss
  change P T - P 0 ≤ _
  push_cast
  linarith [total T]
