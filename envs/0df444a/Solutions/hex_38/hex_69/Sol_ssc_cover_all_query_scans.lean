-- Prove2me | solution 1 for ssc_cover_all_query_scans
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:56:50.468693+00:00
-- url     : https://prove2.me/submissions/3a1bb05e-6139-4a7f-ab92-571a3e6c9206

import Definitions.hex_ed.hex_ef.Def_SscCoverOracle
import Theorems.hex_5a.hex_50.Thm_ssc_cover_subset_counter
private theorem sumBound {A : Type} (xs : List A) (f : A→ℕ) {v : ℕ} (bound : ∀ x∈xs, f x ≤ v) :
    (xs.map f).sum ≤ xs.length*v := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have head := bound x (by simp)
    have tail := ih (fun y hy => bound y (List.mem_cons_of_mem _ hy))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    omega

theorem solution {n m k ell : ℕ} (sets : Fin m→Finset (Fin n)) (S : Finset (Fin m))
    (size : S.card ≤ ell) (arity : ∀ j∈S, (sets j).card ≤ k) :
    let q := Ssc.CoverOracle.queryWindows sets S
    q.length=m+S.card ∧ (∀ W∈q, W.card ≤ k*ell) ∧
    ∃ cost : Finset (Fin n)→ℕ,
      (∀ W∈q, Ssc.HaltsUsing Ssc.assignmentCounter (Ssc.counterInput W.card) (fun b=>b=[]) (cost W) (W.card+2)) ∧
      (q.map cost).sum≤(m+S.card)*((3*(k*ell)+4)*2^(k*ell)+1) := by
  classical
  let X := Ssc.covered sets S
  let qs := Ssc.CoverOracle.queryWindows sets S
  have unionBound : X.card ≤ k*ell := by
    have sum := Finset.sum_le_sum arity
    calc
      X.card ≤ S.sum (fun i=>(sets i).card) := Finset.card_biUnion_le
      _ ≤ S.sum (fun _=>k) := sum
      _ = k*S.card := by simp [Nat.mul_comm]
      _ ≤ _ := Nat.mul_le_mul_left _ size
  have len : qs.length=m+S.card := by simp [qs,Ssc.CoverOracle.queryWindows,Nat.add_comm]
  have dom (W) (hw : W∈qs) : W.card ≤ k*ell := by
    apply (show W.card ≤ X.card from ?_).trans unionBound
    rcases List.mem_append.mp hw with small | large
    · obtain rfl := (List.mem_replicate.mp small).2
      exact le_rfl
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp large
      exact Finset.card_le_card Finset.sdiff_subset
  let runs := fun W : Finset (Fin n) => (ssc_cover_subset_counter W).2
  let cost := fun W => (runs W).choose
  have cap (W) (hw : W∈qs) : cost W≤(3*(k*ell)+4)*2^(k*ell)+1 := by
    apply (runs W).choose_spec.1.trans
    gcongr <;> first | exact dom W hw | decide
  refine ⟨len,dom,cost,fun W _=>(runs W).choose_spec.2,?_⟩
  have total := sumBound qs cost cap
  rw [len] at total
  exact total
