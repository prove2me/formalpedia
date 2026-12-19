-- Prove2me | solution 1 for P03_SingularTrace
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-18T21:44:30.439303+00:00
-- url     : https://prove2.me/submissions/7f52889c-a975-4638-89be-5acbf1ee6633

import Definitions.hex_b7.hex_b4.Def_P03_SingularTraceModel

namespace P13A.P03

theorem singular_pair_trace (m : M)
    (h : det m = false) (hi : det (add m I) = false) : tr m = true := by
  obtain ⟨a,b,c,d⟩ := m
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp_all [det, tr, add, I, Bool.xor]

theorem trace_add (m n : M) : tr (add m n) = (tr m ^^ tr n) := by
  obtain ⟨a,b,c,d⟩ := m
  obtain ⟨p,q,r,s⟩ := n
  cases a <;> cases d <;> cases p <;> cases s <;> rfl

theorem fold_trace (xs : List M) (h : ∀ m ∈ xs, singularPair m) (acc : M) :
    tr (xs.foldl add acc) = true ↔ (xs.length + (tr acc).toNat) % 2 = 1 := by
  induction xs generalizing acc with
  | nil => cases ht : tr acc <;> simp [ht]
  | cons m xs ih =>
    have hm := h m (by simp)
    have tail : ∀ n ∈ xs, singularPair n := fun n hn => h n (List.mem_cons_of_mem _ hn)
    rw [List.foldl_cons, ih tail, trace_add, singular_pair_trace m hm.1 hm.2, List.length_cons]
    cases tr acc <;> simp <;> omega

end P13A.P03

open P13A.P03

theorem solution : SingularTraceStatement := by
  have parity (xs : List M) (h : ∀ m ∈ xs, singularPair m) :
      tr (matrixSum xs) = true ↔ xs.length % 2 = 1 := by
    simpa [matrixSum, tr, Z] using fold_trace xs h Z
  have nonzero (xs : List M) (h : ∀ m ∈ xs, singularPair m) (odd : xs.length % 2 = 1) :
      matrixSum xs ≠ Z := by
    intro hz
    have ht := (parity xs h).mpr odd
    rw [hz] at ht
    contradiction
  refine ⟨fun m h => singular_pair_trace m h.1 h.2, fun xs h => ⟨parity xs h, nonzero xs h⟩, ?_⟩
  intro x y z hx hy hz
  have hall : ∀ m ∈ [x,y,z], singularPair m := by simp [hx, hy, hz]
  have h := nonzero [x,y,z] hall (by simp)
  have zx : add Z x = x := by cases x; simp [Z, add]
  simpa only [matrixSum, List.foldl_cons, List.foldl_nil, zx] using h

#print axioms singular_pair_trace
#print axioms trace_add
#print axioms fold_trace
#print axioms solution
