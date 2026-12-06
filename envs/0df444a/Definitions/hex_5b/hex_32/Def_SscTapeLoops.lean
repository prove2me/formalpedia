-- Prove2me | Definitions.hex_5b.hex_32.Def_SscTapeLoops
-- name    : SscTapeLoops
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:24:19.832139+00:00
-- url     : https://prove2.me/theorems/5b32661a-a6ae-5637-8cdf-e99d4c3cd65b
-- title:
--   Uniform bounds for physical loops
-- statement:
--   Combine runs along a sequence of flagged states, and change the polynomial size parameter without changing the trace.

import Definitions.hex_66.hex_5f.Def_SscTapeTaskWord

namespace Ssc.TapeTask

open WordCode WordFunction StackCode

theorem rescale {P : Program} {d e B u : ℕ} {s t} (h : Executes P d (B^e) u s t) :
    Executes P (e*d) B u s t := by
  simpa only [Executes,pow_mul] using h

theorem charge {P : Program} {d e B u v : ℕ} {s t} (h : Executes P d B u s t)
    (positive : 1≤B) (billed : u≤B^e*v) : Executes P (d+e) B v s t := by
  obtain ⟨k,paid,run⟩ := h
  have bound : B^d*u≤B^(d+e)*v := by rw [pow_add,Nat.mul_assoc]; exact Nat.mul_le_mul_left _ billed
  exact ⟨k,paid.trans bound,Workflow.widen _ run (Nat.pow_le_pow_right positive (Nat.le_add_right ..))⟩

theorem flags (b : Bool) : (if b then [true] else ([]:List Bool))≠[] ↔ b=true := by cases b <;> simp

theorem rounds {P d B fee} (s : ℕ→State) (n : ℕ) (positive : 0<n) (big : 2≤B)
    (once : ∀j<n,Executes P d B fee (s j) (s (j+1)))
    (open_ : ∀j,0<j → j<n → s j 2≠[]) (closed : s n 2=[]) :
    Executes (loop P) (d+1) B (n*fee) (s 0) (s n) := by
  have walk (k j : ℕ) (limit : j+(k+1)=n) : Walk P d B (s j) (s n) ((k+1)*fee) := by
    induction k generalizing j with
    | zero =>
      have final_ : j+1=n := by omega
      have h := once j (by omega)
      rw [final_] at h
      simpa using Walk.last h closed
    | succ k ih =>
      have go := open_ (j+1) (by omega) (by omega)
      have path := Walk.next (once j (by omega)) go (ih (j+1) (by omega))
      simpa only [Nat.succ_mul,Nat.add_comm fee] using path
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt positive)
  apply repeatRun big
  simpa only [show k+1=n from hk.symm] using walk k 0 (by omega)

end Ssc.TapeTask


