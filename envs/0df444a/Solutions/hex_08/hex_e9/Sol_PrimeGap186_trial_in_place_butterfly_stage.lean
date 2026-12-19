-- Prove2me | solution 1 for PrimeGap186.trial_in_place_butterfly_stage
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T15:28:55.29823+00:00
-- url     : https://prove2.me/submissions/edca4f3e-b7eb-46b9-b827-b89617c73733

import Mathlib
import Definitions.hex_96.hex_42.Def_PrimeGaps186Defs
open MeasureTheory Set PrimeGap186
set_option maxHeartbeats 1500000 in
theorem solution {R : Type} (d count : ℕ) (hd : 0 < d)
    (op : ℕ → R → R → R × R) (a : ℕ → R) :
    let pos := fun k : ℕ => 2*d*(k/d)+k%d
    let write := fun (z : ℕ → R) (k : ℕ) =>
      let p := pos k
      let v := op (k%d) (z p) (z (p+d))
      fun i => if i = p then v.1 else if i = p+d then v.2 else z i
    let out := (List.range count).foldl write a
    ∀ b j : ℕ, j < d → d*b+j < count →
      let p := 2*d*b+j
      (out p, out (p+d)) = op j (a p) (a (p+d)) := by
  intro pos write out
  let addr := fun i : ℕ => d*(i/(2*d))+i%d
  have decode (k : ℕ) : addr (pos k) = k ∧ addr (pos k+d) = k := by
    have hm := Nat.mod_lt k hd
    have h (j : ℕ) (hj : j < 2*d) : addr (2*d*(k/d)+j) = d*(k/d)+j%d := by
      unfold addr
      rw [Nat.mul_add_div (by omega : 2*d > 0),Nat.div_eq_of_lt hj,Nat.add_zero,
        show 2*d*(k/d) = d*(2*(k/d)) by ring,Nat.mul_add_mod]
    unfold pos
    rw [h _ (by omega),Nat.mod_eq_of_lt hm, Nat.div_add_mod,add_assoc,
      h _ (by omega), Nat.add_mod_right,Nat.mod_eq_of_lt hm,Nat.div_add_mod]
    exact ⟨rfl,rfl⟩
  let z := fun n => (List.range n).foldl write a
  have pair (n k : ℕ) :
      (z n (pos k),z n (pos k+d)) =
      if k < n then op (k%d) (a (pos k)) (a (pos k+d)) else (a (pos k),a (pos k+d)) := by
    induction n with
    | zero => simp [z]
    | succ n ih =>
      have step : z (n+1) = write (z n) n := by
        simp [z,List.range_succ]
      rw [step]
      by_cases he : k = n
      · subst k
        rw [if_neg (Nat.lt_irrefl n),Prod.mk.injEq] at ih
        simp [write,hd.ne',ih.1,ih.2]
      · have neq (i j : ℕ) (hi : addr i = k) (hj : addr j = n) : i ≠ j :=
          fun e => he (hi.symm.trans ((congrArg addr e).trans hj))
        obtain ⟨a1,a2⟩ := decode k
        obtain ⟨b1,b2⟩ := decode n
        simp only [write, if_neg (neq _ _ a1 b1), if_neg (neq _ _ a1 b2),
          if_neg (neq _ _ a2 b1), if_neg (neq _ _ a2 b2)]
        simp only [ih,show k < n+1 ↔ k < n by omega]
  intro b j hj hk p
  have h := pair count (d*b+j)
  have he : pos (d*b+j) = p := by
    unfold pos p
    rw [Nat.mul_add_div hd,Nat.div_eq_of_lt hj,Nat.add_zero,Nat.mul_add_mod,Nat.mod_eq_of_lt hj]
  rw [if_pos hk,he,Nat.mul_add_mod,Nat.mod_eq_of_lt hj] at h
  exact h
