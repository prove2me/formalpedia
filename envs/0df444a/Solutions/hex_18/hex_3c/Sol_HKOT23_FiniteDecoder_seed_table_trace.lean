-- Prove2me | solution 1 for HKOT23.FiniteDecoder.seed_table_trace
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-09T00:50:51.427919+00:00
-- url     : https://prove2.me/submissions/5ce1b605-1a47-4a35-b3a8-b5972f0f88b2

import Mathlib
import Definitions.hex_68.hex_65.Def_Section5Verified_HermiteArithmetic

set_option autoImplicit false
set_option linter.all false

open Section5Verified.HermiteArithmetic

private theorem seed_run_append (u : ℕ → ℤ) (a b : List Instruction) :
    run u (a++b) = run (run u a) b := by simp [run,List.foldl_append]

private theorem seed_safe_append (w : ℕ) (u : ℕ → ℤ) (a b : List Instruction) :
    safe w u (a++b) ↔ safe w u a ∧ safe w (run u a) b := by
  induction a generalizing u with
  | nil => simp [safe,run]
  | cons i is ih =>
    change i.op.fits w u ∧ safe w (i.step u) (is++b) ↔
      (i.op.fits w u ∧ safe w (i.step u) is) ∧ safe w (run (i.step u) is) b
    rw [ih,and_assoc]

theorem solution (h : ℕ) (table : (Fin h → Bool) → ℤ) (bits : Fin h → ℕ)
    (r w : ℕ) (hb : ∀ i, bits i < r) (ht : ∀ x, (table x).natAbs < 2^w) :
    ∃ (code : List Instruction) (out : ℕ),
      code.length+1 = 2*2^h ∧ out < r+code.length ∧
        ∀ u : ℕ → ℤ, safe w u code ∧ (∀ j < r, run u code j = u j) ∧
          run u code out = table (fun i => decide (u (bits i) < 0)) := by
  induction h generalizing r with
  | zero =>
    let empty : Fin 0 → Bool := fun i => Fin.elim0 i
    refine ⟨[⟨.constant (table empty),r⟩],r,rfl,by simp,?_⟩
    intro u
    refine ⟨⟨ht _,trivial⟩,?_,?_⟩
    · intro j hj
      exact Function.update_of_ne (Nat.ne_of_lt hj) ..
    · change Function.update u r (table empty) r = _
      rw [Function.update_self]
      congr
      funext i
      exact Fin.elim0 i
  | succ h ih =>
    let tails : Fin h → ℕ := fun i => bits i.succ
    let ltable (x : Fin h → Bool) := table (Fin.cons false x)
    let rtable (x : Fin h → Bool) := table (Fin.cons true x)
    obtain ⟨left,lout,hl,hlo,hlrun⟩ := ih ltable tails r (fun i => hb i.succ)
      (fun x => ht (Fin.cons false x))
    let mid := r+left.length
    obtain ⟨right,rout,hr,hro,hrrun⟩ := ih rtable tails mid (fun i => (hb i.succ).trans_le (Nat.le_add_right ..))
      (fun x => ht (Fin.cons true x))
    let last := mid+right.length
    let pick : Instruction := ⟨.select (bits 0) rout lout,last⟩
    have Hlen : (left++right++[pick]).length+1 = 2*2^(h+1) := by
      simp only [List.length_append,List.length_cons,List.length_nil,pow_succ]
      omega
    refine ⟨left++right++[pick],last,Hlen,?_,?_⟩
    · simp [last,mid,Nat.add_assoc]
    · intro u
      let v := run u left
      let t := run v right
      obtain ⟨hls,hlk,hlv⟩ := hlrun u
      obtain ⟨hrs,hrk,hrv⟩ := hrrun v
      change v lout = _ at hlv
      change t rout = _ at hrv
      have hkeep (j : ℕ) (hj : j < r) : t j = u j :=
        (hrk j (hj.trans_le (Nat.le_add_right ..))).trans (hlk j hj)
      have ht0 : t (bits 0) = u (bits 0) := hkeep _ (hb 0)
      have htL : t lout = v lout := hrk lout hlo
      have hTail : (fun i => decide (v (tails i)<0)) = fun i => decide (u (tails i)<0) := by
        funext i
        have E : v (tails i) = u (tails i) := hlk _ (hb i.succ)
        rw [E]
      rw [hTail] at hrv
      simp only [seed_run_append,seed_safe_append]
      refine ⟨⟨⟨hls,hrs⟩,trivial,trivial⟩,?_,?_⟩
      · intro j hj
        have hne : j ≠ last := by dsimp [last,mid]; omega
        change Function.update t last _ j = _
        rw [Function.update_of_ne hne]
        exact hkeep j hj
      · change Function.update t last (if t (bits 0) < 0 then t rout else t lout) last = _
        rw [Function.update_self,ht0,htL,hlv,hrv]
        have hshape : (fun i => decide (u (bits i) < 0)) =
            Fin.cons (decide (u (bits 0) < 0)) (fun i : Fin h => decide (u (tails i) < 0)) := by
          funext i
          refine Fin.cases ?_ (fun j => ?_) i <;> simp [tails]
        rw [hshape]
        by_cases H : u (bits 0) < 0 <;> simp [H,ltable,rtable]
