-- Prove2me | Definitions.hex_50.hex_57.Def_SscWordRules
-- name    : SscWordRules
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:56:49.127573+00:00
-- url     : https://prove2.me/theorems/50570e3f-371d-53c0-9754-5f535db7c242
-- title:
--   Execution rules for word-register loops
-- statement:
--   Empty and nonempty cases identify the result and resource bounds of a compiled loop for any strictly decreasing termination measure.

import Definitions.hex_bd.hex_c3.Def_SscWordCode

namespace Ssc.WordCode.Proc

open OAI.Algorithms.SubexponentialSAT

abbrev tail {v} (i : Fin v) := wordOp (.tail i)
abbrev clear {v} (i : Fin v) := wordOp (.clear i)
abbrev assign {v} (dst src : Fin v) := wordOp (.assign dst src)
abbrev prepend {v} (dst src : Fin v) := wordOp (.prepend dst src)
abbrev append {v} (dst src : Fin v) := wordOp (.append dst src)

@[simp] theorem tail_result {v} (i : Fin v) (s : Store v) :
    (tail i).result s = Function.update s i (s i).tail := rfl
@[simp] theorem tail_bound {v} (i : Fin v) (s : Store v) : (tail i).bound s=2 := rfl
@[simp] theorem clear_result {v} (i : Fin v) (s : Store v) : (clear i).result s=Function.update s i [] := rfl
@[simp] theorem clear_bound {v} (i : Fin v) (s : Store v) : (clear i).bound s=2*(s i).length+3 := rfl
@[simp] theorem push_result {v} (i : Fin v) (b : Bool) (s : Store v) :
    (push i b).result s=Function.update s i (b::s i) := rfl
@[simp] theorem push_bound {v} (i : Fin v) (b : Bool) (s : Store v) : (push i b).bound s=2 := rfl
@[simp] theorem assign_result {v} (a b : Fin v) (s : Store v) : (assign a b).result s=Function.update s a (s b) := rfl
@[simp] theorem assign_bound {v} (a b : Fin v) (s : Store v) :
    (assign a b).bound s=13*(s b).length+2*(s a).length+14 := rfl
@[simp] theorem prepend_result {v} (a b : Fin v) (s : Store v) :
    (prepend a b).result s=Function.update s a (s b++s a) := rfl
@[simp] theorem append_result {v} (a b : Fin v) (s : Store v) :
    (append a b).result s=Function.update s a (s a++s b) := rfl
@[simp] theorem seq_result {v} (a b : Proc v) (s : Store v) : (thenDo a b).result s=b.result (a.result s) := rfl
@[simp] theorem seq_bound {v} (a b : Proc v) (s : Store v) : (thenDo a b).bound s=a.bound s+b.bound (a.result s) := rfl
@[simp] theorem skip_result {v} (s : Store v) : skip.result s=s := rfl
@[simp] theorem skip_bound {v} (s : Store v) : skip.bound s=0 := rfl
@[simp] theorem branch_result {v} (i : Fin v) (e z o : Proc v) (s : Store v) :
    (branch i e z o).result s = (choose (s i) e z o).result s := rfl
@[simp] theorem branch_bound {v} (i : Fin v) (e z o : Proc v) (s : Store v) :
    (branch i e z o).bound s = (choose (s i) e z o).bound s + 4 := rfl

private theorem emptyFuel {v} (i : Fin v) (b : Proc v) (n : ℕ) (s : Store v) (h : s i=[]) :
    loopResult i b n s=s ∧ loopBound i b n s=1 := by
  cases n <;> simp [loopResult,loopBound,h]

private theorem fuel {v} (i : Fin v) (b : Proc v) (m : Store v → ℕ)
    (dec : ∀ s, s i≠[] → m (b.result s)<m s) (n t : ℕ) (s : Store v) (hn : m s≤n) (ht : m s≤t) :
    loopResult i b n s=loopResult i b t s ∧ loopBound i b n s=loopBound i b t s := by
  induction n generalizing t s with
  | zero =>
    have h : s i=[] := by by_contra h; have := dec s h; omega
    exact ⟨(emptyFuel i b 0 s h).1.trans (emptyFuel i b t s h).1.symm,
      (emptyFuel i b 0 s h).2.trans (emptyFuel i b t s h).2.symm⟩
  | succ n ih =>
    by_cases h : s i=[]
    · exact ⟨(emptyFuel i b (n+1) s h).1.trans (emptyFuel i b t s h).1.symm,
        (emptyFuel i b (n+1) s h).2.trans (emptyFuel i b t s h).2.symm⟩
    · have decreases := dec s h
      have notEmpty : (s i).isEmpty=false := by simpa using h
      obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show t≠0 by omega)
      have pair := ih t (b.result s) (by omega) (by omega)
      simp [loopResult,loopBound,notEmpty,pair.1,pair.2]

theorem while_empty {v} (i : Fin v) (b : Proc v) (m : Store v → ℕ)
    (dec : ∀ s, s i≠[] → m (b.result s)<m s) (s : Store v) (h : s i=[]) :
    (whileNonempty i b m dec).result s=s ∧ (whileNonempty i b m dec).bound s=3 := by
  have pair := emptyFuel i b (m s) s h
  exact ⟨pair.1,congrArg (fun x => 2+x) pair.2⟩

theorem while_step {v} (i : Fin v) (b : Proc v) (m : Store v → ℕ)
    (dec : ∀ s, s i≠[] → m (b.result s)<m s) (s : Store v) (h : s i≠[]) :
    (whileNonempty i b m dec).result s=(whileNonempty i b m dec).result (b.result s) ∧
    (whileNonempty i b m dec).bound s=b.bound s+3+(whileNonempty i b m dec).bound (b.result s) := by
  have less := dec s h
  have hi : (s i).isEmpty=false := by simpa using h
  have ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (show m s≠0 by omega)
  have st := fuel i b m dec n (m (b.result s)) (b.result s) (by omega) le_rfl
  change loopResult i b (m s) s=loopResult i b (m (b.result s)) (b.result s) ∧
    2+loopBound i b (m s) s=b.bound s+3+(2+loopBound i b (m (b.result s)) (b.result s))
  rw [hn]
  simp [loopResult,loopBound,hi,st.1,st.2,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

end Ssc.WordCode.Proc


