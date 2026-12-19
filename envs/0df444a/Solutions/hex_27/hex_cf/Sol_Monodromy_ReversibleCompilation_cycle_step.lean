-- Prove2me | solution 1 for Monodromy.ReversibleCompilation.cycle_step
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-18T14:24:25.363064+00:00
-- url     : https://prove2.me/submissions/dac99ca9-0249-41c5-95ee-f9944e3cc5ef

import Mathlib
import Definitions.hex_5b.hex_3c.Def_Monodromy_Counter
set_option autoImplicit false
open Monodromy Monodromy.ReversibleCompilation Monodromy.Counter.Reversible CoupledContinuation Monodromy.ReversiblePorts

namespace CycleStep
variable {q e : ℕ} [NeZero q]

def pt (x : Fin q ⊕ Fin e) : ℤ := ((finSumFinEquiv x : Fin (q+e)) : ℕ)

theorem route_adv (table : Table 2 q e) (owner : Fin e → Fin q)
    (matching : ∀ guard, Matching owner (selected table guard))
    (g : ReversibleControl.Guard) (l r : ℤ) (x : Fin q ⊕ Fin e) :
    (ReversibleRouting.route table owner matching g).advance (prepare l r (pt x)) =
      prepare l r (pt (if ReversibleControl.enabled g l r = true
        then ReversiblePorts.exchange owner (selected table g) x else x)) := by
  have h := ReversibleControl.advance_prepare g
    (ReversiblePorts.permutation owner (selected table g) (matching g)) l r 0 (finSumFinEquiv x)
  have e1 : ((q+e : ℕ) : ℤ) * 0 + ((finSumFinEquiv x : Fin (q+e)) : ℕ) = pt x := by simp [pt]
  rw [e1] at h
  unfold ReversibleRouting.route
  rw [h]
  split_ifs
  · simp [pt, permutation_apply]
  · rfl

theorem fold_move {α G : Type*} [DecidableEq G] (F : G → α → α) (gi : G) (x y : α) :
    ∀ L : List G, L.Nodup → gi ∈ L → (∀ g ∈ L, g ≠ gi → F g x = x) → F gi x = y →
      (∀ g ∈ L, g ≠ gi → F g y = y) → L.foldl (fun c g => F g c) x = y := by
  have stay : ∀ L : List G, (∀ g ∈ L, F g y = y) → L.foldl (fun c g => F g c) y = y := by
    intro L
    induction L with
    | nil => intro _; rfl
    | cons a t ih =>
      intro h
      simp only [List.foldl_cons, h a (by simp)]
      exact ih (fun g hg => h g (by simp [hg]))
  intro L
  induction L generalizing x with
  | nil => intro _ h; simp at h
  | cons a t ih =>
    intro hnd hmem hx hxy hy
    by_cases ha : a = gi
    · subst ha
      simp only [List.foldl_cons, hxy]
      apply stay
      intro g hg
      apply hy g (by simp [hg])
      rintro rfl
      exact (List.nodup_cons.mp hnd).1 hg
    · simp only [List.foldl_cons, hx a (by simp) ha]
      have hmem' : gi ∈ t := by
        rcases List.mem_cons.mp hmem with h | h
        · exact (ha h.symm).elim
        · exact h
      exact ih x (List.nodup_cons.mp hnd).2 hmem' (fun g hg => hx g (by simp [hg]))
        (by simpa [hx a (by simp) ha] using hxy) (fun g hg => hy g (by simp [hg]))

theorem en_iff (a : Action 2) (v : Fin 2 → ℤ) :
    a.enabled v ↔ ReversibleControl.enabled (actionGuard a) (v 0) (v 1) = true := by
  cases a with
  | shift r amt => simp [Action.enabled, actionGuard, ReversibleControl.enabled]
  | test r b =>
    simp only [Action.enabled, actionGuard, ReversibleControl.enabled]
    have : ![v 0, v 1] r = v r := by fin_cases r <;> rfl
    rw [this]
    cases b <;> simp

theorem en_apply (a : Action 2) (v : Fin 2 → ℤ) (h : a.enabled v) : a.enabled (a.apply v) := by
  cases a with
  | shift r amt => trivial
  | test r b => exact h

theorem compat_not_both {a b : Action 2} (c : a.Compatible b) (w : Fin 2 → ℤ)
    (ha : a.enabled w) (hb : b.enabled w) : False := by
  cases a <;> cases b <;> simp only [Action.Compatible] at c
  obtain ⟨rfl, hne⟩ := c
  rename_i r b1 b2
  simp only [Action.enabled] at ha hb
  cases b1 <;> cases b2 <;> simp_all

theorem apply_disp (a : Action 2) (v : Fin 2 → ℤ) :
    (a.apply v) 0 = v 0 + (displacement a).1 ∧ (a.apply v) 1 = v 1 + (displacement a).2 := by
  cases a with
  | shift r amt => fin_cases r <;> simp [Action.apply, displacement]
  | test r b => simp [Action.apply, displacement]

theorem stage_ids (table : Table 2 q e) (det : Deterministic table) (comp : TargetCompatible table) :
    stages table det comp 0 = ReversibleRouting.route table (fun x => (table x).source) (sourceMatching table det) none ∧
    stages table det comp 1 = ReversibleRouting.route table (fun x => (table x).source) (sourceMatching table det) (some (0, true)) ∧
    stages table det comp 2 = ReversibleRouting.route table (fun x => (table x).source) (sourceMatching table det) (some (0, false)) ∧
    stages table det comp 3 = ReversibleRouting.route table (fun x => (table x).source) (sourceMatching table det) (some (1, true)) ∧
    stages table det comp 4 = ReversibleRouting.route table (fun x => (table x).source) (sourceMatching table det) (some (1, false)) ∧
    stages table det comp 5 = update table ∧
    stages table det comp 6 = ReversibleRouting.route table (fun x => (table x).target) (targetMatching table comp) (some (1, false)) ∧
    stages table det comp 7 = ReversibleRouting.route table (fun x => (table x).target) (targetMatching table comp) (some (1, true)) ∧
    stages table det comp 8 = ReversibleRouting.route table (fun x => (table x).target) (targetMatching table comp) (some (0, false)) ∧
    stages table det comp 9 = ReversibleRouting.route table (fun x => (table x).target) (targetMatching table comp) (some (0, true)) ∧
    stages table det comp 10 = ReversibleRouting.route table (fun x => (table x).target) (targetMatching table comp) none :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem iter11 (table : Table 2 q e) (det : Deterministic table) (comp : TargetCompatible table) (s : Memory) :
    ((program table det comp).advance)^[11] (StagedProgram.embed 11 0 s) =
      StagedProgram.embed 11 0 ((stages table det comp 10).advance ((stages table det comp 9).advance
       ((stages table det comp 8).advance ((stages table det comp 7).advance ((stages table det comp 6).advance
       ((stages table det comp 5).advance ((stages table det comp 4).advance ((stages table det comp 3).advance
       ((stages table det comp 2).advance ((stages table det comp 1).advance ((stages table det comp 0).advance s))))))))))) := by
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply, program, StagedProgram.advance_embed]
  rfl

theorem upd_adv (table : Table 2 q e) (l r : ℤ) (i : Fin e) :
    (update table).advance (prepare l r (@pt q e (Sum.inr i))) =
      prepare (l + (displacement (table i).action).1) (r + (displacement (table i).action).2)
        (@pt q e (Sum.inr i)) := by
  have h := CoupledContinuation.Program.advance_prepare (update table) l r 0 (finSumFinEquiv (Sum.inr i))
  have e1 : ((q+e:ℕ):ℤ)*0 + ((finSumFinEquiv (Sum.inr i) : Fin (q+e)):ℕ) = @pt q e (Sum.inr i) := by
    simp [pt]
  rw [e1] at h
  rw [h]
  show execute (Word.driver (ReversibleMemory.memoryWord (moves table (finSumFinEquiv (Sum.inr i))))) _ = _
  rw [ReversibleMemory.execute_memoryWord]
  simp [moves]

theorem step_spec (table : Table 2 q e) (det : Deterministic table) {first last : State 2 q}
    (transition : Counter.Reversible.step table first = some last) :
    ∃ i, (table i).enabled first ∧ (table i).execute first = last ∧
      ∀ j, (table j).enabled first → j = i := by
  unfold Counter.Reversible.step at transition
  split at transition
  · rename_i av
    refine ⟨_, Fin.find_spec av, Option.some.inj transition, ?_⟩
    intro j hj
    by_contra hne
    have hi := Fin.find_spec av
    have c := det j _ hne (hj.1.trans hi.1.symm)
    exact compat_not_both c first.2 hj.2 hi.2
  · simp at transition

theorem sel_false (table : Table 2 q e) (g : ReversibleControl.Guard) (i : Fin e)
    (hg : g ≠ actionGuard (table i).action) : selected table g i = false := by
  simp only [selected, decide_eq_false_iff_not]
  exact fun h => hg h.symm

theorem gi_mem (a : Action 2) : actionGuard a ∈ guards := by
  cases a with
  | shift r amt => simp [actionGuard, guards]
  | test r b => fin_cases r <;> cases b <;> simp [actionGuard, guards]

theorem guards_nodup : guards.Nodup := by simp [guards]

theorem src_fold (table : Table 2 q e) (det : Deterministic table) (p : Fin q) (v : Fin 2 → ℤ)
    (i : Fin e) (hp : (table i).source = p) (hiv : (table i).action.enabled v)
    (uniq : ∀ j, (table j).enabled (p, v) → j = i) :
    guards.foldl (fun c g => if ReversibleControl.enabled g (v 0) (v 1) = true then
      ReversiblePorts.exchange (fun x => (table x).source) (selected table g) c else c)
      (Sum.inl p) = Sum.inr i := by
  apply fold_move _ (actionGuard (table i).action) _ _ guards guards_nodup (gi_mem _)
  · intro g _ hg
    by_cases hen : ReversibleControl.enabled g (v 0) (v 1) = true
    · rw [if_pos hen]
      simp only [ReversiblePorts.exchange]
      cases hm : mate (fun x => (table x).source) (selected table g) p with
      | none => rfl
      | some j =>
        exfalso
        obtain ⟨hs, ho⟩ := (mate_some _ _ (sourceMatching table det g) p j).mp hm
        have hga : actionGuard (table j).action = g := (selected_iff _ _ _).mp hs
        have hj : (table j).enabled (p, v) := ⟨ho, (en_iff _ _).mpr (hga ▸ hen)⟩
        have := uniq j hj
        subst this
        exact hg hga.symm
    · rw [if_neg hen]
  · have hen : ReversibleControl.enabled (actionGuard (table i).action) (v 0) (v 1) = true :=
      (en_iff _ _).mp hiv
    rw [if_pos hen]
    simp only [ReversiblePorts.exchange]
    have := (mate_some _ _ (sourceMatching table det _) p i).mpr
      ⟨(selected_iff _ _ _).mpr rfl, hp⟩
    rw [this]
    rfl
  · intro g _ hg
    split_ifs
    · simp only [ReversiblePorts.exchange, sel_false table g i hg]
      rfl
    · rfl

theorem tgt_fold (table : Table 2 q e) (comp : TargetCompatible table) (v : Fin 2 → ℤ)
    (i : Fin e) (hiv : (table i).action.enabled v) :
    guards.reverse.foldl (fun c g => if ReversibleControl.enabled g (((table i).action.apply v) 0)
      (((table i).action.apply v) 1) = true then
      ReversiblePorts.exchange (fun x => (table x).target) (selected table g) c else c)
      (Sum.inr i) = Sum.inl (table i).target := by
  have hiv' := en_apply _ _ hiv
  apply fold_move _ (actionGuard (table i).action) _ _ guards.reverse
    (List.nodup_reverse.mpr guards_nodup) (List.mem_reverse.mpr (gi_mem _))
  · intro g _ hg
    split_ifs
    · simp only [ReversiblePorts.exchange, sel_false table g i hg]
      rfl
    · rfl
  · have hen := (en_iff _ _).mp hiv'
    rw [if_pos hen]
    simp only [ReversiblePorts.exchange, (selected_iff _ _ _).mpr rfl]
    simp
  · intro g _ hg
    by_cases hen : ReversibleControl.enabled g (((table i).action.apply v) 0)
      (((table i).action.apply v) 1) = true
    · rw [if_pos hen]
      simp only [ReversiblePorts.exchange]
      cases hm : mate (fun x => (table x).target) (selected table g) (table i).target with
      | none => rfl
      | some j =>
        exfalso
        obtain ⟨hs, ho⟩ := (mate_some _ _ (targetMatching table comp g) _ j).mp hm
        have hga : actionGuard (table j).action = g := (selected_iff _ _ _).mp hs
        have hjen : (table j).action.enabled ((table i).action.apply v) :=
          (en_iff _ _).mpr (hga ▸ hen)
        have hne : i ≠ j := by
          rintro rfl
          exact hg hga.symm
        exact compat_not_both (comp i j hne ho.symm) _ hiv' hjen
    · rw [if_neg hen]

theorem main (table : Table 2 q e) (det : Deterministic table) (comp : TargetCompatible table)
    {first last : State 2 q}
    (transition : Counter.Reversible.step table first = some last) :
    ((program table det comp).advance)^[11] (iota (e := e) first) = iota (e := e) last := by
  obtain ⟨i, hi, hexec, uniq⟩ := step_spec table det transition
  obtain ⟨p, v⟩ := first
  have hp : (table i).source = p := hi.1
  have hiv : (table i).action.enabled v := hi.2
  have src := src_fold table det p v i hp hiv uniq
  have tgt := tgt_fold table comp v i hiv
  obtain ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10⟩ := stage_ids table det comp
  have hsp : sourcePoint (e := e) (p, v) = prepare (v 0) (v 1) (@pt q e (Sum.inl p)) := by
    simp [sourcePoint, ReversibleCompilation.point, pt]
  have hlast : iota (e := e) last = StagedProgram.embed 11 0
      (prepare (((table i).action.apply v) 0) (((table i).action.apply v) 1)
        (@pt q e (Sum.inl (table i).target))) := by
    rw [← hexec]
    simp [iota, sourcePoint, ReversibleCompilation.point, pt, Edge.execute]
  rw [hlast]
  unfold iota
  rw [hsp, iter11, s0, route_adv, s1, route_adv, s2, route_adv, s3, route_adv, s4, route_adv]
  have gr : guards.reverse = [some (1, false), some (1, true), some (0, false), some (0, true), none] := rfl
  rw [gr] at tgt
  simp only [guards, List.foldl_cons, List.foldl_nil] at src tgt
  rw [src, s5, upd_adv, s6, route_adv, s7, route_adv, s8, route_adv, s9, route_adv, s10, route_adv]
  have a1 := (apply_disp (table i).action v).1
  have a2 := (apply_disp (table i).action v).2
  rw [← a1, ← a2]
  rw [tgt]
end CycleStep

open Monodromy Monodromy.ReversibleCompilation Monodromy.Counter.Reversible CoupledContinuation in
theorem solution {q e : ℕ} [NeZero q] (table : Table 2 q e) (deterministic : Deterministic table)
    (compatible : TargetCompatible table) {first last : State 2 q}
    (transition : Counter.Reversible.step table first = some last) :
    ((program table deterministic compatible).advance)^[11] (iota (e := e) first) =
      iota (e := e) last :=
  CycleStep.main table deterministic compatible transition
