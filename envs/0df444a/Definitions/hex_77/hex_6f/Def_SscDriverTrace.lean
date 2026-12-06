-- Prove2me | Definitions.hex_77.hex_6f.Def_SscDriverTrace
-- name    : SscDriverTrace
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:00:25.070197+00:00
-- url     : https://prove2.me/theorems/776f7a62-f1b8-5ef4-9e71-2d6a88f17d58
-- title:
--   Bounded finite-control traces
-- statement:
--   Compose a deterministic schedule of ordinary and leaf operations into a bounded run of the linked finite-control program.

import Definitions.hex_fe.hex_0e.Def_SscTwoStage

namespace Ssc.StackCode.Workflow.DriverTrace

/-- A sequence of transitions of the recursive interpreter. It can stop in the middle
of a larger call. Costs are attached later to the actual finite-control subroutine of each transition. -/
inductive Trace {A : Type} (move : A→A→Prop) : A→A→ℕ→Prop
  | nil (x : A) : Trace move x x 0
  | cons {x y z n} (first : move x y) (tail : Trace move y z n) : Trace move x z (n+1)

theorem single {A : Type} {move : A→A→Prop} {x y} (h : move x y) : Trace move x y 1 := .cons h (.nil _)

theorem append {A : Type} {move : A→A→Prop} {x y z m n}
    (h : Trace move x y m) (j : Trace move y z n) : Trace move x z (m+n) := by
  induction h with
  | nil => simpa using j
  | cons first tail ih => simpa only [Nat.succ_add] using Trace.cons first (ih j)

theorem lift {A B : Type} {move : A→A→Prop} {next : B→B→Prop} {x y n}
    (f : A→B) (maps : ∀{u v},move u v → next (f u) (f v)) (h : Trace move x y n) : Trace next (f x) (f y) n := by
  induction h with
  | nil => exact .nil _
  | cons step tail ih => exact .cons (maps step) ih

theorem dead {A : Type} {move : A→A→Prop} {x y n} (h : Trace move x y n) (noMore : ∀u,¬move x u) : x=y ∧ n=0 := by
  cases h with
  | nil => exact ⟨rfl,rfl⟩
  | cons step _ => exact False.elim (noMore _ step)

theorem compile {A : Type} {k : ℕ} {move : A→A→Prop} (bank : A→Banks k) (flag : Fin k) (ordinary leaf : Routine k)
    (route : A→Option Bool) (space bound : ℕ)
    (dispatch : ∀phase x,(TwoStage.select flag phase).select (bank x)=route x)
    (work : ∀{x y},move x y → ∃phase,route x=some phase ∧ ∃u≤bound,
      (TwoStage.parts ordinary leaf phase).Returns space (bank x) u (bank y))
    {x y n} (trace : Trace move x y n) (end_ : route y=none) (p : Bool) (first : route x=some p) :
    ∃u≤n*bound,TwoStage.Path flag ordinary leaf space p (bank x) n u (bank y) := by
  induction trace generalizing p with
  | nil => simp_all
  | @cons x next last n step tail ih =>
    obtain ⟨phase,start,u,time_,run⟩ := work step
    have eq : phase=p := Option.some.inj (start.symm.trans first)
    subst phase
    cases mid : route next with
    | none =>
      have stop (z : A) (more : move next z) : False := by
        obtain ⟨q,h,_⟩ := work more
        rw [mid] at h; contradiction
      obtain ⟨rfl,rfl⟩ := dead tail stop
      exact ⟨u,by simpa using time_,.last run ((dispatch _ _).trans mid)⟩
    | some q =>
      obtain ⟨v,price,suffix⟩ := ih end_ q mid
      refine ⟨u+v,?_,.next run ((dispatch _ _).trans mid) suffix⟩
      rw [Nat.succ_mul]; omega

theorem execute {A : Type} {k : ℕ} {move : A→A→Prop} (bank : A→Banks k) (flag : Fin k) (ordinary leaf : Routine k)
    (route : A→Option Bool) (space bound : ℕ)
    (dispatch : ∀phase x,(TwoStage.select flag phase).select (bank x)=route x)
    (work : ∀{x y},move x y → ∃phase,route x=some phase ∧ ∃u≤bound,
      (TwoStage.parts ordinary leaf phase).Returns space (bank x) u (bank y))
    {x y n} (trace : Trace move x y n) (end_ : route y=none) (first : route x=some false) :
    ∃t≤n*(bound+1),(TwoStage.machine flag ordinary leaf).Returns space (bank x) t (bank y) := by
  obtain ⟨u,h,run⟩ := compile bank flag ordinary leaf route space bound dispatch work trace end_ false first
  exact ⟨u+n,by rw [Nat.mul_succ]; omega,TwoStage.run run⟩

end Ssc.StackCode.Workflow.DriverTrace


