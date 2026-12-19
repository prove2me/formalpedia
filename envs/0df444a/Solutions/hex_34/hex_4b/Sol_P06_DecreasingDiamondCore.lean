-- Prove2me | solution 1 for P06_DecreasingDiamondCore
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-18T21:32:24.230398+00:00
-- url     : https://prove2.me/submissions/0080b4e4-f5c5-45a8-a21f-6aa50761d585

import Definitions.hex_27.hex_f3.Def_P06_DecreasingDiamondCoreModel

namespace P13CleanDeletion
universe u
variable {α : Type u} (R : α → α → Prop) (weight : α → Nat)
variable (down : ∀ x y, R x y → weight y < weight x)

include weight down in
theorem existsCore (x : α) : ∃ n, Path R x n ∧ Core R n := by
  classical
  by_cases h : ∃ y, R x y
  · obtain ⟨y,xy⟩ := h
    have small := down x y xy
    obtain ⟨n,p,hn⟩ := existsCore y
    exact ⟨n, Path.more xy p, hn⟩
  · exact ⟨x, Path.nil x, fun y xy => h ⟨y,xy⟩⟩
termination_by weight x

theorem firstStep {x z : α} (p : Path R x z) :
    x = z ∨ ∃ y, R x y ∧ Path R y z := by
  cases p with
  | nil => exact Or.inl rfl
  | more xy p => exact Or.inr ⟨_,xy,p⟩

include weight down in
theorem uniqueCore
    (diamond : ∀ x y z, R x y → R x z → y = z ∨ ∃ p, R y p ∧ R z p)
    (x a b : α) (pa : Path R x a) (pb : Path R x b)
    (ca : Core R a) (cb : Core R b) : a = b := by
  rcases firstStep R pa with ha | ⟨y,xy,ya⟩
  · rcases firstStep R pb with hb | ⟨z,xz,_⟩
    · exact ha.symm.trans hb
    · exact False.elim (ca z (ha ▸ xz))
  · have sy : weight y < weight x := down x y xy
    rcases firstStep R pb with hb | ⟨z,xz,zb⟩
    · exact False.elim (cb y (hb ▸ xy))
    · have sz : weight z < weight x := down x z xz
      rcases diamond x y z xy xz with e | ⟨p,yp,zp⟩
      · subst z
        exact uniqueCore diamond y a b ya zb ca cb
      · obtain ⟨n,pn,cn⟩ := existsCore R weight down p
        have an := uniqueCore diamond y a n ya (Path.more yp pn) ca cn
        have bn := uniqueCore diamond z b n zb (Path.more zp pn) cb cn
        exact an.trans bn.symm
termination_by weight x

include weight down in
theorem stepPreservesCores
    (diamond : ∀ x y z, R x y → R x z → y = z ∨ ∃ p, R y p ∧ R z p)
    {x y a b : α} (xy : R x y) (pa : Path R x a) (pb : Path R y b)
    (ca : Core R a) (cb : Core R b) : a = b :=
  uniqueCore R weight down diamond x a b pa (Path.more xy pb) ca cb

theorem append {R : α → α → Prop} {x y z : α}
    (p : Path R x y) (q : Path R y z) : Path R x z := by
  induction p with
  | nil => exact q
  | more s p ih => exact Path.more s (ih q)

theorem walkToCore {x y : α} (p : Path R x y) : Path (StepBoth R) x y := by
  induction p with
  | nil => exact Path.nil _
  | more s p ih => exact Path.more (Or.inl s) ih

theorem walkFromCore {x y : α} (p : Path R x y) : Path (StepBoth R) y x := by
  induction p with
  | nil => exact Path.nil _
  | more s p ih => exact append ih (Path.more (Or.inr s) (Path.nil _))

include weight down in
theorem sameCoreIffWalk
    (diamond : ∀ x y z, R x y → R x z → y = z ∨ ∃ p, R y p ∧ R z p)
    {x y a b : α} (pa : Path R x a) (pb : Path R y b)
    (ca : Core R a) (cb : Core R b) :
    Path (StepBoth R) x y ↔ a = b := by
  constructor
  · intro h
    induction h generalizing a b with
    | nil => exact uniqueCore R weight down diamond _ a b pa pb ca cb
    | more edge trail ih =>
      obtain ⟨n,pn,hn⟩ := existsCore R weight down _
      have n_eq_b := ih pn pb hn cb
      have a_eq_n : a = n := by
        rcases edge with s | s
        · exact stepPreservesCores R weight down diamond s pa pn ca hn
        · exact (stepPreservesCores R weight down diamond s pn pa hn ca).symm
      exact a_eq_n.trans n_eq_b
  · intro e
    subst b
    exact append (walkToCore R pa) (walkFromCore R pb)

end P13CleanDeletion

open P13CleanDeletion

theorem solution : P13CleanDeletion.Statement := by
  intro α R weight down diamond
  constructor
  · intro x
    obtain ⟨n, pn, cn⟩ := existsCore R weight down x
    exact ⟨n, pn, cn, fun m pm cm => uniqueCore R weight down diamond x m n pm pn cm cn⟩
  · intro x y a b pa pb ca cb
    exact (sameCoreIffWalk R weight down diamond pa pb ca cb).symm

#print axioms solution
#print axioms P13CleanDeletion.existsCore
#print axioms P13CleanDeletion.uniqueCore
#print axioms P13CleanDeletion.sameCoreIffWalk
