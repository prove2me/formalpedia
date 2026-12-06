-- Prove2me | Definitions.hex_1b.hex_f8.Def_SscRootTour
-- name    : SscRootTour
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:52.592562+00:00
-- url     : https://prove2.me/theorems/1bf8a058-2866-5f09-aec7-2346012810bc
-- title:
--   Rooting a spanning directed cycle
-- statement:
--   Rotate a cycle permutation to place the specified vertex at the beginning.

import Definitions.hex_f0.hex_d3.Def_SscTours
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Algebra.Group.Equiv.Basic

namespace Ssc.RootTour

variable {n : ℕ} (E : Arcs (n+1))

def follows (p : Equiv.Perm (Fin (n+1))) := ∀i,(p i,p (finRotate (n+1) i))∈E

theorem follows_iff (p : Equiv.Perm (Fin (n+1))) : follows E p ↔ pathAlong E p ∧ (p (Fin.last n),p 0)∈E := by
  have next (i : Fin n) : finRotate (n+1) i.castSucc=i.succ := finRotate_of_lt i.isLt
  constructor
  · intro h
    exact ⟨fun i=>by simpa only [next] using h i.castSucc,by simpa only [finRotate_last] using h (Fin.last n)⟩
  · rintro ⟨h,c⟩ i
    induction i using Fin.lastCases with
    | last => simpa only [finRotate_last] using c
    | cast i => simpa only [next] using h i

theorem rooted (r : Fin (n+1)) : Hamiltonian E ↔ ∃p : Equiv.Perm (Fin (n+1)), p 0=r ∧ follows E p := by
  constructor
  · rintro ⟨p,path,close⟩
    let a := p.symm r
    let shift := Equiv.addRight a
    let q := shift.trans p
    have zero : q 0=r := by change p (0+a)=r;simp [a]
    refine ⟨q,zero,?_⟩
    intro i
    have h := (follows_iff E p).2 ⟨path,close⟩ (i+a)
    change (p (i+a),p (finRotate (n+1) i+a))∈E
    simpa only [finRotate_succ_apply,add_right_comm] using h
  · rintro ⟨p,_,path⟩
    exact ⟨p,(follows_iff E p).1 path⟩

def initial (E : Arcs (n+1)) (r : Fin (n+1)) :=
  ∃p : Equiv.Perm (Fin (n+1)),p 0=r ∧ pathAlong E p ∧ (p (Fin.last n),r)∈E

theorem path {r : Fin (n+1)} : initial E r ↔ Hamiltonian E := by
  rw [rooted E r]
  constructor
  · rintro ⟨p,h0,h,c⟩;exact ⟨p,h0,(follows_iff E p).2 ⟨h,h0.symm ▸ c⟩⟩
  · rintro ⟨p,h0,h⟩;obtain ⟨x,y⟩ := (follows_iff E p).1 h
    exact ⟨p,h0,x,h0 ▸ y⟩

end Ssc.RootTour


