-- Prove2me | Definitions.hex_11.hex_62.Def_SscTourPad
-- name    : SscTourPad
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:08.702878+00:00
-- url     : https://prove2.me/theorems/11627ee3-72b5-5e93-880d-454573ef5153
-- title:
--   Padding by a directed path
-- statement:
--   Replace one vertex by a directed path and prove that cycles can be expanded and contracted.

import Definitions.hex_1b.hex_f8.Def_SscRootTour

namespace Ssc.TourPad

def edge {n : ℕ} (E : Arcs (n+1)) (h a b : ℕ) : Prop :=
  (a<h ∧ b=a+1) ∨ ∃i j : Fin (n+1),(i,j)∈E ∧ a=h+i.val ∧ b=(if j.val=0 then 0 else h+j.val)
instance edgeDec {n : ℕ} (E : Arcs (n+1)) (h a b : ℕ) : Decidable (edge E h a b) := by unfold edge;infer_instance
def graph {n : ℕ} (E : Arcs (n+1)) (h : ℕ) : Arcs (h+n+1) := Finset.univ.filter (fun e=>edge E h e.1.val e.2.val)
@[simp] theorem mem {n h : ℕ} (E : Arcs (n+1)) (a b : Fin (h+n+1)) : (a,b)∈graph E h ↔ edge E h a.val b.val := by
  simp [graph]
def shift (h : ℕ) {n : ℕ} (i : Fin (n+1)) : Fin (h+n+1) := ⟨h+i.val,by have := i.isLt;omega⟩
def extended {n : ℕ} (p : Equiv.Perm (Fin (n+1))) (h : ℕ) (i : Fin (h+n+1)) : Fin (h+n+1) :=
  if hi : i.val<h then i else shift h (p ⟨i.val-h,by have := i.isLt;omega⟩)

theorem atShift {n : ℕ} (p : Equiv.Perm (Fin (n+1))) (h : ℕ) (j : Fin (n+1)) :
    extended p h (shift h j)=shift h (p j) := by
  have hn : ¬(shift h j).val<h := by simp [shift]
  simp only [extended,dif_neg hn]
  congr 2
  apply Fin.ext
  simp [shift]

theorem extPerm {n : ℕ} (p : Equiv.Perm (Fin (n+1))) (h : ℕ) : Function.Injective (extended p h) := by
  intro a b eq
  by_cases ha : a.val<h <;> by_cases hb : b.val<h
  · simpa only [extended,dif_pos ha,dif_pos hb] using eq
  · have h := congrArg Fin.val eq;simp only [extended,dif_pos ha,dif_neg hb,shift] at h;omega
  · have h := congrArg Fin.val eq;simp only [extended,dif_neg ha,dif_pos hb,shift] at h;omega
  · have sameVal := congrArg Fin.val eq
    simp only [extended,dif_neg ha,dif_neg hb,shift] at sameVal
    obtain equal := p.injective (Fin.ext (Nat.add_left_cancel sameVal))
    apply Fin.ext
    have d := congrArg Fin.val equal
    change a.val-h=b.val-h at d;omega

theorem forward {n : ℕ} (E : Arcs (n+1)) (h : ℕ) (p : Equiv.Perm (Fin (n+1))) (root : p 0=0)
    (path : pathAlong E p) (close : (p (Fin.last n),0)∈E) : RootTour.initial (graph E h) 0 := by
  let f := extended p h
  let v : Equiv.Perm (Fin (h+n+1)) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp (extPerm p h))
  have before (j : Fin (h+n+1)) (hj : j.val<h) : v j=j := dif_pos hj
  have after (j : Fin (n+1)) : v (shift h j)=shift h (p j) := atShift p h j
  have first : v 0=0 := by
    cases h with
    | zero => have eq0 : shift 0 (0:Fin (n+1))=0 := Fin.ext rfl
              simpa only [root,eq0] using after 0
    | succ h => exact before 0 (Nat.succ_pos _)
  refine ⟨v,first,?_,?_⟩
  · intro i
    apply (mem E ..).2
    by_cases early : i.val<h
    · have low := before i.castSucc early
      have next : (v i.succ).val=i.val+1 := by
        by_cases lt : i.val+1<h
        · rw [before i.succ lt];rfl
        · have equal : i.succ=shift h (0:Fin (n+1)) := Fin.ext (by simp only [Fin.val_succ,shift,Fin.val_zero,Nat.add_zero];omega)
          rw [equal,after,root];change h+0=i.val+1;omega
      exact Or.inl ⟨(congrArg Fin.val low).symm ▸ early,by rw [low];exact next⟩
    · let j : Fin n := ⟨i.val-h,by have := i.isLt;omega⟩
      have eq0 : i.castSucc=shift h j.castSucc := Fin.ext (by change i.val=h+(i.val-h);omega)
      have eq1 : i.succ=shift h j.succ := Fin.ext (by change i.val+1=h+(i.val-h+1);omega)
      rw [eq0,eq1,after,after]
      have nonzero : (p j.succ).val≠0 := by
        intro hh;exact Fin.succ_ne_zero j (p.injective ((Fin.ext hh).trans root.symm))
      exact Or.inr ⟨_,_,path j,rfl,by simp [shift,nonzero]⟩
  · have endpoint : Fin.last (h+n)=shift h (Fin.last n) := Fin.ext rfl
    apply (mem E ..).2
    rw [endpoint,after];exact Or.inr ⟨_,0,close,rfl,by simp⟩

theorem forced {n : ℕ} (E : Arcs (n+1)) (h : ℕ) (p : Equiv.Perm (Fin (h+n+1))) (root : p 0=0)
    (path : pathAlong (graph E h) p) (j : Fin (h+n+1)) (hj : j.val≤h) : p j=j := by
  induction j using Fin.induction with
  | zero => exact root
  | succ i ih =>
    have prev := ih (by change i.val≤h;change i.val+1≤h at hj;omega)
    have step := (mem E ..).1 (path i)
    rw [prev] at step
    obtain ⟨_,eq⟩|⟨a,b,_,no,_⟩ := step
    · exact Fin.ext eq
    · have lt : i.val<h := by change i.val+1≤h at hj;omega
      change i.val=h+a.val at no;omega

theorem reverse {n : ℕ} (E : Arcs (n+1)) (h : ℕ) (p : Equiv.Perm (Fin (h+n+1))) (root : p 0=0)
    (path : pathAlong (graph E h) p) (close : (p (Fin.last (h+n)),0)∈graph E h) : RootTour.initial E 0 := by
  have low := forced E h p root path
  have high (j : Fin (n+1)) : h≤(p (shift h j)).val := by
    by_contra! less
    have fixed := low _ less.le
    have eq := p.injective fixed
    have num := congrArg Fin.val eq
    change (p (shift h j)).val=h+j.val at num
    omega
  let f (j : Fin (n+1)) : Fin (n+1) := ⟨(p (shift h j)).val-h,by have := (p (shift h j)).isLt;omega⟩
  have back (j : Fin (n+1)) : shift h (f j)=p (shift h j) := Fin.ext (by change h+(_-h)=_;exact Nat.add_sub_of_le (high j))
  have inj : Function.Injective f := by
    intro a b eq
    have better := p.injective (((back a).symm.trans (congrArg (shift h) eq)).trans (back b))
    exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val better))
  let q : Equiv.Perm (Fin (n+1)) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj)
  have restore (j : Fin (n+1)) : (p (shift h j)).val=h+(q j).val := congrArg Fin.val (back j).symm
  have q0 : q 0=0 := by
    have eq := low (shift h (0:Fin (n+1))) (by simp [shift])
    apply Fin.ext;change (p (shift h 0)).val-h=0;rw [eq];simp [shift]
  refine ⟨q,q0,?_,?_⟩
  · intro j
    let i : Fin (h+n) := ⟨h+j.val,by have := j.isLt;omega⟩
    have eq0 : i.castSucc=shift h j.castSucc := rfl
    have eq1 : i.succ=shift h j.succ := Fin.ext (by change h+j.val+1=h+(j.val+1);omega)
    have step := (mem E ..).1 (path i)
    rw [eq0,eq1,restore,restore] at step
    obtain ⟨no,_⟩|⟨a,b,ab,src,dst⟩ := step
    · omega
    · have positive : (q j.succ).val≠0 := by intro z;exact Fin.succ_ne_zero j (q.injective ((Fin.ext z).trans q0.symm))
      have sb : q j.castSucc=a := Fin.ext (Nat.add_left_cancel src)
      have tb : q j.succ=b := by
        apply Fin.ext
        split at dst <;> omega
      exact sb.symm ▸ tb.symm ▸ ab
  · have last : Fin.last (h+n)=shift h (Fin.last n) := Fin.ext rfl
    have step := (mem E ..).1 close
    rw [last,restore] at step
    obtain ⟨no,_⟩|⟨a,b,ab,src,dst⟩ := step
    · omega
    · have sa : q (Fin.last n)=a := Fin.ext (Nat.add_left_cancel src)
      have bz : b=0 := by
        apply Fin.ext
        change b.val=0
        change 0=(if b.val=0 then 0 else h+b.val) at dst
        split at dst <;> omega
      exact sa.symm ▸ bz ▸ ab

theorem iff {n : ℕ} (E : Arcs (n+1)) (h : ℕ) : Hamiltonian (graph E h) ↔ Hamiltonian E := by
  rw [←RootTour.path (r:=0),←RootTour.path (r:=0)]
  exact ⟨fun ⟨p,r,P,c⟩=>reverse E h p r P c,fun ⟨p,r,P,c⟩=>forward E h p r P c⟩

end Ssc.TourPad


