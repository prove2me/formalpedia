-- Prove2me | solution 1 for FixedMachinePrec.switch_block_priority_cutoffs
-- status  : ACCEPTED   (prove)
-- author  : @kj
-- created : 2026-12-02T07:54:17.630371+00:00
-- url     : https://prove2.me/submissions/61ca3ce5-93bb-4e41-9a9a-a352308aec82

import Mathlib
import Definitions.hex_68.hex_1a.Def_FixedMachinePrec_Formula
import Definitions.hex_61.hex_1e.Def_FixedMachinePrec_Hierarchy
import Definitions.hex_76.hex_f0.Def_FixedMachinePrec_Separator


open FixedMachinePrec

private theorem ranked_list {N} (p : Fin N → Fin N → Prop) (rank : Fin N → ℕ) (hr : IsTopoRank p rank) :
    ∃ pri : List (Fin N), pri.Nodup ∧ (∀ x, x ∈ pri) ∧ pri.Pairwise (fun x y => rank x < rank y) := by
  let f (x : Fin N) : Fin N := ⟨rank x - 1,by have := hr.1 x;omega⟩
  have inj : Function.Injective f := by
    intro x y e;apply hr.2.1;have h := congrArg Fin.val e; change rank x - 1 = rank y - 1 at h;have := hr.1 x;have := hr.1 y;omega
  let e := Equiv.ofBijective f ⟨inj,Finite.surjective_of_injective inj⟩
  let pri := List.ofFn e.symm
  have hd : pri.Nodup := List.nodup_ofFn_ofInjective e.symm.injective
  have mem (x : Fin N) : x ∈ pri := List.mem_ofFn.mpr ⟨e x,e.symm_apply_apply x⟩
  have index (x : Fin N) : pri.idxOf x = rank x-1 := by
    have hi : (e x).val < pri.length := by simpa [pri] using (e x).isLt
    have he : pri[(e x).val] = x := by simp [pri]
    have eq := hd.idxOf_getElem _ hi
    rw [he] at eq;exact eq
  refine ⟨pri,hd,mem,?_⟩
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj ij
  have ei := index pri[i]; have ej := index pri[j]
  rw [hd.idxOf_getElem i hi] at ei; rw [hd.idxOf_getElem j hj] at ej
  have := hr.1 pri[i];have := hr.1 pri[j];omega


private theorem prefix_threshold {N} (rank : Fin N → ℕ) (hr : ∀ x, 1 ≤ rank x ∧ rank x ≤ N)
    (A B : List (Fin N)) (sort : A.Pairwise (fun x y => rank x < rank y)) (k : ℕ) (hk : k ≤ A.length) :
    ∃ h ≤ N, priorityPrefix (A++B) k = A.toFinset.filter (fun x => rank x ≤ h) := by
  rw [priorityPrefix,List.take_append_of_le_length hk]
  cases k with
  | zero => refine ⟨0,by omega,?_⟩;ext x;simp;have := hr x;omega
  | succ k =>
    have ik : k<A.length := by omega
    refine ⟨rank A[k],(hr _).2,?_⟩
    ext x; simp only [List.mem_toFinset,Finset.mem_filter]
    constructor
    · intro hx
      obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hx
      have hjk : j < k+1 := by simpa [List.length_take,Nat.min_eq_left hk] using hj
      have ja := hjk.trans_le hk
      simp only [List.getElem_take]
      refine ⟨List.getElem_mem ja,?_⟩
      by_cases e : j=k
      · simp [e]
      · exact (List.pairwise_iff_getElem.mp sort j k ja ik (by omega)).le
    · rintro ⟨hx,hle⟩;obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hx
      have h : j<k+1 := by by_contra! hn;exact hle.not_gt (List.pairwise_iff_getElem.mp sort k j ik hj (by omega))
      have jl : j<(A.take (k+1)).length := by simp [List.length_take,Nat.min_eq_left hk,h]
      simpa only [List.getElem_take] using List.getElem_mem jl

private theorem join_blocks {N} {p : Fin N → Fin N → Prop} {U V : Finset (Fin N)} {l r : List (Fin N)}
    (hU : IsIdealIn p V U) (hl : l.Nodup) (hr : r.Nodup) (sl : l.toFinset=U) (sr : r.toFinset=V \ U)
    (ol : l.Pairwise (fun x y => ¬p y x)) (orr : r.Pairwise (fun x y => ¬p y x)) :
    (l++r).Nodup ∧ (l++r).toFinset=V ∧ (l++r).Pairwise (fun x y => ¬p y x) := by
  have lm {x} (h : x∈l) : x∈U := sl ▸ List.mem_toFinset.mpr h
  have rm {x} (h : x∈r) : x∈V \ U := sr ▸ List.mem_toFinset.mpr h
  refine ⟨List.nodup_append.mpr ⟨hl,hr,?_⟩,?_,List.pairwise_append.mpr ⟨ol,orr,?_⟩⟩
  · intro x hx y hy eq;subst y;exact (Finset.mem_sdiff.mp (rm hy)).2 (lm hx)
  · rw [List.toFinset_append,sl,sr];ext x;simp only [Finset.mem_union,Finset.mem_sdiff];have := @hU.1 x;tauto
  · intro x hx y hy pyx;have h := Finset.mem_sdiff.mp (rm hy);exact h.2 (hU.2 x (lm hx) y h.1 pyx)

set_option maxHeartbeats 1600000 in
theorem solution {N : ℕ} (p : Fin N → Fin N → Prop) [DecidableRel p] (hp : IsStrictOrder' p) (rank : Fin N → ℕ) (hr : IsTopoRank p rank)
    (W P G D : Finset (Fin N)) (h : ℕ) (hh : h ≤ N+1)
    (hpP : IsIdealIn p Finset.univ P) (upD : ∀ x ∈ D, ∀ y, p x y → y ∈ D)
    (birth : W \ D ⊆ G) :
    let Q := (G ∩ Atom.rankSuffixSet rank h) ∪ D
    (W ∩ Q ⊆ P) →
    ∃ (A B C T : List (Fin N)),
      let pri := A ++ B ++ C ++ T
      IsPriorityList p W pri ∧
      A.toFinset = (W ∩ P) \ Q ∧ B.toFinset = (W ∩ Q) \ D ∧ C.toFinset = W ∩ D ∧ T.toFinset = W \ P ∧
      (∀ l ∈ [A,B,C,T], l.Pairwise (fun x y => rank x < rank y)) ∧
      priorityPrefix pri A.length = (W ∩ P) \ Q ∧ priorityPrefix pri (A.length+B.length+C.length) = W ∩ P ∧
      (∀ j, A.length ≤ j → j ≤ A.length+B.length+C.length → ∃ t, 1 ≤ t ∧ t ≤ N+1 ∧
        (priorityPrefix pri j = (W ∩ P) \ (D ∪ Atom.rankSuffixSet rank t) ∨
         priorityPrefix pri j = (W ∩ P) \ (D ∩ Atom.rankSuffixSet rank t))) := by
  classical
  let Q := (G ∩ Atom.rankSuffixSet rank h) ∪ D
  dsimp only
  intro cover
  let U2 := W ∩ P
  let U1 := U2 \ D
  let U0 := U2 \ Q
  have qual {x} (wx : x ∈ W) : x ∈ Q ↔ x ∈ D ∨ h ≤ rank x := by
    change x ∈ (G ∩ _) ∪ D ↔ _
    simp only [Atom.rankSuffixSet,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_union,Finset.mem_inter]
    by_cases dx : x∈D <;> simp [dx];exact fun _ => birth (Finset.mem_sdiff.mpr ⟨wx,dx⟩)
  have i2 : IsIdealIn p W U2 := ⟨Finset.inter_subset_left,fun y hy x hx hxy => Finset.mem_inter.mpr ⟨hx,hpP.2 y (Finset.mem_inter.mp hy).2 x (Finset.mem_univ _) hxy⟩⟩
  have i1 : IsIdealIn p U2 U1 := ⟨Finset.sdiff_subset,fun y hy x hx hxy => Finset.mem_sdiff.mpr ⟨hx,fun dx => (Finset.mem_sdiff.mp hy).2 (upD x dx y hxy)⟩⟩
  have i0 : IsIdealIn p U1 U0 := by
    constructor
    · intro x hx;obtain ⟨u,no⟩ := Finset.mem_sdiff.mp hx;exact Finset.mem_sdiff.mpr ⟨u,fun d => no (Finset.mem_union_right _ d)⟩
    · intro y hy x hx xy;obtain ⟨u,no⟩ := Finset.mem_sdiff.mp hx;apply Finset.mem_sdiff.mpr;refine ⟨u,?_⟩
      rw [qual (i2.1 u)];have ny := mt (qual (i2.1 (Finset.mem_sdiff.mp hy).1)).mpr (Finset.mem_sdiff.mp hy).2
      have lt := hr.2.2 x y xy;exact not_or.mpr ⟨no,by omega⟩
  obtain ⟨all,hd,mem,ranked⟩ := ranked_list p rank hr
  let list (X : Finset (Fin N)) := all.filter (fun x => decide (x∈X))
  have set (X : Finset (Fin N)) : (list X).toFinset=X := by ext x;simp [list,mem]
  have nd (X) : (list X).Nodup := hd.filter _
  have sort (X) : (list X).Pairwise (fun x y => rank x < rank y) := ranked.filter _
  have ord (X) := (sort X).imp (fun {x y} h (hy : p y x) => h.asymm (hr.2.2 y x hy))
  let A := list U0; let B := list (U1 \ U0);let C := list (U2 \ U1);let T := list (W \ U2)
  have ab := join_blocks i0 (nd _) (nd _) (set _) (set _) (ord _) (ord _)
  have abc := join_blocks i1 ab.1 (nd _) ab.2.1 (set _) ab.2.2 (ord _)
  have whole := join_blocks i2 abc.1 (nd _) abc.2.1 (set _) abc.2.2 (ord _)
  let pri := A++B++C++T
  have allSet : pri.toFinset=W := whole.2.1
  have priority : IsPriorityList p W pri := by
    refine ⟨whole.1,allSet,?_⟩
    intro x hx y hy xy
    have ix := List.idxOf_lt_length_of_mem (List.mem_toFinset.mp (allSet ▸ hx))
    have iy := List.idxOf_lt_length_of_mem (List.mem_toFinset.mp (allSet ▸ hy))
    by_contra! yx; rcases yx.eq_or_lt with eq|lt
    · have ex := List.getElem_idxOf ix;simp only [←eq] at ex
      have same := ex.symm.trans (List.getElem_idxOf iy);exact hp.1 y (same ▸ xy)
    · have bad := List.pairwise_iff_getElem.mp whole.2.2 _ _ iy ix lt
      change ¬p pri[pri.idxOf x] pri[pri.idxOf y] at bad
      rw [List.getElem_idxOf,List.getElem_idxOf] at bad;exact bad xy
  have aSet : A.toFinset=U0 := set _
  have bSet : B.toFinset=(W∩Q) \ D := by
    rw [show B.toFinset=U1 \ U0 from set _];ext x;simp only [U0,U1,U2,Finset.mem_inter,Finset.mem_sdiff]
    have h := fun (w : x∈W) (q : x∈Q) => cover (Finset.mem_inter.mpr ⟨w,q⟩);tauto
  have cSet : C.toFinset=W∩D := by
    rw [show C.toFinset=U2 \ U1 from set _];ext x;simp only [U1,U2,Finset.mem_inter,Finset.mem_sdiff]
    have h := fun (w : x∈W) (d : x∈D) => cover (Finset.mem_inter.mpr ⟨w,Finset.mem_union_right _ d⟩);tauto
  have tSet : T.toFinset=W \ P := by rw [show T.toFinset=W \ U2 from set _];ext;simp [U2]
  have pr0 : priorityPrefix pri A.length=U0 := by simp only [priorityPrefix,pri,List.append_assoc,List.take_left,aSet]
  have pr2 : priorityPrefix pri (A.length+B.length+C.length)=U2 := by
    rw [show A.length+B.length+C.length=(A++B++C).length by simp only [List.length_append]];simp only [priorityPrefix,pri,List.take_left];exact abc.2.1
  refine ⟨A,B,C,T,priority,aSet,bSet,cSet,tSet,?_,pr0,pr2,?_⟩
  · intro l hl;rcases List.mem_cons.mp hl with rfl|hl;exact sort _
    rcases List.mem_cons.mp hl with rfl|hl;exact sort _
    rcases List.mem_cons.mp hl with rfl|hl;exact sort _
    obtain rfl := List.mem_singleton.mp hl;exact sort _
  · intro j lo hi
    by_cases before : j ≤ A.length+B.length
    · let k := j-A.length
      obtain ⟨t,ht,eq⟩ := prefix_threshold rank hr.1 B (C++T) (sort _) k (by dsimp [k];omega)
      have takeEq : priorityPrefix pri j = U0 ∪ (B.toFinset.filter fun x => rank x ≤ t) := by
        rw [←eq,←aSet];change (pri.take j).toFinset=A.toFinset ∪ ((B++(C++T)).take k).toFinset
        simp only [pri,List.append_assoc,List.take_append,show j-A.length=k from rfl,List.take_of_length_le lo,List.toFinset_append]
      refine ⟨max h (t+1),by omega,by omega,Or.inl ?_⟩
      rw [takeEq,bSet];ext x
      simp only [U0,U2,Atom.rankSuffixSet,Finset.mem_sdiff,Finset.mem_union,Finset.mem_inter,Finset.mem_filter,Finset.mem_univ,true_and]
      by_cases wx : x∈W
      · rw [qual wx];have dom (hx : x∈D ∨ h ≤ rank x) := cover (Finset.mem_inter.mpr ⟨wx,(qual wx).mpr hx⟩)
        clear * - wx dom; by_cases dx : x∈D <;> by_cases px : x∈P <;> by_cases large : h ≤ rank x <;> simp_all [max_le_iff] <;> omega
      · simp [wx]
    · let k := j-(A.length+B.length)
      obtain ⟨t,ht,eq⟩ := prefix_threshold rank hr.1 C T (sort _) k (by dsimp [k];omega)
      have takeEq : priorityPrefix pri j = U1 ∪ (C.toFinset.filter fun x => rank x ≤ t) := by
        rw [←eq];change (pri.take j).toFinset=U1 ∪ ((C++T).take k).toFinset
        have lb : (A++B).length ≤ j := by simp;omega
        rw [show pri=(A++B)++(C++T) by simp [pri,List.append_assoc],List.take_append,List.take_of_length_le lb,List.toFinset_append]
        simp only [List.length_append];rw [show (A++B).toFinset=U1 from ab.2.1]
      refine ⟨t+1,by omega,by omega,Or.inr ?_⟩
      rw [takeEq,cSet];ext x;simp only [U1,U2,Atom.rankSuffixSet,Finset.mem_sdiff,Finset.mem_inter,Finset.mem_filter,Finset.mem_univ,true_and]
      have dom (wx : x∈W) (dx : x∈D) := cover (Finset.mem_inter.mpr ⟨wx,Finset.mem_union_right _ dx⟩)
      clear * - dom;by_cases wx : x∈W <;> by_cases dx : x∈D <;> by_cases px : x∈P <;> simp_all <;> omega
