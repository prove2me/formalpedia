-- Prove2me | solution 1 for Sublemma.OEIS.oeis_a003319
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T03:09:28.049697+00:00
-- url     : https://prove2.me/submissions/1f445fc8-48fa-4092-8b6a-f71e5874d940

import Mathlib
import Definitions.hex_d4.hex_91.Def_Sublemma_Rem_oeis_a003319

set_option autoImplicit false

open Problem

/-! The factorial array counts all paths. Decomposition at the first return
and decomposition of permutations at the least invariant prefix give the
same convolution. -/
open Equiv Finset Problem
private def B (n k : ℕ) := (n+1).factorial*(k+n).choose n

private lemma step (n k : ℕ) : B (n+1) k =
    (k+1)*B n (k+1)+∑ j ∈ range (k+1), B n j := by
  unfold B
  rw [←mul_sum,Nat.sum_range_add_choose,Nat.factorial_succ (n+1)]
  have h := Nat.choose_mul_succ_eq (k+n) n
  have g := Nat.add_one_mul_choose_eq (k+n) n
  rw [show k+n+1-n=k+1 by omega] at h
  rw [show k+1+n=k+n+1 by omega, ←Nat.add_assoc k n 1]
  nlinarith [congrArg (fun z : ℕ => (n+1).factorial*z) h,
    congrArg (fun z : ℕ => (n+1).factorial*z) g]

private lemma at_zero (n : ℕ) : B n 0=(n+1).factorial := by simp [B]

private lemma first_return (n k : ℕ) : B n (k+1)=A n k+
    ∑ j ∈ range n, A j k * B (n-1-j) 0 := by
  induction n generalizing k with
  | zero => simp [B,A]
  | succ n ih =>
    rw [step,sum_range_succ' (fun u => B n u),ih k.succ]
    simp_rw [ih]
    rw [sum_add_distrib,mul_add,mul_sum,sum_comm (f:=fun x j => A j x * _)]
    rw [sum_range_succ' (fun j => A j k * B (n+1-1-j) 0)]
    have term (j r : ℕ) : A (j+1) k*r=(k+2)*(A j (k+1)*r)+(∑ x ∈ range (k+1), A j x)*r := by
      rw [A,add_mul,mul_assoc]
    simp only [Nat.add_sub_cancel,Nat.sub_zero,term,show A 0 k=1 from rfl,one_mul,
      sum_add_distrib,Nat.sub_sub,Nat.add_comm 1,Nat.succ_eq_add_one,sum_mul]
    rw [A]
    simp only [show k+1+1=k+2 by omega]
    ac_nf
    omega

private lemma convolution (n : ℕ) :
    (n+2).factorial=(n+1).factorial+A n 0+
      ∑ j ∈ range n, A j 0*(n-j).factorial := by
  have h := step n 0
  simp only [zero_add,one_mul,sum_range_one,first_return,at_zero] at h
  convert h using 1
  rw [add_comm _ (n+1).factorial, add_assoc]
  congr 1
  congr 1
  apply sum_congr rfl
  intro j hj
  have := mem_range.mp hj
  rw [show n-1-j+1=n-j by omega]

private abbrev P (n : ℕ) := Perm (Fin n)
variable {n j t : ℕ}
private def Keeps (s : P n) (j : ℕ) := ∀ i : Fin n, i.val < j → (s i).val < j
private noncomputable def first (s : P n) := sInf {j : ℕ | 0 < j ∧ Keeps s j}
private lemma spec (s : P n) (hn : 0 < n) :
    0 < first s ∧ Keeps s (first s) ∧ first s ≤ n := by
  have m : n ∈ {j : ℕ | 0 < j ∧ Keeps s j} := ⟨hn,fun i _ => (s i).isLt⟩
  exact ⟨(Nat.sInf_mem ⟨_,m⟩).1,(Nat.sInf_mem ⟨_,m⟩).2,Nat.sInf_le m⟩
private lemma least (s : P n) (hj : 0 < j) (h : Keeps s j) : first s ≤ j :=
  Nat.sInf_le (show j ∈ {u : ℕ | 0<u ∧ Keeps s u} from ⟨hj,h⟩)

private def split (h : j ≤ n) : (Fin j ⊕ Fin (n-j)) ≃ Fin n :=
  finSumFinEquiv.trans (finCongr (by omega))
private def join (h : j ≤ n) (p : P j) (q : P (n-j)) :=
  (split h).permCongr (p.sumCongr q)

private lemma keeps_join (h : j ≤ n) (p : P j) (q : P (n-j)) (ht : t ≤ j) :
    Keeps (join h p q) t ↔ Keeps p t := by
  have left (i : Fin j) : (join h p q (split h (.inl i))).val=(p i).val := by
    simp [join,permCongr_apply,split]
  constructor
  · exact fun s i hi => left i ▸ s (split h (.inl i)) hi
  · intro s i hi
    let a : Fin j := ⟨i.val,by omega⟩
    rw [show i = split h (.inl a) from Fin.ext rfl,left]
    exact s a hi

private lemma represent (h : j ≤ n) (s : P n) (hs : Keeps s j) :
    ∃ p q, join h p q = s := by
  let e := split h
  let u := e.symm.permCongr s
  have maps : Set.MapsTo u (Set.range Sum.inl) (Set.range Sum.inl) := by
    rintro _ ⟨i,rfl⟩
    have val : (e (u (.inl i))).val < j := by
      simpa [u,permCongr_apply] using hs (e (.inl i)) i.isLt
    cases v : u (.inl i) with
    | inl x => exact ⟨x,rfl⟩
    | inr y =>
      rw [v] at val
      change j+y.val<j at val
      omega
  obtain ⟨⟨p,q⟩,hp⟩ := Perm.mem_sumCongrHom_range_of_perm_mapsTo_inl maps
  exact ⟨p,q,(congrArg e.permCongr hp).trans (e.permCongr.apply_symm_apply s)⟩

private noncomputable def ix (s : P (n+1)) : Fin (n+1) :=
  ⟨first s-1,by have := spec s (by omega);omega⟩
private lemma ix_iff (s : P (n+1)) (i : Fin (n+1)) :
    ix s=i ↔ first s=i.val+1 := by
  have := (spec s (by omega)).1
  rw [Fin.ext_iff]
  change first s-1=i.val ↔ _
  omega

private lemma fiber (i : Fin (n+1)) :
    Nonempty (({p : P (i.val+1) // IsConnected p} × P (n-i)) ≃ {s // ix s=i}) := by
  classical
  let j:=i.val+1
  have hj : j≤n+1 := i.isLt
  have jp : 0<j := Nat.zero_lt_succ _
  have E : n-i=n+1-j := by dsimp [j];omega
  rw [E]
  let combine (v : {p : P j // IsConnected p} × P (n+1-j)) :
      {s // ix s=i} := by
    let w:=join hj v.1.val v.2
    refine ⟨w,(ix_iff w i).2 ?_⟩
    have bound := least w jp ((keeps_join hj _ _ le_rfl).2 (fun x _ => (v.1.val x).isLt))
    have ⟨pos,keep,_⟩ := spec w (by omega)
    exact le_antisymm bound (le_of_not_gt (fun h =>
      v.1.2 _ pos h ((keeps_join hj _ _ bound).1 keep)))
  refine ⟨Equiv.ofBijective combine ⟨?_,?_⟩⟩
  · rintro ⟨⟨p,hp⟩,q⟩ ⟨⟨r,hr⟩,t⟩ h
    have e : (p,q)=(r,t) := Perm.sumCongrHom_injective
      ((split hj).permCongr.injective (congrArg Subtype.val h))
    cases e
    rfl
  · rintro ⟨s,hs⟩
    have eq : first s=j := (ix_iff s i).1 hs
    obtain ⟨p,q,hpq⟩ := represent hj s (eq ▸ (spec s (by omega)).2.1)
    refine ⟨(⟨p,?_⟩,q),Subtype.ext hpq⟩
    intro t tp tj ht
    have := least s tp (hpq ▸ (keeps_join hj p q tj.le).2 ht)
    omega
private lemma blocks (n : ℕ) :
    (n+1).factorial=∑ j ∈ range (n+1), a (j+1)*(n-j).factorial := by
  classical
  have h := Nat.card_congr (Equiv.sigmaFiberEquiv (@ix n))
  rw [Nat.card_sigma,Nat.card_perm,Nat.card_fin] at h
  rw [←h,←Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro i _
  simpa only [a,P,Nat.card_prod,Nat.card_perm,Nat.card_fin] using (Nat.card_congr (fiber i).some).symm

private lemma agree (n : ℕ) : a (n+2)=A n 0 := by
  have one : a 1=1 := by simpa using (blocks 0).symm
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have f := blocks (n+1)
    rw [sum_range_succ,sum_range_succ' (fun j => a (j+1)*((n+1)-j).factorial)] at f
    simp [one] at f
    have s : ∑ j ∈ range n, a (j+2)*(n-j).factorial =
        ∑ j ∈ range n, A j 0*(n-j).factorial :=
      sum_congr rfl fun j hj => by rw [ih j (mem_range.mp hj)]
    change (n+2).factorial = _ + a (n+2) at f
    rw [s] at f
    have := convolution n
    omega

theorem solution : ∀ n : ℕ, 1 < n → a n = A (n - 2) 0 := by
  rintro (_|_|n) hn <;> first | omega | exact agree n
