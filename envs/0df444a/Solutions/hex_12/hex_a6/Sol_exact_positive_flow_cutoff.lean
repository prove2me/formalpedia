-- Prove2me | solution 1 for exact_positive_flow_cutoff
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-11-30T05:25:46.037911+00:00
-- url     : https://prove2.me/submissions/cdf2a48a-7aa5-4856-80b6-50a4c0316f05

import Definitions.hex_b6.hex_43.Def_B66P0618
open PositiveFlow Polynomial
private theorem halve (L : List ℕ) : ∃ M : List ℕ, ∃ p≤1, Bweight L=2*Bweight M+p ∧ M.length+p≤L.length := by
  induction L with
  | nil => exact ⟨[],0,by decide,rfl,by decide⟩
  | cons j L ih =>
    obtain ⟨M,p,hp,e,h⟩ := ih
    have step : Bweight (j::L)=2^j+Bweight L := rfl
    cases j with
    | zero =>
      by_cases z : p=0
      · refine ⟨M,1,le_rfl,?_,?_⟩ <;> simp [step,e,z] at * <;> omega
      · refine ⟨0::M,0,by decide,?_,?_⟩
        · change 1+Bweight L=2*(1+Bweight M)+0; omega
        · simp; omega
    | succ j =>
      refine ⟨j::M,p,hp,?_,?_⟩
      · change 2^(j+1)+Bweight L=2*(2^j+Bweight M)+p; rw [pow_succ]; omega
      · simp; omega
private theorem obstruct (k : ℕ) (L : List ℕ) (h : 2^k∣Bweight L+1) : k≤L.length := by
  induction k generalizing L with
  | zero => omega
  | succ k ih =>
    obtain ⟨a,ea⟩ := h
    obtain ⟨M,p,hp,e,hL⟩ := halve L
    rw [pow_succ,Nat.mul_comm (2^k) 2,Nat.mul_assoc] at ea
    have one : p=1 := by omega
    have E : Bweight M+1=2^k*a := by omega
    have H := ih M ⟨a,E⟩
    omega
private theorem binaryLift (k m : ℕ) (lt : m<2^k) : ∃ L : List ℕ,Bweight L=m ∧ L.length≤k ∧ (L.length=k → m+1=2^k) := by
  induction k generalizing m with
  | zero => have z : m=0 := by simp at lt; omega
            subst m; exact ⟨[],rfl,le_rfl,fun _ => rfl⟩
  | succ k ih =>
    have h : m/2<2^k := by rw [pow_succ] at lt; omega
    obtain ⟨L,eq,cap,full⟩ := ih (m/2) h
    let S := L.map Nat.succ
    have shift (L : List ℕ) : Bweight (L.map Nat.succ)=2*Bweight L := by
      induction L with
      | nil => rfl
      | cons a L t => change 2^(a+1)+Bweight (List.map Nat.succ L)=2*(2^a+Bweight L); rw [t,pow_succ]; omega
    have w : Bweight S=2*Bweight L := shift L
    by_cases e : m%2=0
    · refine ⟨S,by omega,?_,?_⟩ <;> simp [S] <;> omega
    · have one : m%2=1 := by omega
      refine ⟨0::S,?_,by simpa [S] using Nat.succ_le_succ cap,?_⟩
      · change 1+Bweight S=m; omega
      · intro len; have H := full (by simpa [S] using Nat.succ.inj len); rw [pow_succ]; omega
private theorem covers (r h : ℕ) (hp : 0<h) (hu : h≤cutoff r) : appears r h := by
  unfold cutoff at hu
  obtain ⟨L,e,cap,full⟩ := binaryLift (r+1) (h-1) (by omega)
  refine ⟨L,?_,by omega⟩
  have H : L.length≠r+1 := by intro z; have E := full z; omega
  omega
private theorem sumPos (q h : ℕ) (hh : 0<h) (hq : h≤q) : filterAt q (fun _ => 1) h=1 := by
  unfold filterAt; simp only [one_mul]
  have z : (∑ i∈Finset.range (h+1), (h.choose i:F))=0 := by
    have e := congrArg (fun n : ℕ => (n:F)) (Nat.sum_range_choose h)
    simpa [Nat.cast_sum,Nat.cast_pow,show (2:F)=0 by decide,hh.ne'] using e
  rw [Finset.sum_range_succ'] at z; simp only [Nat.choose_zero_right,Nat.cast_one] at z
  have eq : (∑ i∈Finset.range h, (h.choose (i+1):F))=1 := by
    rcases (show ∀ x : F, x=0 ∨ x=1 by decide) (∑ i∈Finset.range h, (h.choose (i+1):F)) with e|e
    · simp [e] at z
    · exact e
  rw [←eq]; symm; apply Finset.sum_subset (Finset.range_mono hq)
  intro i hi ho; have H : h < i+1 := by simp [Finset.mem_range] at ho; omega
  simp [Nat.choose_eq_zero_of_lt H]
private theorem sameLow (h k i : ℕ) (lt : i<2^k) : (h.choose i:F)=((h%2^k).choose i:F) := by
  let m := 2^k
  let Xp := (X : F[X])
  have ident : (Xp+1)^m=Xp^m+1 := by simpa [m] using (add_pow_char_pow (Xp) (1:F[X]) 2 k)
  have helper (j : ℕ) : Xp^m∣(Xp^m+1)^j-1 := by
    induction j with
    | zero => simp
    | succ j ih =>
      obtain ⟨z,hz⟩ := ih
      refine ⟨z+(Xp^m+1)^j,?_⟩
      rw [pow_succ,mul_add,mul_one,mul_add,←hz]; ring
  obtain ⟨z,hz⟩ := helper (h/m)
  have main : (Xp+1)^h=(Xp+1)^(h%m)+Xp^m*((Xp+1)^(h%m)*z) := by
    conv_lhs => rw [←Nat.mod_add_div h m,pow_add,pow_mul,ident]
    have E : (Xp^m+1)^(h/m)=Xp^m*z+1 := (sub_eq_iff_eq_add).mp hz
    rw [E]; ring
  have eq := congrArg (fun p : F[X] => p.coeff i) main
  simpa [Xp,m,coeff_X_add_one_pow,coeff_X_pow_mul',not_le_of_gt lt] using eq
private theorem upper (r : ℕ) : works r (cutoff r) := by
  refine ⟨fun _ => 1,?_⟩; rintro h ⟨L,len,rfl⟩
  have notdvd : ¬2^(r+1)∣Bweight L+1 := fun h => by have := obstruct (r+1) L h; omega
  let h := Bweight L+1; let m := 2^(r+1)
  have pos : 0<h%m := Nat.pos_of_ne_zero (fun z => notdvd (Nat.dvd_of_mod_eq_zero z))
  have cap : h%m≤cutoff r := by have H := Nat.mod_lt h (Nat.two_pow_pos (r+1)); change h%2^(r+1)≤2^(r+1)-1; omega
  refine Eq.trans ?_ (sumPos (cutoff r) _ pos cap)
  unfold filterAt
  exact Finset.sum_congr rfl (fun i hi => congrArg (fun z : F => 1*z) (sameLow h (r+1) (i+1) (by simp only [Finset.mem_range,cutoff] at hi; omega)))
private theorem lower (r q : ℕ) (w : works r q) : cutoff r≤q := by
  classical
  obtain ⟨a,win⟩ := w
  let c := fun j => if j≤q then a j else 0
  have rows (h : ℕ) (hp : 0<h) (hu : h≤cutoff r) : filterAt h c h=1 := by
    have H := win h (covers r h hp hu)
    show filterAt h c h=1
    have e : filterAt h c h=filterAt q a h := by
      let m := min h q
      have lhs : filterAt m a h=filterAt h c h := by
        unfold filterAt; rw [←Finset.sum_subset (Finset.range_mono (min_le_left h q)) (f:=fun i => c (i+1)*(h.choose (i+1):F))]
        · apply Finset.sum_congr rfl; intro i hi
          have hq : i+1≤q := (Nat.succ_le_of_lt (Finset.mem_range.mp hi)).trans (min_le_right h q)
          simp [c,hq]
        · intro i hi ho
          have iq : ¬i+1≤q := by simp [Finset.mem_range] at hi ho; omega
          simp [c,iq]
      have rhs : filterAt m a h=filterAt q a h := by
        unfold filterAt; apply Finset.sum_subset (Finset.range_mono (min_le_right h q)); intro i hi ho
        have ih : h < i+1 := by simp [Finset.mem_range,m] at hi ho; omega
        simp [Nat.choose_eq_zero_of_lt ih]
      exact lhs.symm.trans rhs
    exact e.trans H
  have all (h : ℕ) (hp : 0<h) (hu : h≤cutoff r) : c h=1 := by
    induction h using Nat.strong_induction_on with
    | h h ih =>
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h≠0)
      have eq := (rows (k+1) hp hu).trans (sumPos (k+1) (k+1) hp le_rfl).symm
      have pre : (∑ i∈Finset.range k,c (i+1)*((k+1).choose (i+1):F))=(∑ i∈Finset.range k,(1:F)*((k+1).choose (i+1):F)) := by
        apply Finset.sum_congr rfl; intro i hi; rw [ih (i+1) (by have := Finset.mem_range.mp hi; omega) (by omega) (by have := Finset.mem_range.mp hi; omega)]
      unfold filterAt at eq; rw [Finset.sum_range_succ,Finset.sum_range_succ,pre] at eq; simpa using eq
  by_contra! lt
  have H := all (q+1) (by omega) (by omega)
  simp [c] at H
theorem solution (r : ℕ) : PositiveFlow.works r (PositiveFlow.cutoff r) ∧ (∀ q, PositiveFlow.works r q → PositiveFlow.cutoff r≤q) := by
  exact ⟨upper r,lower r⟩
