-- Prove2me | solution 1 for TCS500.Atlas.pratt_threshold_binary_certificates
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-15T04:13:12.968635+00:00
-- url     : https://prove2.me/submissions/35d6eaec-815d-4c12-ab6a-ed67c8524486

import Mathlib
import Definitions.hex_6c.hex_bf.Def_AtlasPrattFactorThreshold
open AtlasPratt AtlasA
private abbrev Primes (A : List Nat) := ∀ p ∈ A, Nat.Prime p
private abbrev Good (S : Stack) := ∀ A ∈ S, Primes A
private abbrev runOps (n : Nat) (ops : List Op) (s : Stack) :=
  ops.foldlM (fun S op => step n op S) s

private theorem mem_of_prime_dvd {p : Nat} (hp : p.Prime) (A : List Nat)
    (hA : Primes A) (hd : p ∣ A.prod) : p ∈ A := by
  induction A with
  | nil => exact (hp.not_dvd_one hd).elim
  | cons a A ih =>
    rcases hp.dvd_mul.mp hd with ha | h
    · exact List.mem_cons.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (hA _ (by simp))).mp ha))
    · exact List.mem_cons_of_mem _ (ih (fun q hq => hA _ (List.mem_cons_of_mem _ hq)) h)

private theorem soundStep {cap : Nat} (o : Op) (S R : Stack) (gs : Good S)
    (h : step cap o S = some R) : Good R := by
  cases o with
  | two =>
    simp only [step] at h; split at h
    · cases h; simpa [Good,Primes,Nat.prime_two] using gs
    · contradiction
  | mul =>
    rcases S with _ | ⟨B,_ | ⟨A,S⟩⟩ <;> try contradiction
    simp only [step] at h
    split at h
    · cases h
      simp only [Good,List.mem_cons,forall_eq_or_imp] at *
      exact ⟨fun q hq => (List.mem_append.mp hq).elim (gs.2.1 q) (gs.1 q),gs.2.2⟩
    · contradiction
  | lucas a =>
    rcases S with _ | ⟨A,S⟩ <;> try contradiction
    simp only [step] at h
    split at h
    case isTrue cond =>
      cases h
      obtain ⟨_,_,power,tests⟩ := cond
      have ap : Primes A := gs _ (by simp)
      have hp : (A.prod+1).Prime := lucas_primality _ (a : ZMod (A.prod+1)) power (by
        intro q hq hd
        have mem := mem_of_prime_dvd hq A ap (by simpa using hd)
        exact of_decide_eq_true (List.all_eq_true.mp tests q mem))
      simpa [Good,Primes] using And.intro hp (show Good S from fun B hB => gs B (List.mem_cons_of_mem _ hB))
    case isFalse => contradiction

private theorem soundRun (n : Nat) (ops : List Op) (S R : Stack) (gs : Good S)
    (h : runOps n ops S = some R) : Good R := by
  induction ops generalizing S with
  | nil => cases h; exact gs
  | cons o os ih =>
    cases eq : step n o S with
    | none => simp [runOps,List.foldlM_cons,eq] at h
    | some U =>
      exact ih U (soundStep o S U gs eq) (by simpa [runOps,List.foldlM_cons,eq] using h)

private structure Builds (cap n : Nat) (ops : List Op) : Prop where
  result : ∃ A : List Nat, A.prod = n ∧ Primes A ∧ ∀ S : Stack, runOps cap ops S = some (A :: S)
  lits : ∀ a, Op.lucas a ∈ ops → a < cap

private theorem twoBuild {cap : Nat} (hc : 2 ≤ cap) : Builds cap 2 [.two] :=
  ⟨⟨[2],by simp,by simp [Primes,Nat.prime_two],fun S => by simp [runOps,step,hc]⟩,by simp⟩

private theorem mulBuild {cap m n : Nat} {xs ys : List Op}
    (hx : Builds cap m xs) (hy : Builds cap n ys) (hc : m*n ≤ cap) :
    Builds cap (m*n) (xs ++ ys ++ [.mul]) := by
  obtain ⟨A,ha,pa,ra⟩ := hx.result
  obtain ⟨B,hb,pb,rb⟩ := hy.result
  refine ⟨⟨A++B,by simp [ha,hb],fun q h => (List.mem_append.mp h).elim (pa q) (pb q),?_⟩,?_⟩
  · intro S
    simp only [runOps] at ra rb ⊢
    simp only [List.foldlM_append,ra,rb]
    simp [step,ha,hb,hc]
  · intro a h
    simp only [List.mem_append,List.mem_singleton,reduceCtorEq,or_false] at h
    exact h.elim (hx.lits a) (hy.lits a)

private theorem liftPrime {cap m : Nat} {xs : List Op} (b : Builds cap m xs)
    (hp : (m+1).Prime) (hc : m+1 ≤ cap) :
    ∃ a, Builds cap (m+1) (xs ++ [.lucas a]) := by
  obtain ⟨A,ha,pa,ra⟩ := b.result
  subst m
  obtain ⟨u,pow,tests⟩ := reverse_lucas_primality _ hp
  have ha' : u.val < A.prod+1 := ZMod.val_lt _
  have tst : A.all (fun q => decide ((u.val : ZMod (A.prod+1)) ^ ((A.prod+1-1)/q) ≠ 1)) = true := by
    apply List.all_eq_true.mpr
    intro q hq
    simpa using tests q (pa q hq) (by simpa using List.dvd_prod hq)
  refine ⟨u.val,⟨⟨[A.prod+1],by simp,by simpa [Primes] using hp,?_⟩,?_⟩⟩
  · intro S
    simp only [runOps] at ra ⊢
    simp only [List.foldlM_append,ra]
    have ex : step cap (.lucas u.val) (A :: S) = some ([A.prod+1] :: S) := by
      simp only [step]; rw [if_pos ⟨hc,ha',by simpa using pow,tst⟩]
    simp [ex]
  · intro a mem
    rcases List.mem_append.mp mem with h | h
    · exact b.lits a h
    · have eq : a = u.val := by simpa using h
      omega

private theorem log_mul {a b : Nat} (ha : 0 < a) (hb : 0 < b) :
    a.log2+b.log2 ≤ (a*b).log2 := by
  apply (Nat.le_log2 (Nat.mul_ne_zero (by omega) (by omega))).mpr
  rw [pow_add]; exact Nat.mul_le_mul (Nat.log2_self_le ha.ne') (Nat.log2_self_le hb.ne')

private theorem build {cap n : Nat} (hn : 2 ≤ n) (hc : n ≤ cap) :
    ∃ ops, Builds cap n ops ∧ ops.length+1 ≤ 4*n.log2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases p : n.Prime
    · rcases p.eq_two_or_odd with rfl | odd
      · exact ⟨_,twoBuild hc,by decide⟩
      · by_cases eq : n = 3
        · subst n
          obtain ⟨a,h⟩ := liftPrime (twoBuild (by omega : 2 ≤ cap)) (by decide) hc
          exact ⟨_,h,by change 2+1 ≤ 4*Nat.log2 3; decide⟩
        · let k := n/2
          have decomp : n = (2*k)+1 := by dsimp [k]; omega
          have hk : 2 ≤ k := by dsimp [k]; omega
          obtain ⟨xs,hx,len⟩ := ih k (by dsimp [k]; omega) hk (by omega)
          have m := mulBuild (twoBuild (by omega : 2 ≤ cap)) hx (by omega : 2*k ≤ cap)
          obtain ⟨a,h⟩ := liftPrime m (decomp ▸ p) (decomp ▸ hc)
          have growth : k.log2+1 ≤ n.log2 := by
            apply (Nat.le_log2 (by omega)).mpr
            rw [pow_succ]
            have := Nat.log2_self_le (by omega : k ≠ 0)
            omega
          exact ⟨_,decomp.symm ▸ h,by simp only [List.length_append,List.length_cons,List.length_nil]; omega⟩
    · obtain ⟨a,⟨b,eq⟩,na,nn⟩ := Nat.exists_dvd_of_not_prime hn p
      have ha : 2 ≤ a := by by_contra! h; interval_cases a <;> simp_all
      have hb : 2 ≤ b := by by_contra! h; interval_cases b <;> simp_all
      have al : a < n := by rw [eq]; nlinarith
      have bl : b < n := by rw [eq]; nlinarith
      obtain ⟨xs,hx,lx⟩ := ih a al ha (by omega)
      obtain ⟨ys,hy,ly⟩ := ih b bl hb (by omega)
      subst n
      have growth := log_mul (by omega : 0 < a) (by omega : 0 < b)
      exact ⟨_,mulBuild hx hy hc,by simp only [List.length_append,List.length_singleton]; omega⟩

private theorem num_bound (xs : Bits) : number xs < 2^xs.length := by
  induction xs with
  | nil => decide
  | cons b xs ih => exact Nat.bit_lt_two_pow_succ_iff.mpr ih

private theorem num_test (xs : Bits) (i : Nat) : (number xs).testBit i = xs[i]?.getD false := by
  induction xs generalizing i with
  | nil => simp [number]
  | cons b xs ih => cases i <;> simp [number,Nat.testBit_bit_succ,ih]

private theorem num_digits {w a : Nat} (h : a < 2^w) : number (digits w a) = a := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [num_test]
  by_cases hi : i < w
  · simp [digits,hi]
  · rw [List.getElem?_eq_none (by simpa [digits] using Nat.le_of_not_gt hi)]
    exact (Nat.testBit_eq_false_of_lt (h.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))).symm

private def emit (w : Nat) : Op → Bits
  | .two => [false]
  | .mul => [true,false]
  | .lucas a => true :: true :: digits w a

private theorem read_emit (w fuel : Nat) (ops : List Op) (tail : Bits)
    (valid : ∀ a, Op.lucas a ∈ ops → a < 2^w) (room : ops.length ≤ fuel) :
    readOps w fuel (ops.flatMap (emit w) ++ tail) =
      (readOps w (fuel-ops.length) tail).map (ops ++ ·) := by
  induction ops generalizing fuel with
  | nil => simp
  | cons o rest ih =>
    cases fuel with
    | zero => simp at room
    | succ k =>
      have hr : rest.length ≤ k := by simpa using room
      have next := ih k (fun a h => valid a (List.mem_cons_of_mem _ h)) hr
      cases o with
      | two => simp [emit,readOps,next,Function.comp_def]
      | mul => simp [emit,readOps,next,Function.comp_def]
      | lucas a =>
        have hw : (digits w a).length = w := by simp [digits]
        have hv := num_digits (valid a List.mem_cons_self)
        have hread (s : Bits) : w ≤ (digits w a ++ s).length := by simp [hw]
        have dt (s : Bits) : (digits w a ++ s).drop w = s := by
          conv_lhs => arg 1; rw [← hw]
          simp
        have tk (s : Bits) : (digits w a ++ s).take w = digits w a := by
          conv_lhs => arg 1; rw [← hw]
          simp
        simp [emit,readOps,List.append_assoc,hw,dt,tk,hv,next,Function.comp_def]

private theorem encode_lengths (w : Nat) (ops : List Op) :
    ops.length ≤ (ops.flatMap (emit w)).length ∧ (ops.flatMap (emit w)).length ≤ ops.length*(w+2) := by
  induction ops with
  | nil => simp
  | cons o os ih =>
    cases o <;> simp only [List.flatMap_cons,List.length_append,emit,List.length_cons,
      List.length_nil,digits,List.length_map,List.length_range,Nat.succ_mul] <;> omega

private theorem range_input (x : Bits) (n b : Nat) (h : operands x = (n,b)) (hn : 2 ≤ n) :
    n < 2^x.length := by
  simp only [operands] at h
  split at h
  case h_1 body heq =>
    split at h
    · cases h
      apply lt_of_lt_of_le (num_bound _)
      apply Nat.pow_le_pow_right (by decide)
      simp only [List.length_take]
      exact le_trans (min_le_left _ _) (List.takeWhile_prefix id).length_le
    · cases h; omega
  case h_2 => cases h; omega

private theorem spec_list (n b : Nat) (A : List Nat) (pn : A.prod = n) (pa : Primes A)
    (hn : 2 ≤ n) : (2 ≤ n ∧ ∃ p : Nat, p.Prime ∧ p ∣ n ∧ p ≤ b) ↔
      A.any (fun p => decide (p ≤ b)) = true := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨_,p,hp,hd,hb⟩
    exact ⟨p,mem_of_prime_dvd hp A pa (pn ▸ hd),by simpa⟩
  · rintro ⟨p,ha,hb⟩
    exact ⟨hn,p,pa p ha,pn ▸ List.dvd_prod ha,of_decide_eq_true hb⟩

private theorem sound (x w : Bits) (side : Bool) (h : check x w = some side) :
    threshold x ↔ side = true := by
  generalize e : operands x = nb
  obtain ⟨n,b⟩ := nb
  simp only [check,e] at h
  simp only [threshold,e]
  by_cases small : n < 2
  · simp [small] at h
    simp [h.2,show ¬ 2 ≤ n by omega]
  · simp only [small,if_false] at h
    cases read : readOps x.length w.length w with
    | none => simp [read] at h
    | some ops =>
      cases r : runOps n ops [] with
      | none => simp [read,r] at h
      | some S =>
        rcases S with _ | ⟨A,_ | ⟨B,rest⟩⟩ <;> simp [read,r] at h
        rw [← h.2]
        exact spec_list n b A h.1 (soundRun _ _ _ _ (by simp [Good]) r A (by simp)) (by omega)

private theorem complete (x : Bits) :
    ∃ w : Bits, w.length ≤ budget x.length ∧ ∃ side : Bool, check x w = some side := by
  generalize e : operands x = nb
  obtain ⟨n,b⟩ := nb
  by_cases small : n < 2
  · exact ⟨[],by simp, false, by simp [check,e,small]⟩
  obtain ⟨ops,hops,len⟩ := build (cap := n) (by omega : 2 ≤ n) le_rfl
  obtain ⟨A,prod,_,run⟩ := hops.result
  have range := range_input x n b e (by omega)
  let w := ops.flatMap (emit x.length)
  obtain ⟨fits,cost⟩ := encode_lengths x.length ops
  have parse : readOps x.length w.length w = some ops := by
    have hr := read_emit x.length w.length ops [] (fun a h => (hops.lits a h).trans range) fits
    have empty (f : Nat) : readOps x.length f [] = some [] := by cases f <;> rfl
    simpa only [List.append_nil,empty,Option.map_some] using hr
  have hn : n.log2 < x.length := (Nat.log2_lt (by omega)).mpr range
  refine ⟨w,cost.trans (Nat.mul_le_mul_right _ (by omega : ops.length ≤ 4*(x.length+1))),A.any (fun p => decide (p ≤ b)),?_⟩
  have run' := run []
  simp only [runOps] at run'
  simp [check,e,small,parse,run',prod]

theorem solution :
    (∀ x w side, check x w = some side → (threshold x ↔ side = true)) ∧
    (∀ x : Bits, ∃ w : Bits, w.length ≤ budget x.length ∧ ∃ side : Bool, check x w = some side) ∧
    (∀ n b : Nat, ∃ x : Bits, operands x = (n,b)) := by
  refine ⟨sound,complete,?_⟩
  intro n b
  let u := digits (n.log2+1) n
  let v := digits (b.log2+1) b
  exact ⟨pair u v,by simp [operands,pair,pack,List.append_assoc,u,v,num_digits Nat.lt_log2_self]⟩
