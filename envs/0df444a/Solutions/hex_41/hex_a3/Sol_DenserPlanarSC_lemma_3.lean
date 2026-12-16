-- Prove2me | solution 1 for DenserPlanarSC.lemma_3
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-16T04:29:09.394728+00:00
-- url     : https://prove2.me/submissions/bef714fa-14d3-4752-91c6-a59be28783be

import Mathlib
import Definitions.hex_a3.hex_7b.Def_DenserPlanarSC_SkewTreeQROM

set_option autoImplicit false

noncomputable section
open DenserPlanarSC
variable {w : ℕ}

private abbrev E (p : ℕ) := Nat.bit false p
private abbrev O (p : ℕ) := Nat.bit true p

private lemma bitInj {a b : Bool} {p q : ℕ} :
    Nat.bit a p = Nat.bit b q ↔ a = b ∧ p = q := by
  cases a <;> cases b <;> simp <;> omega

private lemma band (a b : Bool) (p q : ℕ) :
    Nat.bit a p &&& Nat.bit b q = Nat.bit (a && b) (p &&& q) :=
  Nat.bitwise_bit (f := Bool.and) rfl a p b q

private def sel (d x : ℕ) : Bool := decide (bitSubset d x)
private lemma selBit (a b : Bool) (d x : ℕ) :
    sel (Nat.bit a d) (Nat.bit b x) = ((!a || b) && sel d x) := by
  apply Bool.eq_iff_iff.mpr
  simp only [sel,Bool.and_eq_true,decide_eq_true_eq]
  simp only [bitSubset,band,bitInj]
  cases a <;> cases b <;> simp

@[simp] private lemma selZero (x : ℕ) : sel 0 x = true := by simp [sel,bitSubset]
private lemma parO (p : ℕ) : par (O p) = E p := by
  unfold par
  rw [show O p - 1 = E p by simp [E,O], band,Nat.and_self]
  rfl
private lemma parE (p : ℕ) : par (E p) = E (par p) := by
  by_cases hp : p = 0
  · subst p; rfl
  unfold par
  rw [show E p - 1 = O (p-1) by simp [E,O]; omega, band]
  rfl
private lemma pbO (p : ℕ) : pbit (O p) = 1 := by
  rw [pbit,parO]; simp [O,E]
private lemma pbE (p : ℕ) : pbit (E p) = E (pbit p) := by
  rw [pbit,parE]; simp [pbit,E,Nat.mul_sub]
private lemma idxE {p : ℕ} (hp : p ≠ 0) : bIdx (E p) = bIdx p + 1 := by
  have h : pbit p ≠ 0 := Nat.sub_ne_zero_of_lt (par_lt hp)
  rw [bIdx,pbE,show E (pbit p) = pbit p * 2 by simp [E,mul_comm]]
  exact Nat.log_mul_base (by decide) h
private lemma eneq {p : ℕ} : E p ≠ 0 ↔ p ≠ 0 := by simp [E]
private lemma oneq (p : ℕ) : O p ≠ 0 := by simp [O]
private lemma subO (p d : ℕ) : InSub (O p) d ↔ d = O p := by
  simp only [InSub,pbO,Nat.mod_one,Nat.sub_zero]

private lemma subE (p d : ℕ) (a : Bool) :
    InSub (E p) (Nat.bit a d) ↔ InSub p d := by
  unfold InSub
  rw [pbE]
  by_cases h : pbit p = 0
  · rw [h]; cases a <;> simp [E,eq_comm]
  have lt := Nat.mod_lt d (Nat.pos_of_ne_zero h)
  have hm : (2*d+1) % (2*pbit p) = 2*(d%pbit p)+1 := by
    rw [Nat.add_mod, Nat.mul_mod_mul_left, Nat.mod_eq_of_lt (show 1 < 2*pbit p by omega),
      Nat.mod_eq_of_lt (by omega)]
  cases a <;> simp only [E,Nat.bit_false,Nat.bit_true,Nat.mul_mod_mul_left,hm] <;> omega

private lemma xorE (a : Bool) (d p : ℕ) :
    Nat.bit a d ^^^ E p = Nat.bit a (d ^^^ p) := by
  rw [Nat.xor_bit]; cases a <;> rfl
private lemma xorOne (p : ℕ) : O p ^^^ 1 = E p := by
  change O p ^^^ O 0 = _
  rw [Nat.xor_bit,Nat.xor_zero]; rfl
private lemma xorPar (p : ℕ) : O p ^^^ E p = 1 := by
  rw [xorE,Nat.xor_self]; rfl
private lemma below (p d : ℕ) (hp : par p ≠ 0) (hd : InSub p d) :
    d ^^^ pbit p < p ∧ d ^^^ par p < p ∧ d ^^^ p < p := by
  induction p using Nat.binaryRec generalizing d with
  | zero => exact (hp rfl).elim
  | bit b p ih =>
    cases b with
    | true =>
      change par (O p) ≠ 0 at hp
      rw [parO,eneq] at hp
      obtain rfl := (subO p d).mp hd
      rw [parO,pbO,xorOne,xorPar,Nat.xor_self]
      simp [E]; omega
    | false =>
      rw [parE,eneq] at hp
      cases d using Nat.bitCasesOn with
      | bit a d =>
        obtain ⟨h1,h2,h3⟩ := ih d hp ((subE p d a).mp hd)
        rw [parE,pbE,xorE,xorE,xorE]
        cases a <;> simp only [Nat.bit_false,Nat.bit_true] <;> omega

private lemma timely {n p d t : ℕ} {a b : Bool} (h : par p ≠ 0)
    (hd : d ∈ subNodes n p) (ht : t ∈ c7Targets p d a b) : t < p := by
  obtain ⟨h1,h2,h3⟩ := below p d h (Finset.mem_filter.mp hd).2
  cases a <;> cases b <;> simp [c7Targets] at ht <;> grind

private lemma root (m : ℕ → Bool × Bool) (x : ℕ) : ctrlErr m x 0 = true := by rw [ctrlErr]; simp
private lemma evenControl (m : ℕ → Bool × Bool) (b : Bool) (x d : ℕ) :
    ctrlErr m (Nat.bit b x) (E d) = ctrlErr (fun i => m (E i)) x d := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases hd : d = 0
    · subst d
      change ctrlErr m _ 0 = ctrlErr _ _ 0
      rw [root,root]
    conv_lhs => rw [ctrlErr]
    conv_rhs => rw [ctrlErr]
    simp only [dif_neg (eneq.mpr hd),dif_neg hd,parE,idxE hd,Nat.testBit_bit_succ]
    by_cases h : par d = 0
    · simp [h,E]
    rw [if_neg (eneq.mpr h),if_neg h,ih _ (par_lt hd)]

private lemma oddControl (m : ℕ → Bool × Bool) (b : Bool) (x d : ℕ)
    (h : m (O d) = (false,false)) :
    ctrlErr m (Nat.bit b x) (O d) =
      (b && ctrlErr (fun i => m (E i)) x d) := by
  rw [ctrlErr,dif_neg (oneq d),parO,bIdx,pbO,Nat.log_one_right,Nat.testBit_bit_zero]
  by_cases hd : d = 0
  · subst d
    simp [E,root]
  rw [if_neg (eneq.mpr hd),h,evenControl]
  simp

private lemma ideal (d x : ℕ) : ctrlErr noErrors x d = sel d x := by
  induction d using Nat.binaryRec generalizing x with
  | zero => rw [root,selZero]
  | bit a d ih =>
    cases x using Nat.bitCasesOn with
    | bit b x =>
      rw [selBit]
      cases a
      · rw [evenControl]; exact ih x
      · rw [oddControl _ _ _ _ rfl]; exact congrArg (fun z => b && z) (ih x)

private def extra (p d x : ℕ) (a b : Bool) :=
  (a && sel (d ^^^ pbit p) x) ^^ (b && sel (d ^^^ par p) x) ^^
    (a && b && sel (d ^^^ p) x)

private lemma descend (p d x : ℕ) (a b i j : Bool) :
    ctrlErr (singleError (E p) a b) (Nat.bit j x) (Nat.bit i d) =
      ((!i || j) && ctrlErr (singleError p a b) x d) := by
  have h : (fun t => singleError (E p) a b (E t)) = singleError p a b := by
    funext t; simp only [singleError,E,bitInj,true_and]
  cases i
  · rw [evenControl,h]; rfl
  · rw [oddControl _ _ _ _ (by simp only [singleError,O,E,bitInj]; simp),h]; rfl

private lemma err (p d x : ℕ) (a b : Bool) (hp : par p ≠ 0) :
    ctrlErr (singleError p a b) x d =
      (sel d x ^^ (if InSub p d then extra p d x a b else false)) := by
  induction p using Nat.binaryRec generalizing d x with
  | zero => exact (hp rfl).elim
  | bit c p ih =>
    cases x using Nat.bitCasesOn with
    | bit j x =>
      cases c with
      | false =>
        rw [parE,eneq] at hp
        cases d using Nat.bitCasesOn with
        | bit i d =>
          rw [descend,ih d x hp,selBit,if_congr (subE p d i) rfl rfl]
          unfold extra
          rw [pbE,parE,xorE,xorE,xorE,selBit,selBit,selBit]
          cases i <;> cases j <;> simp
      | true =>
        rw [parO,eneq] at hp
        have h : (fun t => singleError (O p) a b (E t)) = noErrors := by
          funext t; simp only [singleError,O,E,bitInj,noErrors]; simp
        by_cases hd : d = O p
        · subst d
          rw [if_pos ((subO p _).mpr rfl),ctrlErr,dif_neg (oneq p),parO,
            if_neg (eneq.mpr hp),bIdx,pbO,Nat.log_one_right,Nat.testBit_bit_zero,
            evenControl,h,ideal,extra,pbO,parO,xorOne,xorPar,Nat.xor_self,selZero]
          have hx : sel 1 (Nat.bit j x) = j := by
            change sel (O 0) _ = _
            rw [selBit,selZero]; simp
          rw [hx,selBit,selBit]
          simp only [singleError,if_true]
          cases a <;> cases b <;> cases j <;> cases sel p x <;> rfl
        rw [if_neg (mt (subO p d).mp hd),Bool.xor_false]
        cases d using Nat.bitCasesOn with
        | bit i d =>
          rw [selBit]
          cases i
          · rw [evenControl,h,ideal]; rfl
          · rw [oddControl _ _ _ _ (if_neg hd),h,ideal]; rfl

private lemma cancelWord (u : Word w) : u + u = 0 := by
  funext i
  change u i + u i = 0
  exact (show ∀ a : ZMod 2, a+a = 0 by decide) _

private def pick (b : Bool) (v : Word w) : Word w := if b then v else 0
private lemma pickX (a b : Bool) (v : Word w) :
    pick (a ^^ b) v = pick a v + pick b v := by
  cases a <;> cases b <;> simp [pick,cancelWord]

private def zeta (n : ℕ) (f : ℕ → Word w) (x : ℕ) :=
  ∑ d ∈ Finset.range (2^n), pick (sel d x) (f d)

private lemma pairs (m : ℕ) (f : ℕ → Word w) :
    ∑ i ∈ Finset.range (m*2), f i =
      ∑ i ∈ Finset.range m, (f (E i) + f (O i)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul,Finset.sum_range_succ,Finset.sum_range_succ,ih,Finset.sum_range_succ]
    simp [E,O,mul_comm,add_assoc]

private lemma zStep (n : ℕ) (f : ℕ → Word w) (b : Bool) (x : ℕ) :
    zeta (n+1) f (Nat.bit b x) =
      zeta n (fun i => f (E i) + pick b (f (O i))) x := by
  unfold zeta
  rw [pow_succ,pairs]
  apply Finset.sum_congr rfl
  intro i _
  rw [selBit,selBit]
  cases b <;> cases sel i x <;> simp [pick]

private lemma invert (n : ℕ) (f : ℕ → Word w) (x : ℕ) (hx : x < 2^n) :
    zeta n (zeta n f) x = f x := by
  induction n generalizing f x with
  | zero =>
    have : x = 0 := by simpa using hx
    subst x; simp [zeta,pick]
  | succ n ih =>
    cases x using Nat.bitCasesOn with
    | bit b x =>
      have hl : x < 2^n := by rw [pow_succ] at hx; cases b <;> simp at hx <;> omega
      rw [zStep]
      refine Eq.trans ?_ (ih (fun i => f (Nat.bit b i)) x hl)
      apply congrArg (fun g => zeta n g x)
      funext i
      rw [zStep,zStep]
      cases b
      · simp [pick,E]
      · unfold zeta
        simp only [pick,if_true,← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        cases sel j i <;> simp [← add_assoc,cancelWord,O]

private lemma skewZ (n : ℕ) (f : ℕ → Word w) (d : ℕ) (hd : d < 2^n) :
    skewData f d = zeta n f d := by
  unfold skewData zeta
  simp only [pick,sel,decide_eq_true_eq]
  apply Finset.sum_subset (Finset.range_mono hd)
  intro i _ hi
  exact if_neg (fun h => hi (Finset.mem_range.mpr (Nat.lt_succ_of_le
    (show i ≤ d from (show i &&& d = i from h) ▸ Nat.and_le_right))))

private lemma pickAdd (b : Bool) (u v : Word w) :
    pick b (u+v) = pick b u + pick b v := by cases b <;> simp [pick]

private lemma pickSum (b : Bool) (S : Finset ℕ) (f : ℕ → Word w) :
    pick b (∑ i ∈ S, f i) = ∑ i ∈ S, pick b (f i) := by cases b <;> simp [pick]

private lemma scatter (S : Finset ℕ) (c : ℕ → Bool) (L : List ℕ) (v : Word w)
    (h : ∀ t ∈ L, t ∈ S) :
    (∑ t ∈ S, pick (c t) ((L.count t : ZMod 2) • v)) =
      (L.map (fun t => pick (c t) v)).sum := by
  induction L with
  | nil => simp [pick]
  | cons i L ih =>
    have hi := h i (by simp)
    have step (t : ℕ) :
        pick (c t) (((i::L).count t : ZMod 2) • v) =
          (if i = t then pick (c i) v else 0) + pick (c t) ((L.count t : ZMod 2) • v) := by
      by_cases e : i = t
      · subst t; simp [add_smul,pickAdd,add_comm]
      · simp [e]
    simp_rw [step]
    rw [Finset.sum_add_distrib,ih (fun t ht => h t (by simp [ht]))]
    simp [hi]

private lemma updateTerm (n p d x : ℕ) (a b : Bool) (hp : p < 2^n)
    (hh : par p ≠ 0) (hd : d ∈ subNodes n p) (v : Word w) :
    (∑ t ∈ Finset.range (2^n), pick (ctrlErr (singleError p a b) x t)
      (((c7Targets p d a b).count t : ZMod 2) • v)) =
        pick (extra p d x a b) v := by
  have lt (t) (ht : t ∈ c7Targets p d a b) := timely hh hd ht
  rw [scatter _ _ _ _ (fun t ht => Finset.mem_range.mpr ((lt t ht).trans hp))]
  have eq : (c7Targets p d a b).map (fun t => pick (ctrlErr (singleError p a b) x t) v) =
      (c7Targets p d a b).map (fun t => pick (sel t x) v) := by
    refine List.map_congr_left fun t ht => ?_
    have hn : ¬ InSub p t := by
      have := lt t ht
      unfold InSub
      omega
    rw [err _ _ _ _ _ hh,if_neg hn,Bool.xor_false]
  rw [eq,extra,pickX,pickX]
  cases a <;> cases b <;> simp [c7Targets,add_assoc,pick]

private lemma corrected (n p x : ℕ) (a b : Bool) (hp : p < 2^n) (hh : par p ≠ 0)
    (s : ℕ → Word w) :
    qromOutput n (singleError p a b) (c7Update n p a b s) x = zeta n s x := by
  let c := ctrlErr (singleError p a b) x
  change (∑ t ∈ Finset.range (2^n), pick (c t) (c7Update n p a b s t)) = _
  simp only [c7Update,pickAdd,pickSum,Finset.sum_add_distrib]
  conv_lhs => rhs; rw [Finset.sum_comm]
  have hu : (∑ d ∈ subNodes n p, ∑ t ∈ Finset.range (2^n),
      pick (c t) (((c7Targets p d a b).count t : ZMod 2) • s d)) =
      ∑ d ∈ subNodes n p, pick (extra p d x a b) (s d) :=
    Finset.sum_congr rfl fun d hd => updateTerm n p d x a b hp hh hd _
  rw [hu,subNodes,Finset.sum_filter,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  unfold c
  rw [err _ _ _ _ _ hh,pickX]
  by_cases h : InSub p d
  · rw [if_pos h,if_pos h,add_assoc,cancelWord,add_zero]
  · simp [h,pick]
theorem solution (n w : ℕ) (data : ℕ → Word w) (p : ℕ) (hp : p < 2 ^ n) (hpar : par p ≠ 0)
    (m1 m2 : Bool) :
    (∀ x < 2 ^ n,
      qromOutput n (singleError p m1 m2) (c7Update n p m1 m2 (skewData data)) x = data x) ∧
    (∀ d ∈ subNodes n p, ∀ t ∈ c7Targets p d m1 m2,
      t < p ∧ t ∉ subNodes n p ∧ ∀ d' ∈ subNodes n p, t < d') := by
  constructor
  · intro x hx
    rw [corrected n p x m1 m2 hp hpar]
    refine Eq.trans ?_ (invert n data x hx)
    exact Finset.sum_congr rfl fun d hd =>
      congrArg (pick (sel d x)) (skewZ n data d (Finset.mem_range.mp hd))
  · intro d hd t ht
    have lt := timely hpar hd ht
    have le (i) (hi : i ∈ subNodes n p) : p ≤ i := by
      have h := (Finset.mem_filter.mp hi).2
      unfold InSub at h
      omega
    exact ⟨lt,fun h => (le t h).not_gt lt,fun i hi => lt.trans_le (le i hi)⟩
