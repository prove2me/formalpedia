-- Prove2me | solution 1 for QuantumLTF.Membership.Supplement.qht_arithmetic_word_other
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-08T10:46:42.945812+00:00
-- url     : https://prove2.me/submissions/e5b72602-7bef-4af2-ad9d-9d02c50c3917

import Definitions.hex_6b.hex_d9.Def_Section5Verified_HermiteWordCircuit

open QAlgorithms
set_option autoImplicit false
namespace HermiteWordCircuit
namespace Prefix
/-- XOR constructed from four gates over the platform's basis. -/
def xor {n : ℕ} (P : Prefix n) (a b : Wire P) :
    Σ Q : Prefix n, (Wire P → Wire Q) × Wire Q :=
  let P₁ := P.append .and a b
  let L₁ := P.lift .and a b
  let c := P.last .and a b
  let P₂ := P₁.append .or (L₁ a) (L₁ b)
  let L₂ := P₁.lift .or (L₁ a) (L₁ b)
  let d := P₁.last .or (L₁ a) (L₁ b)
  let P₃ := P₂.append .not (L₂ c) (L₂ c)
  let L₃ := P₂.lift .not (L₂ c) (L₂ c)
  let e := P₂.last .not (L₂ c) (L₂ c)
  let P₄ := P₃.append .and (L₃ d) e
  let L₄ := P₃.lift .and (L₃ d) e
  ⟨P₄, L₄ ∘ L₃ ∘ L₂ ∘ L₁, P₃.last .and (L₃ d) e⟩

theorem xor_size {n : ℕ} (P : Prefix n) (a b : Wire P) :
    (P.xor a b).1.gates.length = P.gates.length+4 := by
  simp only [xor,append_length]

@[simp] theorem xor_lift_bit {n : ℕ} (P : Prefix n) (a b w : Wire P)
    (input : Fin n → Bool) :
    (P.xor a b).1.bit input ((P.xor a b).2.1 w) = P.bit input w := by
  simp [xor]

@[simp] theorem xor_bit {n : ℕ} (P : Prefix n) (a b : Wire P) (input : Fin n → Bool) :
    (P.xor a b).1.bit input (P.xor a b).2.2 = Bool.xor (P.bit input a) (P.bit input b) := by
  simp only [Prefix.xor,last_bit,lift_bit]
  cases P.bit input a <;> cases P.bit input b <;> decide

/-- A ripple-adder cell with explicit carry and sum output wires. -/
def fullAdd {n : ℕ} (P : Prefix n) (a b c : Wire P) :
    Σ Q : Prefix n, (Wire P → Wire Q) × (Wire Q × Wire Q) :=
  let T := P.xor a b
  let Q := T.1
  let e := T.2.1
  let x := T.2.2
  let S := Q.xor x (e c)
  let R := S.1
  let f := S.2.1
  let s := S.2.2
  let R₁ := R.append .and (f (e a)) (f (e b))
  let L₁ := R.lift .and (f (e a)) (f (e b))
  let ab := R.last .and (f (e a)) (f (e b))
  let R₂ := R₁.append .and (L₁ (f x)) (L₁ (f (e c)))
  let L₂ := R₁.lift .and (L₁ (f x)) (L₁ (f (e c)))
  let xc := R₁.last .and (L₁ (f x)) (L₁ (f (e c)))
  let R₃ := R₂.append .or (L₂ ab) xc
  let L₃ := R₂.lift .or (L₂ ab) xc
  ⟨R₃, L₃ ∘ L₂ ∘ L₁ ∘ f ∘ e, L₃ (L₂ (L₁ s)), R₂.last .or (L₂ ab) xc⟩

theorem fullAdd_size {n : ℕ} (P : Prefix n) (a b c : Wire P) :
    (P.fullAdd a b c).1.gates.length = P.gates.length+11 := by
  simp only [fullAdd,append_length,xor_size]

@[simp] theorem fullAdd_lift_bit {n : ℕ} (P : Prefix n) (a b c w : Wire P)
    (input : Fin n → Bool) :
    (P.fullAdd a b c).1.bit input ((P.fullAdd a b c).2.1 w) = P.bit input w := by
  simp [fullAdd]

theorem fullAdd_correct {n : ℕ} (P : Prefix n) (a b c : Wire P)
    (input : Fin n → Bool) :
    let T := P.fullAdd a b c
    digit (T.1.bit input T.2.2.1)+2*digit (T.1.bit input T.2.2.2) =
      digit (P.bit input a)+digit (P.bit input b)+digit (P.bit input c) := by
  simp only [fullAdd,last_bit,lift_bit,xor_bit,xor_lift_bit]
  cases P.bit input a <;> cases P.bit input b <;> cases P.bit input c <;> decide

/-- Ripple-carry addition, with low-order digits first. -/
def ripple {n : ℕ} (P : Prefix n) (c : Wire P) {m : ℕ}
    (a b : Fin m → Wire P) :
    Σ Q : Prefix n, (Wire P → Wire Q) × ((Fin m → Wire Q) × Wire Q) :=
  match m with
  | 0 => ⟨P,id,Fin.elim0,c⟩
  | m+1 =>
      let S := P.fullAdd (a 0) (b 0) c
      let e := S.2.1
      let R := S.1.ripple S.2.2.2 (fun i : Fin m => e (a i.succ)) (fun i => e (b i.succ))
      let f := R.2.1
      ⟨R.1,f ∘ e,Fin.cons (f S.2.2.1) R.2.2.1,R.2.2.2⟩
termination_by m

theorem ripple_size {n m : ℕ} (P : Prefix n) (c : Wire P) (a b : Fin m → Wire P) :
    (P.ripple c a b).1.gates.length = P.gates.length+11*m := by
  induction m generalizing P with
  | zero => rw [ripple]; rfl
  | succ m ih => rw [ripple,ih,fullAdd_size]; omega

@[simp] theorem ripple_lift_bit {n m : ℕ} (P : Prefix n) (c w : Wire P) (a b : Fin m → Wire P)
    (input : Fin n → Bool) : (P.ripple c a b).1.bit input ((P.ripple c a b).2.1 w) = P.bit input w := by
  induction m generalizing P with
  | zero => rw [ripple]; rfl
  | succ m ih => rw [ripple]; simp only [Function.comp_apply,ih,fullAdd_lift_bit]



theorem ripple_correct {n m : ℕ} (P : Prefix n) (c : Wire P) (a b : Fin m → Wire P)
    (input : Fin n → Bool) :
    let T := P.ripple c a b
    valueLE (T.1.bit input ∘ T.2.2.1)+2^m*digit (T.1.bit input T.2.2.2) =
      valueLE (P.bit input ∘ a)+valueLE (P.bit input ∘ b)+digit (P.bit input c) := by
  induction m generalizing P with
  | zero => rw [ripple]; simp [valueLE]
  | succ m ih =>
      rw [ripple]
      let S := P.fullAdd (a 0) (b 0) c
      let e := S.2.1
      let a' : Fin m → Wire S.1 := fun i => e (a i.succ)
      let b' : Fin m → Wire S.1 := fun i => e (b i.succ)
      let T := S.1.ripple S.2.2.2 a' b'
      have h := ih S.1 S.2.2.2 a' b'
      have hf := fullAdd_correct P (a 0) (b 0) c input
      change digit (S.1.bit input S.2.2.1)+2*digit (S.1.bit input S.2.2.2) = _ at hf
      change valueLE (T.1.bit input ∘ T.2.2.1)+2^m*digit (T.1.bit input T.2.2.2) =
        valueLE (S.1.bit input ∘ a')+valueLE (S.1.bit input ∘ b')+digit (S.1.bit input S.2.2.2) at h
      have ha : S.1.bit input ∘ a' = fun i => P.bit input (a i.succ) := by
        funext i; simp [a',e,S]
      have hb : S.1.bit input ∘ b' = fun i => P.bit input (b i.succ) := by
        funext i; simp [b',e,S]
      rw [ha,hb] at h
      change valueLE (T.1.bit input ∘ (Fin.cons (T.2.1 S.2.2.1) T.2.2.1)) +
        2^(m+1)*digit (T.1.bit input T.2.2.2) = _
      simp only [valueLE,Function.comp_apply,Fin.cons_zero,Fin.cons_succ,pow_succ]
      rw [ripple_lift_bit]
      change valueLE (fun i => T.1.bit input (T.2.2.1 i)) +
        2^m*digit (T.1.bit input T.2.2.2) = _ at h
      rw [show 2^m*2*digit (T.1.bit input T.2.2.2) =
        2*(2^m*digit (T.1.bit input T.2.2.2)) by ring]
      omega

/-- The comparison processes a fixed threshold from low to high bits. -/
def compareConst {n : ℕ} (P : Prefix n) (yes : Wire P) {m : ℕ}
    (a : Fin m → Wire P) (t : Fin m → Bool) :
    Σ Q : Prefix n, (Wire P → Wire Q) × Wire Q :=
  match m with
  | 0 => ⟨P,id,yes⟩
  | m+1 =>
      let S := P.compareConst yes (fun j : Fin m => a j.succ) (fun j : Fin m => t j.succ)
      let e := S.2.1
      let g := if t 0 then BoolOp.and else BoolOp.or
      let Q := S.1.append g (e (a 0)) S.2.2
      ⟨Q, S.1.lift g (e (a 0)) S.2.2 ∘ e, S.1.last g (e (a 0)) S.2.2⟩
termination_by m

theorem compareConst_size {n m : ℕ} (P : Prefix n) (yes : Wire P)
    (a : Fin m → Wire P) (t : Fin m → Bool) :
    (P.compareConst yes a t).1.gates.length = P.gates.length+m := by
  induction m with
  | zero => rw [compareConst]; rfl
  | succ m ih => rw [compareConst,append_length,ih]; omega

@[simp] theorem compareConst_lift_bit {n m : ℕ} (P : Prefix n) (yes w : Wire P)
    (a : Fin m → Wire P) (t : Fin m → Bool) (input : Fin n → Bool) :
    (P.compareConst yes a t).1.bit input ((P.compareConst yes a t).2.1 w) = P.bit input w := by
  induction m with
  | zero => rw [compareConst]; rfl
  | succ m ih => rw [compareConst]; simp only [Function.comp_apply,lift_bit,ih]

def valueBE : {m : ℕ} → (Fin m → Bool) → ℕ
  | 0, _ => 0
  | m+1, w => 2^m*digit (w 0)+valueBE (fun i : Fin m => w i.succ)

theorem valueBE_limit {m : ℕ} (w : Fin m → Bool) : valueBE w < 2^m := by
  induction m with
  | zero => simp [valueBE]
  | succ m ih =>
      have H := ih (fun i : Fin m => w i.succ)
      simp only [valueBE,pow_succ]
      cases w 0 <;> simp [digit] <;> omega

theorem compareConst_correct {n m : ℕ} (P : Prefix n) (yes : Wire P)
    (a : Fin m → Wire P) (t : Fin m → Bool) (input : Fin n → Bool)
    (hyes : P.bit input yes = true) :
    let T := P.compareConst yes a t
    T.1.bit input T.2.2 = decide (valueBE t ≤ valueBE (P.bit input ∘ a)) := by
  induction m with
  | zero => rw [compareConst]; simpa [valueBE] using hyes
  | succ m ih =>
      rw [compareConst]
      let a' : Fin m → Wire P := fun i => a i.succ
      let t' : Fin m → Bool := fun i => t i.succ
      have h := ih a' t'
      have hs := valueBE_limit t'
      have hw := valueBE_limit (P.bit input ∘ a')
      have goal :
          (match (if t 0 then BoolOp.and else BoolOp.or) with
          | .and => P.bit input (a 0) && decide (valueBE t' ≤ valueBE (P.bit input ∘ a'))
          | .or => P.bit input (a 0) || decide (valueBE t' ≤ valueBE (P.bit input ∘ a'))
          | .not => !P.bit input (a 0)) =
            decide (valueBE t ≤ valueBE (P.bit input ∘ a)) := by
        change _ = decide (2^m*digit (t 0)+valueBE t' ≤
          2^m*digit (P.bit input (a 0))+valueBE (P.bit input ∘ a'))
        cases t 0 <;> cases P.bit input (a 0) <;> simp [digit] <;> omega
      simp only [last_bit, compareConst_lift_bit]
      rw [show (P.compareConst yes a' t').1.bit input (P.compareConst yes a' t').2.2 =
        decide (valueBE t' ≤ valueBE (P.bit input ∘ a')) from h]
      exact goal

/-- Mask a word by copying one Boolean control into bitwise AND gates. -/
def mask {n : ℕ} (P : Prefix n) (c : Wire P) {m : ℕ} (a : Fin m → Wire P) :
    Σ Q : Prefix n, (Wire P → Wire Q) × (Fin m → Wire Q) :=
  match m with
  | 0 => ⟨P,id,Fin.elim0⟩
  | m+1 =>
      let S := P.mask c (fun j : Fin m => a j.succ)
      let e := S.2.1
      let Q := S.1.append .and (e c) (e (a 0))
      let f := S.1.lift .and (e c) (e (a 0))
      ⟨Q, f ∘ e, Fin.cons (S.1.last .and (e c) (e (a 0))) (f ∘ S.2.2)⟩
termination_by m

theorem mask_size {n m : ℕ} (P : Prefix n) (c : Wire P) (a : Fin m → Wire P) :
    (P.mask c a).1.gates.length = P.gates.length+m := by
  induction m with
  | zero => rw [mask]; rfl
  | succ m ih => rw [mask,append_length,ih]; omega

@[simp] theorem mask_lift {n m : ℕ} (P : Prefix n) (c w : Wire P) (a : Fin m → Wire P)
    (x : Fin n → Bool) : (P.mask c a).1.bit x ((P.mask c a).2.1 w) = P.bit x w := by
  induction m with
  | zero => rw [mask]; rfl
  | succ m ih => rw [mask]; simp only [Function.comp_apply,lift_bit,ih]

theorem mask_correct {n m : ℕ} (P : Prefix n) (c : Wire P) (a : Fin m → Wire P)
    (x : Fin n → Bool) (j : Fin m) :
    (P.mask c a).1.bit x ((P.mask c a).2.2 j) = (P.bit x c && P.bit x (a j)) := by
  induction m with
  | zero => exact Fin.elim0 j
  | succ m ih =>
      refine Fin.cases ?_ (fun j => ?_) j
      · rw [mask]; simp only [Fin.cons_zero,last_bit,mask_lift]
      · rw [mask]; simp only [Fin.cons_succ,Function.comp_apply,lift_bit,ih]

theorem valueLE_limit {m : ℕ} (w : Fin m → Bool) : valueLE w < 2^m := by
  induction m with
  | zero => simp [valueLE]
  | succ m ih =>
      have H := ih (fun i : Fin m => w i.succ)
      simp only [valueLE,pow_succ]
      cases w 0 <;> simp [digit] <;> omega

theorem valueLE_mask {m : ℕ} (c : Bool) (w : Fin m → Bool) :
    valueLE (fun i => c && w i) = digit c * valueLE w := by
  induction m with
  | zero => simp [valueLE]
  | succ m ih =>
      rw [valueLE,valueLE,ih]
      cases c <;> cases w 0 <;> simp [digit] <;> omega

def shift {m : ℕ} {α : Type} (zero : α) (w : Fin m → α) : Fin m → α :=
  fun i => if h : i.val=0 then zero else w ⟨i.val-1,by have := i.isLt; omega⟩

theorem valueLE_shift {m : ℕ} (w : Fin m → Bool) :
    valueLE (shift false w) = (2*valueLE w)%(2^m) := by
  induction m with
  | zero => simp [valueLE]
  | succ m ih =>
      have E : (fun i : Fin m => shift false w i.succ) =
          fun i => w i.castSucc := by
        funext i
        simp [shift,Fin.val_succ]
        rfl
      have hHigh (v : Fin (m+1) → Bool) :
          valueLE v % 2^m = valueLE (fun i : Fin m => v i.castSucc) := by
        clear w E ih
        induction m with
        | zero => simp [valueLE,Nat.mod_one]
        | succ m ih =>
            have H := ih (fun i : Fin (m+1) => v i.succ)
            have hc : digit (v 0) < 2 := by cases v 0 <;> decide
            have he := valueLE_limit (fun i : Fin m => v (i.castSucc.succ))
            rw [valueLE,valueLE,pow_succ]
            change (digit (v 0)+2*valueLE (fun i : Fin (m+1) => v i.succ))%(2^m*2) =
              digit (v 0)+2*valueLE (fun i : Fin m => v (i.castSucc.succ))
            have hh := Nat.mod_add_div (valueLE (fun i : Fin (m+1) => v i.succ)) (2^m)
            rw [H] at hh
            have ex : digit (v 0)+2*valueLE (fun i : Fin (m+1) => v i.succ) =
                (digit (v 0)+2*valueLE (fun i : Fin m => v (i.castSucc.succ))) +
                  (2^m*2)*(valueLE (fun i : Fin (m+1) => v i.succ)/2^m) := by
              calc
                _ = digit (v 0)+2*(valueLE (fun i : Fin m => v (i.castSucc.succ)) +
                    2^m*(valueLE (fun i : Fin (m+1) => v i.succ)/2^m)) := by rw [hh]
                _ = _ := by ring
            rw [ex,Nat.add_mul_mod_self_left]
            exact Nat.mod_eq_of_lt (by omega)
      rw [valueLE,E,← hHigh]
      have hz : shift false w 0 = false := by simp [shift]
      rw [hz]
      simp only [digit,Bool.false_eq_true,if_false,zero_add,pow_succ]
      rw [mul_comm (2^m) 2,Nat.mul_mod_mul_left]

/-- Horner form of schoolbook multiplication, retaining the low word. -/
def multiply {n : ℕ} (P : Prefix n) (z : Wire P) {m r : ℕ}
    (a : Fin m → Wire P) (b : Fin r → Wire P) :
    Σ Q : Prefix n, (Wire P → Wire Q) × (Fin m → Wire Q) :=
  match r with
  | 0 => ⟨P,id,fun _ => z⟩
  | r+1 =>
      let T := P.multiply z a (fun j : Fin r => b j.succ)
      let e := T.2.1
      let S := T.1.mask (e (b 0)) (e ∘ a)
      let f := S.2.1
      let A := S.1.ripple (f (e z)) (f ∘ shift (e z) T.2.2) S.2.2
      ⟨A.1,A.2.1 ∘ f ∘ e,A.2.2.1⟩
termination_by r

theorem multiply_size {n m r : ℕ} (P : Prefix n) (z : Wire P)
    (a : Fin m → Wire P) (b : Fin r → Wire P) :
    (P.multiply z a b).1.gates.length = P.gates.length+12*m*r := by
  induction r with
  | zero => rw [multiply]; rfl
  | succ r ih => rw [multiply,ripple_size,mask_size,ih,Nat.mul_succ]; omega

@[simp] theorem multiply_lift {n m r : ℕ} (P : Prefix n) (z w : Wire P)
    (a : Fin m → Wire P) (b : Fin r → Wire P) (x : Fin n → Bool) :
    (P.multiply z a b).1.bit x ((P.multiply z a b).2.1 w) = P.bit x w := by
  induction r with
  | zero => rw [multiply]; rfl
  | succ r ih => rw [multiply]; simp only [Function.comp_apply,ripple_lift_bit,mask_lift,ih]

theorem valueLE_const_false (m : ℕ) : valueLE (fun _ : Fin m => false) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [valueLE,ih]; rfl

theorem multiply_correct {n m r : ℕ} (P : Prefix n) (z : Wire P)
    (a : Fin m → Wire P) (b : Fin r → Wire P) (x : Fin n → Bool)
    (hz : P.bit x z=false) :
    let T := P.multiply z a b
    valueLE (T.1.bit x ∘ T.2.2) = (valueLE (P.bit x ∘ a)*valueLE (P.bit x ∘ b))%(2^m) := by
  induction r with
  | zero =>
      rw [multiply,valueLE]
      simp only [Function.comp_apply,hz,mul_zero,Nat.zero_mod]
      have H : P.bit x ∘ (fun _ : Fin m => z) = fun _ => false := funext (fun _ => hz)
      rw [H,valueLE_const_false]
  | succ r ih =>
      rw [multiply]
      let b' : Fin r → Wire P := fun j => b j.succ
      let T := P.multiply z a b'
      let e := T.2.1
      let S := T.1.mask (e (b 0)) (e ∘ a)
      let f := S.2.1
      let w : Fin m → Wire S.1 := f ∘ shift (e z) T.2.2
      let A := S.1.ripple (f (e z)) w S.2.2
      have hR := ripple_correct S.1 (f (e z)) w S.2.2 x
      have hZ : S.1.bit x (f (e z)) = false := by
        simpa [S,f,T,e] using hz
      have hM : S.1.bit x ∘ S.2.2 = fun i => P.bit x (b 0) && P.bit x (a i) := by
        funext i
        simp only [Function.comp_apply,S,mask_correct,e,T,multiply_lift]
      have hS : S.1.bit x ∘ w = shift false (T.1.bit x ∘ T.2.2) := by
        funext i
        change S.1.bit x (f (shift (e z) T.2.2 i)) = _
        rw [show ∀ j, S.1.bit x (f j) = T.1.bit x j from
          fun j => mask_lift _ _ _ _ _]
        unfold shift
        split_ifs
        · simpa [T,e] using hz
        · rfl
      change valueLE (A.1.bit x ∘ A.2.2.1) +
        2^m*digit (A.1.bit x A.2.2.2) =
        valueLE (S.1.bit x ∘ w)+valueLE (S.1.bit x ∘ S.2.2)+digit (S.1.bit x (f (e z))) at hR
      rw [hZ,hS,hM,valueLE_shift,valueLE_mask] at hR
      simp only [digit,Bool.false_eq_true,if_false,add_zero] at hR
      have hLt := valueLE_limit (A.1.bit x ∘ A.2.2.1)
      have hh := congrArg (fun y : ℕ => y % (2^m)) hR
      try dsimp only at hh
      rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hLt] at hh
      change valueLE (A.1.bit x ∘ A.2.2.1) = _
      rw [hh]
      have hI : valueLE (T.1.bit x ∘ T.2.2) =
          valueLE (P.bit x ∘ a)*valueLE (P.bit x ∘ b')%(2^m) := ih b'
      rw [hI]
      have Hmod (a b M : ℕ) : (2*(a%M)+b)%M = (2*a+b)%M := by
        calc
          _ = ((2*(a%M))%M+b)%M := (Nat.mod_add_mod ..).symm
          _ = ((2*a)%M+b)%M := by rw [Nat.mul_mod_mod]
          _ = _ := Nat.mod_add_mod ..
      rw [Nat.mod_add_mod,Hmod,valueLE]
      congr 1
      change 2*(valueLE (P.bit x ∘ a)*valueLE (P.bit x ∘ b'))+
        digit (P.bit x (b 0))*valueLE (P.bit x ∘ a) =
        valueLE (P.bit x ∘ a)*(digit (P.bit x (b 0))+2*valueLE (P.bit x ∘ b'))
      ring

def invertWord {n : ℕ} (P : Prefix n) {m : ℕ} (a : Fin m → Wire P) :
    Σ Q : Prefix n, (Wire P → Wire Q) × (Fin m → Wire Q) :=
  match m with
  | 0 => ⟨P,id,Fin.elim0⟩
  | m+1 =>
      let S := P.invertWord (fun i : Fin m => a i.succ)
      let w := S.2.1 (a 0)
      let Q := S.1.append .not w w
      let e := S.1.lift .not w w
      ⟨Q,e ∘ S.2.1,Fin.cons (S.1.last .not w w) (e ∘ S.2.2)⟩
termination_by m

theorem invertWord_size {n m : ℕ} (P : Prefix n) (a : Fin m → Wire P) :
    (P.invertWord a).1.gates.length = P.gates.length+m := by
  induction m with
  | zero => rw [invertWord]; rfl
  | succ m ih => rw [invertWord,append_length,ih]; omega

@[simp] theorem invertWord_lift {n m : ℕ} (P : Prefix n) (a : Fin m → Wire P) (w : Wire P)
    (x : Fin n → Bool) : (P.invertWord a).1.bit x ((P.invertWord a).2.1 w) = P.bit x w := by
  induction m with
  | zero => rw [invertWord]; rfl
  | succ m ih => rw [invertWord]; simp only [Function.comp_apply,lift_bit,ih]

theorem invertWord_correct {n m : ℕ} (P : Prefix n) (a : Fin m → Wire P)
    (x : Fin n → Bool) (i : Fin m) :
    (P.invertWord a).1.bit x ((P.invertWord a).2.2 i) = !P.bit x (a i) := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
      refine Fin.cases ?_ (fun j => ?_) i
      · rw [invertWord]; simp only [Fin.cons_zero,last_bit,invertWord_lift]
      · rw [invertWord]; simp only [Fin.cons_succ,Function.comp_apply,lift_bit,ih]

theorem valueLE_invert {m : ℕ} (a : Fin m → Bool) :
    valueLE (fun i => !a i)+valueLE a+1 = 2^m := by
  induction m with
  | zero => simp [valueLE]
  | succ m ih =>
      rw [valueLE,valueLE,pow_succ]
      have h := ih (fun i : Fin m => a i.succ)
      cases a 0 <;> simp only [digit,Bool.not_false,Bool.not_true,Bool.false_eq_true,if_false,if_true] <;> omega

/-- Subtraction and its carry bit, which is set exactly when the result does not borrow. -/
def subtract {n m : ℕ} (P : Prefix n) (one : Wire P) (a b : Fin m → Wire P) :
    Σ Q : Prefix n, (Wire P → Wire Q) × ((Fin m → Wire Q) × Wire Q) :=
  let S := P.invertWord b
  let e := S.2.1
  let A := S.1.ripple (e one) (e ∘ a) S.2.2
  ⟨A.1,A.2.1 ∘ e,A.2.2⟩

theorem subtract_size {n m : ℕ} (P : Prefix n) (one : Wire P) (a b : Fin m → Wire P) :
    (P.subtract one a b).1.gates.length = P.gates.length+12*m := by
  simp only [subtract,ripple_size,invertWord_size]
  omega

@[simp] theorem subtract_lift {n m : ℕ} (P : Prefix n) (one w : Wire P) (a b : Fin m → Wire P)
    (x : Fin n → Bool) :
    (P.subtract one a b).1.bit x ((P.subtract one a b).2.1 w) = P.bit x w := by
  simp only [subtract,Function.comp_apply,ripple_lift_bit,invertWord_lift]

theorem subtract_correct {n m : ℕ} (P : Prefix n) (one : Wire P) (a b : Fin m → Wire P)
    (x : Fin n → Bool) (hOne : P.bit x one = true) :
    let T := P.subtract one a b
    let va := valueLE (P.bit x ∘ a)
    let vb := valueLE (P.bit x ∘ b)
    let v := valueLE (T.1.bit x ∘ T.2.2.1)
    let carry := T.1.bit x T.2.2.2
    carry = decide (vb ≤ va) ∧ v = (if vb ≤ va then va-vb else 2^m+va-vb) := by
  let S := P.invertWord b
  let e := S.2.1
  let T := P.subtract one a b
  let va := valueLE (P.bit x ∘ a)
  let vb := valueLE (P.bit x ∘ b)
  let v := valueLE (T.1.bit x ∘ T.2.2.1)
  let c := T.1.bit x T.2.2.2
  have E₁ : S.1.bit x ∘ (e ∘ a) = P.bit x ∘ a := by
    funext j
    simp [e,S]
  have E₂ : S.1.bit x ∘ S.2.2 = fun i => !(P.bit x ∘ b) i := by
    funext j
    exact invertWord_correct P b x j
  have E₃ : S.1.bit x (e one) = true := by simpa [S,e] using hOne
  have H := ripple_correct S.1 (e one) (e ∘ a) S.2.2 x
  change v+2^m*digit c =
    valueLE (S.1.bit x ∘ (e ∘ a))+valueLE (S.1.bit x ∘ S.2.2)+digit (S.1.bit x (e one)) at H
  rw [E₁,E₂,E₃] at H
  have hu := valueLE_invert (P.bit x ∘ b)
  have hlo := valueLE_limit (T.1.bit x ∘ T.2.2.1)
  change v < 2^m at hlo
  change c = decide (vb ≤ va) ∧ v = (if vb ≤ va then va-vb else 2^m+va-vb)
  let vn := valueLE (fun i => !(P.bit x ∘ b) i)
  change v+2^m*digit c = va+vn+1 at H
  change vn+vb+1 = 2^m at hu
  clear_value v va vb vn
  cases hc : c
  · rw [hc] at H
    simp [digit] at H
    have Hlt : ¬vb ≤ va := by omega
    rw [if_neg Hlt]
    exact ⟨by simp [Hlt],by omega⟩
  · rw [hc] at H
    simp [digit] at H
    have Hge : vb ≤ va := by omega
    rw [if_pos Hge]
    exact ⟨by simp [Hge],by omega⟩

def orWord {n : ℕ} (P : Prefix n) {m : ℕ} (a b : Fin m → Wire P) :
    Σ Q : Prefix n, (Wire P → Wire Q) × (Fin m → Wire Q) :=
  match m with
  | 0 => ⟨P,id,Fin.elim0⟩
  | m+1 =>
      let S := P.orWord (fun i : Fin m => a i.succ) (fun i => b i.succ)
      let u := S.2.1 (a 0)
      let v := S.2.1 (b 0)
      let Q := S.1.append .or u v
      let e := S.1.lift .or u v
      ⟨Q,e ∘ S.2.1,Fin.cons (S.1.last .or u v) (e ∘ S.2.2)⟩
termination_by m

theorem orWord_size {n m : ℕ} (P : Prefix n) (a b : Fin m → Wire P) :
    (P.orWord a b).1.gates.length = P.gates.length+m := by
  induction m with
  | zero => rw [orWord]; rfl
  | succ m ih => rw [orWord,append_length,ih]; omega

@[simp] theorem orWord_lift {n m : ℕ} (P : Prefix n) (a b : Fin m → Wire P) (w : Wire P)
    (x : Fin n → Bool) : (P.orWord a b).1.bit x ((P.orWord a b).2.1 w) = P.bit x w := by
  induction m with
  | zero => rw [orWord]; rfl
  | succ m ih => rw [orWord]; simp only [Function.comp_apply,lift_bit,ih]

theorem orWord_correct {n m : ℕ} (P : Prefix n) (a b : Fin m → Wire P)
    (x : Fin n → Bool) (i : Fin m) :
    (P.orWord a b).1.bit x ((P.orWord a b).2.2 i) = (P.bit x (a i) || P.bit x (b i)) := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
      refine Fin.cases ?_ (fun j => ?_) i
      · rw [orWord]; simp only [Fin.cons_zero,last_bit,orWord_lift]
      · rw [orWord]; simp only [Fin.cons_succ,Function.comp_apply,lift_bit,ih]

/-- Evaluate both register-valued branches and select one using a single control. -/
def muxWord {n m : ℕ} (P : Prefix n) (c : Wire P) (a b : Fin m → Wire P) :
    Σ Q : Prefix n, (Wire P → Wire Q) × (Fin m → Wire Q) :=
  let P₀ := P.append .not c c
  let e := P.lift .not c c
  let S := P₀.mask (e c) (e ∘ a)
  let f := S.2.1
  let T := S.1.mask (f (P.last .not c c)) (f ∘ e ∘ b)
  let g := T.2.1
  let Q := T.1.orWord (g ∘ S.2.2) T.2.2
  ⟨Q.1,Q.2.1 ∘ g ∘ f ∘ e,Q.2.2⟩

theorem muxWord_size {n m : ℕ} (P : Prefix n) (c : Wire P) (a b : Fin m → Wire P) :
    (P.muxWord c a b).1.gates.length = P.gates.length+3*m+1 := by
  simp only [muxWord,orWord_size,mask_size,append_length]
  omega

@[simp] theorem muxWord_lift {n m : ℕ} (P : Prefix n) (c w : Wire P) (a b : Fin m → Wire P)
    (x : Fin n → Bool) : (P.muxWord c a b).1.bit x ((P.muxWord c a b).2.1 w) = P.bit x w := by
  simp only [muxWord,Function.comp_apply,orWord_lift,mask_lift,lift_bit]

theorem muxWord_correct {n m : ℕ} (P : Prefix n) (c : Wire P) (a b : Fin m → Wire P)
    (x : Fin n → Bool) (i : Fin m) :
    (P.muxWord c a b).1.bit x ((P.muxWord c a b).2.2 i) =
      if P.bit x c then P.bit x (a i) else P.bit x (b i) := by
  simp only [muxWord,orWord_correct,Function.comp_apply,mask_correct,mask_lift,last_bit,lift_bit]
  cases P.bit x c <;> simp

def insertLow {m : ℕ} {α : Type} (b : α) (w : Fin m → α) : Fin m → α :=
  fun i => if h : i.val=0 then b else w ⟨i.val-1,by have := i.isLt; omega⟩

theorem insertLow_map {m : ℕ} {α β : Type} (f : α → β) (b : α) (v : Fin m → α) :
    f ∘ insertLow b v = insertLow (f b) (f ∘ v) := by
  funext i
  simp only [Function.comp_apply,insertLow]
  split_ifs <;> rfl

theorem valueLE_insertLow {m : ℕ} (b : Bool) (v : Fin m → Bool)
    (h : 2*valueLE v+digit b < 2^m) :
    valueLE (insertLow b v) = 2*valueLE v+digit b := by
  cases m with
  | zero =>
      rw [valueLE] at h
      rw [valueLE,valueLE]
      omega
  | succ m =>
      have E : valueLE (insertLow b v) = digit b+valueLE (shift false v) := by
        rw [valueLE,valueLE]
        have e₁ : insertLow b v 0 = b := by simp [insertLow]
        have e₂ : shift false v 0 = false := by simp [shift]
        have e₃ : (fun i : Fin m => insertLow b v i.succ) =
          fun i : Fin m => shift false v i.succ := by
            funext i
            simp [insertLow,shift]
        rw [e₁,e₂,e₃]
        simp [digit]
      rw [E,valueLE_shift,Nat.mod_eq_of_lt (by omega)]
      omega

/-- One step of restoring division, with a work word wide enough to hold twice the divisor. -/
def divideStep {n m : ℕ} (P : Prefix n) (one bit : Wire P)
    (d r : Fin m → Wire P) :
    Σ Q : Prefix n, (Wire P → Wire Q) × ((Fin m → Wire Q) × Wire Q) :=
  let v := insertLow bit r
  let T := P.subtract one v d
  let e := T.2.1
  let S := T.1.muxWord T.2.2.2 T.2.2.1 (e ∘ v)
  ⟨S.1,S.2.1 ∘ e,S.2.2,S.2.1 T.2.2.2⟩

theorem divideStep_size {n m : ℕ} (P : Prefix n) (one bit : Wire P) (d r : Fin m → Wire P) :
    (P.divideStep one bit d r).1.gates.length = P.gates.length+15*m+1 := by
  simp only [divideStep,muxWord_size,subtract_size]
  omega

@[simp] theorem divideStep_lift {n m : ℕ} (P : Prefix n) (one bit w : Wire P) (d r : Fin m → Wire P)
    (x : Fin n → Bool) :
    (P.divideStep one bit d r).1.bit x ((P.divideStep one bit d r).2.1 w) = P.bit x w := by
  simp only [divideStep,Function.comp_apply,subtract_lift,muxWord_lift]

theorem divideStep_correct {n m : ℕ} (P : Prefix n) (one bit : Wire P) (d r : Fin m → Wire P)
    (x : Fin n → Bool) (ho : P.bit x one = true)
    (hfit : 2*valueLE (P.bit x ∘ r)+digit (P.bit x bit) < 2^m) :
    let T := P.divideStep one bit d r
    let dv := valueLE (P.bit x ∘ d)
    let v := 2*valueLE (P.bit x ∘ r)+digit (P.bit x bit)
    T.1.bit x T.2.2.2 = decide (dv ≤ v) ∧
      valueLE (T.1.bit x ∘ T.2.2.1) = if dv ≤ v then v-dv else v := by
  let w := insertLow bit r
  let A := P.subtract one w d
  let e := A.2.1
  let T := A.1.muxWord A.2.2.2 A.2.2.1 (e ∘ w)
  let dv := valueLE (P.bit x ∘ d)
  let v := 2*valueLE (P.bit x ∘ r)+digit (P.bit x bit)
  have hw : valueLE (P.bit x ∘ w) = v := by
    rw [insertLow_map]
    exact valueLE_insertLow _ _ hfit
  have H := subtract_correct P one w d x ho
  change A.1.bit x A.2.2.2 = decide (dv ≤ valueLE (P.bit x ∘ w)) ∧
    valueLE (A.1.bit x ∘ A.2.2.1) = (if dv ≤ valueLE (P.bit x ∘ w) then
      valueLE (P.bit x ∘ w)-dv else 2^m+valueLE (P.bit x ∘ w)-dv) at H
  rw [hw] at H
  change T.1.bit x (T.2.1 A.2.2.2) = decide (dv ≤ v) ∧
    valueLE (T.1.bit x ∘ T.2.2) = _
  rw [muxWord_lift]
  refine ⟨H.1,?_⟩
  have eOut : T.1.bit x ∘ T.2.2 =
      if dv ≤ v then A.1.bit x ∘ A.2.2.1 else P.bit x ∘ w := by
    funext j
    change T.1.bit x (T.2.2 j) = _
    rw [muxWord_correct,H.1]
    by_cases h : dv ≤ v
    · simp [h]
    · simp [h,e,A]
  rw [eOut]
  split_ifs with h
  · exact H.2.trans (by rw [if_pos h])
  · exact hw

/-- Process the dividend from most significant bit to least significant bit. -/
def divideLoop {n m : ℕ} (P : Prefix n) (one : Wire P) (d rem : Fin m → Wire P)
    {r : ℕ} (bits : Fin r → Wire P) :
    Σ Q : Prefix n, (Wire P → Wire Q) × ((Fin m → Wire Q) × (Fin r → Wire Q)) :=
  match r with
  | 0 => ⟨P,id,rem,Fin.elim0⟩
  | r+1 =>
      let S := P.divideStep one (bits 0) d rem
      let e := S.2.1
      let T := S.1.divideLoop (e one) (e ∘ d) S.2.2.1 (fun i : Fin r => e (bits i.succ))
      ⟨T.1,T.2.1 ∘ e,T.2.2.1,Fin.cons (T.2.1 S.2.2.2) T.2.2.2⟩
termination_by r

theorem divideLoop_size {n m r : ℕ} (P : Prefix n) (one : Wire P) (d rem : Fin m → Wire P)
    (bits : Fin r → Wire P) :
    (P.divideLoop one d rem bits).1.gates.length = P.gates.length+(15*m+1)*r := by
  induction r generalizing P with
  | zero => rw [divideLoop]; rfl
  | succ r ih => rw [divideLoop,ih,divideStep_size,Nat.mul_succ]; omega

@[simp] theorem divideLoop_lift {n m r : ℕ} (P : Prefix n) (one w : Wire P)
    (d rem : Fin m → Wire P) (bits : Fin r → Wire P) (x : Fin n → Bool) :
    (P.divideLoop one d rem bits).1.bit x ((P.divideLoop one d rem bits).2.1 w) = P.bit x w := by
  induction r generalizing P with
  | zero => rw [divideLoop]; rfl
  | succ r ih => rw [divideLoop]; simp only [Function.comp_apply,ih,divideStep_lift]

theorem divideLoop_correct {n m r : ℕ} (P : Prefix n) (one : Wire P)
    (d rem : Fin m → Wire P) (bits : Fin r → Wire P) (x : Fin n → Bool)
    (ho : P.bit x one = true) (hdiv : 0 < valueLE (P.bit x ∘ d))
    (hrem : valueLE (P.bit x ∘ rem) < valueLE (P.bit x ∘ d))
    (hfit : 2*valueLE (P.bit x ∘ d) ≤ 2^m) :
    let T := P.divideLoop one d rem bits
    let dv := valueLE (P.bit x ∘ d)
    let rv := valueLE (T.1.bit x ∘ T.2.2.1)
    let qv := valueBE (T.1.bit x ∘ T.2.2.2)
    2^r*valueLE (P.bit x ∘ rem)+valueBE (P.bit x ∘ bits) = dv*qv+rv ∧ rv < dv := by
  induction r generalizing P with
  | zero => rw [divideLoop]; simpa [valueBE] using hrem
  | succ r ih =>
      rw [divideLoop]
      let S := P.divideStep one (bits 0) d rem
      let e := S.2.1
      let b' : Fin r → Wire S.1 := fun i => e (bits i.succ)
      let T := S.1.divideLoop (e one) (e ∘ d) S.2.2.1 b'
      let dv := valueLE (P.bit x ∘ d)
      let a := valueLE (P.bit x ∘ rem)
      let c := digit (P.bit x (bits 0))
      let rv := valueLE (S.1.bit x ∘ S.2.2.1)
      let f := S.1.bit x S.2.2.2
      have hbit : c < 2 := by dsimp [c]; cases P.bit x (bits 0) <;> decide
      have HF : 2*a+c < 2^m := by omega
      have hS := divideStep_correct P one (bits 0) d rem x ho HF
      change f = decide (dv ≤ 2*a+c) ∧ rv = (if dv ≤ 2*a+c then (2*a+c)-dv else 2*a+c) at hS
      have hB : 2*a+c = dv*digit f+rv ∧ rv < dv := by
        by_cases H : dv ≤ 2*a+c
        · rw [hS.1,hS.2,if_pos H]
          simp [H,digit]
          omega
        · rw [hS.1,hS.2,if_neg H]
          simp [H,digit]
          omega
      have E : S.1.bit x ∘ (e ∘ d) = P.bit x ∘ d := by
        funext j
        simp [S,e]
      have Eb : S.1.bit x ∘ b' = fun i => P.bit x (bits i.succ) := by
        funext j
        simp [S,e,b']
      have Eo : S.1.bit x (e one) = true := by simpa [S,e] using ho
      have H := ih S.1 (e one) (e ∘ d) S.2.2.1 b' Eo
        (by rwa [E]) (by simpa only [E] using hB.2) (by rwa [E])
      change (2^r*rv+valueBE (S.1.bit x ∘ b') =
          valueLE (S.1.bit x ∘ (e ∘ d))*valueBE (T.1.bit x ∘ T.2.2.2) +
          valueLE (T.1.bit x ∘ T.2.2.1)) ∧
        valueLE (T.1.bit x ∘ T.2.2.1) < valueLE (S.1.bit x ∘ (e ∘ d)) at H
      rw [E,Eb] at H
      refine ⟨?_,H.2⟩
      change 2^(r+1)*a+valueBE (P.bit x ∘ bits) =
        dv*valueBE (T.1.bit x ∘ Fin.cons (T.2.1 S.2.2.2) T.2.2.2)+
          valueLE (T.1.bit x ∘ T.2.2.1)
      simp only [valueBE,Function.comp_apply,Fin.cons_zero,Fin.cons_succ,pow_succ]
      rw [show T.1.bit x (T.2.1 S.2.2.2) = f from divideLoop_lift _ _ _ _ _ _ _]
      change 2^r*2*a+(2^r*c+valueBE (fun i => P.bit x (bits i.succ))) =
        dv*(2^r*digit f+valueBE (fun i => T.1.bit x (T.2.2.2 i)))+
          valueLE (T.1.bit x ∘ T.2.2.1)
      have hTail : 2^r*rv+valueBE (fun i => P.bit x (bits i.succ)) =
          dv*valueBE (fun i => T.1.bit x (T.2.2.2 i))+valueLE (T.1.bit x ∘ T.2.2.1) := H.1
      calc
        _ = 2^r*(2*a+c)+valueBE (fun i => P.bit x (bits i.succ)) := by ring
        _ = 2^r*(dv*digit f)+(2^r*rv+valueBE (fun i => P.bit x (bits i.succ))) := by rw [hB.1]; ring
        _ = _ := by rw [hTail]; ring

theorem valueLE_insert_pair {m : ℕ} (a b : Bool) (x : Fin m → Bool)
    (h : 4*valueLE x+2*digit a+digit b < 2^m) :
    valueLE (insertLow b (insertLow a x)) = 4*valueLE x+2*digit a+digit b := by
  have H : 2*valueLE x+digit a < 2^m := by omega
  rw [valueLE_insertLow b _ (by rw [valueLE_insertLow a _ H]; omega),
    valueLE_insertLow a _ H]
  omega

/-- Two-bit restoring square root step. The root and remainder share the same width. -/
def squareRootStep {n m : ℕ} (P : Prefix n) (zero one high low : Wire P)
    (s rem : Fin m → Wire P) :
    Σ Q : Prefix n, (Wire P → Wire Q) × ((Fin m → Wire Q) × (Fin m → Wire Q)) :=
  let v := insertLow low (insertLow high rem)
  let c := insertLow one (insertLow zero s)
  let T := P.subtract one v c
  let e := T.2.1
  let S := T.1.muxWord T.2.2.2 T.2.2.1 (e ∘ v)
  let f := S.2.1
  ⟨S.1,f ∘ e,insertLow (f T.2.2.2) (f ∘ e ∘ s),S.2.2⟩

theorem squareRootStep_size {n m : ℕ} (P : Prefix n) (zero one high low : Wire P)
    (s rem : Fin m → Wire P) :
    (P.squareRootStep zero one high low s rem).1.gates.length = P.gates.length+15*m+1 := by
  simp only [squareRootStep,muxWord_size,subtract_size]
  omega

@[simp] theorem squareRootStep_lift {n m : ℕ} (P : Prefix n) (zero one high low w : Wire P)
    (s rem : Fin m → Wire P) (x : Fin n → Bool) :
    (P.squareRootStep zero one high low s rem).1.bit x
      ((P.squareRootStep zero one high low s rem).2.1 w) = P.bit x w := by
  simp only [squareRootStep,Function.comp_apply,subtract_lift,muxWord_lift]

theorem squareRootStep_correct {n m : ℕ} (P : Prefix n) (zero one high low : Wire P)
    (s rem : Fin m → Wire P) (x : Fin n → Bool)
    (hzero : P.bit x zero = false) (hone : P.bit x one = true)
    (hroot : 4*valueLE (P.bit x ∘ s)+1 < 2^m)
    (hrem : 4*valueLE (P.bit x ∘ rem)+2*digit (P.bit x high)+digit (P.bit x low) < 2^m) :
    let T := P.squareRootStep zero one high low s rem
    let sv := valueLE (P.bit x ∘ s)
    let v := 4*valueLE (P.bit x ∘ rem)+2*digit (P.bit x high)+digit (P.bit x low)
    let doSubtract := 4*sv+1 ≤ v
    valueLE (T.1.bit x ∘ T.2.2.1) = 2*sv+(if doSubtract then 1 else 0) ∧
      valueLE (T.1.bit x ∘ T.2.2.2) = if doSubtract then v-(4*sv+1) else v := by
  let w := insertLow low (insertLow high rem)
  let b := insertLow one (insertLow zero s)
  let A := P.subtract one w b
  let e := A.2.1
  let S := A.1.muxWord A.2.2.2 A.2.2.1 (e ∘ w)
  let f := S.2.1
  let sv := valueLE (P.bit x ∘ s)
  let v := 4*valueLE (P.bit x ∘ rem)+2*digit (P.bit x high)+digit (P.bit x low)
  let cv := 4*sv+1
  have hw : valueLE (P.bit x ∘ w) = v := by
    dsimp only [w]
    rw [insertLow_map,insertLow_map]
    exact valueLE_insert_pair _ _ _ hrem
  have hb : valueLE (P.bit x ∘ b) = cv := by
    dsimp only [b]
    rw [insertLow_map,insertLow_map,hone,hzero]
    exact valueLE_insert_pair false true _ (by simpa [digit] using hroot)
  have H := subtract_correct P one w b x hone
  change A.1.bit x A.2.2.2 = decide (valueLE (P.bit x ∘ b) ≤ valueLE (P.bit x ∘ w)) ∧
    valueLE (A.1.bit x ∘ A.2.2.1) = (if valueLE (P.bit x ∘ b) ≤ valueLE (P.bit x ∘ w) then
      valueLE (P.bit x ∘ w)-valueLE (P.bit x ∘ b) else 2^m+valueLE (P.bit x ∘ w)-valueLE (P.bit x ∘ b)) at H
  rw [hw,hb] at H
  have hF : S.1.bit x ∘ f ∘ e ∘ s = P.bit x ∘ s := by
    funext j
    simp [S,f,A,e]
  have hK : S.1.bit x (f A.2.2.2) = decide (cv ≤ v) := by
    exact (muxWord_lift _ _ _ _ _ _).trans H.1
  change valueLE (S.1.bit x ∘ insertLow (f A.2.2.2) (f ∘ e ∘ s)) =
      2*sv+(if cv ≤ v then 1 else 0) ∧
    valueLE (S.1.bit x ∘ S.2.2) = (if cv ≤ v then v-cv else v)
  rw [insertLow_map,hK,show S.1.bit x ∘ (f ∘ e ∘ s) = P.bit x ∘ s from hF]
  have hSmall : 2*sv+digit (decide (cv ≤ v)) < 2^m := by
    have H' : digit (decide (cv ≤ v)) ≤ 1 := by simp [digit]; split_ifs <;> omega
    change 4*sv+1 < 2^m at hroot
    omega
  rw [valueLE_insertLow _ _ hSmall]
  constructor
  · simp [digit,sv]
  · have eOut : S.1.bit x ∘ S.2.2 =
        if cv ≤ v then A.1.bit x ∘ A.2.2.1 else P.bit x ∘ w := by
      funext j
      change S.1.bit x (S.2.2 j) = _
      rw [muxWord_correct,H.1]
      by_cases h : cv ≤ v
      · simp [h]
      · simp [h,e,A]
    rw [eOut]
    split_ifs with h
    · exact H.2.trans (by rw [if_pos h])
    · exact hw

def squareRootLoop {n m : ℕ} (P : Prefix n) (zero one : Wire P)
    (s rem : Fin m → Wire P) {r : ℕ} (chunks : Fin r → Wire P × Wire P) :
    Σ Q : Prefix n, (Wire P → Wire Q) × ((Fin m → Wire Q) × (Fin m → Wire Q)) :=
  match r with
  | 0 => ⟨P,id,s,rem⟩
  | r+1 =>
      let S := P.squareRootStep zero one (chunks 0).1 (chunks 0).2 s rem
      let e := S.2.1
      let T := S.1.squareRootLoop (e zero) (e one) S.2.2.1 S.2.2.2
        (fun i : Fin r => (e (chunks i.succ).1,e (chunks i.succ).2))
      ⟨T.1,T.2.1 ∘ e,T.2.2⟩
termination_by r

theorem squareRootLoop_size {n m r : ℕ} (P : Prefix n) (zero one : Wire P)
    (s rem : Fin m → Wire P) (chunks : Fin r → Wire P × Wire P) :
    (P.squareRootLoop zero one s rem chunks).1.gates.length = P.gates.length+(15*m+1)*r := by
  induction r generalizing P with
  | zero => rw [squareRootLoop]; rfl
  | succ r ih => rw [squareRootLoop,ih,squareRootStep_size,Nat.mul_succ]; omega

@[simp] theorem squareRootLoop_lift {n m r : ℕ} (P : Prefix n) (zero one w : Wire P)
    (s rem : Fin m → Wire P) (chunks : Fin r → Wire P × Wire P) (x : Fin n → Bool) :
    (P.squareRootLoop zero one s rem chunks).1.bit x
      ((P.squareRootLoop zero one s rem chunks).2.1 w) = P.bit x w := by
  induction r generalizing P with
  | zero => rw [squareRootLoop]; rfl
  | succ r ih =>
      rw [squareRootLoop]
      simp only [Function.comp_apply,ih,squareRootStep_lift]

def valueBase4 : {r : ℕ} → (Fin r → ℕ) → ℕ
  | 0, _ => 0
  | r+1, w => 4^r*w 0+valueBase4 (fun i : Fin r => w i.succ)

def chunkValue {n : ℕ} (P : Prefix n) (x : Fin n → Bool) (c : Wire P × Wire P) : ℕ :=
  2*digit (P.bit x c.1)+digit (P.bit x c.2)

theorem chunkValue_limit {n : ℕ} (P : Prefix n) (x : Fin n → Bool) (c : Wire P × Wire P) :
    P.chunkValue x c < 4 := by
  unfold chunkValue
  cases P.bit x c.1 <;> cases P.bit x c.2 <;> decide

theorem squareRootLoop_correct {n m r : ℕ} (P : Prefix n) (zero one : Wire P)
    (s rem : Fin m → Wire P) (chunks : Fin r → Wire P × Wire P) (x : Fin n → Bool)
    (hzero : P.bit x zero = false) (hone : P.bit x one = true)
    (j : ℕ) (hwidth : j+r+3 ≤ m)
    (hS : valueLE (P.bit x ∘ s) < 2^j)
    (hR : valueLE (P.bit x ∘ rem) < 2*valueLE (P.bit x ∘ s)+1) :
    let T := P.squareRootLoop zero one s rem chunks
    let a := valueLE (P.bit x ∘ s)
    let b := valueLE (P.bit x ∘ rem)
    let sv := valueLE (T.1.bit x ∘ T.2.2.1)
    let rv := valueLE (T.1.bit x ∘ T.2.2.2)
    4^r*(a^2+b)+valueBase4 (P.chunkValue x ∘ chunks) = sv^2+rv ∧ rv < 2*sv+1 := by
  induction r generalizing P j with
  | zero => rw [squareRootLoop]; simpa [valueBase4] using hR
  | succ r ih =>
      rw [squareRootLoop]
      let S := P.squareRootStep zero one (chunks 0).1 (chunks 0).2 s rem
      let e := S.2.1
      let ch : Fin r → Wire S.1 × Wire S.1 := fun i =>
        (e (chunks i.succ).1,e (chunks i.succ).2)
      let T := S.1.squareRootLoop (e zero) (e one) S.2.2.1 S.2.2.2 ch
      let a := valueLE (P.bit x ∘ s)
      let b := valueLE (P.bit x ∘ rem)
      let c := P.chunkValue x (chunks 0)
      let a' := valueLE (S.1.bit x ∘ S.2.2.1)
      let b' := valueLE (S.1.bit x ∘ S.2.2.2)
      let v := 4*b+2*digit (P.bit x (chunks 0).1)+digit (P.bit x (chunks 0).2)
      have hvc : v = 4*b+c := by dsimp [v,c,chunkValue]; ring
      have hA : a < 2^j := hS
      have hB : b < 2*a+1 := hR
      have hC : c < 4 := chunkValue_limit _ _ _
      have hPow : 8*(2^j) ≤ 2^m := by
        rw [show (8:ℕ) = 2^3 by decide,← pow_add]
        exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      have hfit1 : 4*a+1 < 2^m := by omega
      have hfit2 : v < 2^m := by rw [hvc]; omega
      have H := squareRootStep_correct P zero one (chunks 0).1 (chunks 0).2 s rem x
        hzero hone hfit1 (by dsimp [v,c,chunkValue] at hfit2; omega)
      change a' = 2*a+(if 4*a+1 ≤ v then 1 else 0) ∧
        b' = (if 4*a+1 ≤ v then v-(4*a+1) else v) at H
      have Hstep : 4*(a^2+b)+c = a'^2+b' ∧ b' < 2*a'+1 ∧ a' < 2^(j+1) := by
        rw [H.1,H.2,pow_succ]
        by_cases HH : 4*a+1 ≤ v
        · rw [if_pos HH,if_pos HH]
          have hf := Nat.sub_add_cancel HH
          rw [hvc] at hf
          rw [hvc]
          exact ⟨by nlinarith,by omega,by omega⟩
        · rw [if_neg HH,if_neg HH]
          refine ⟨by rw [hvc]; ring,by omega,by omega⟩
      have hz : S.1.bit x (e zero)=false := by simpa [S,e] using hzero
      have ho : S.1.bit x (e one)=true := by simpa [S,e] using hone
      have HC : S.1.chunkValue x ∘ ch = fun i => P.chunkValue x (chunks i.succ) := by
        funext i
        simp [S,e,ch,chunkValue]
      have hIH := ih S.1 (e zero) (e one) S.2.2.1 S.2.2.2 ch hz ho (j+1)
        (by omega) Hstep.2.2 Hstep.2.1
      change 4^r*(a'^2+b')+valueBase4 (S.1.chunkValue x ∘ ch) =
          valueLE (T.1.bit x ∘ T.2.2.1)^2+valueLE (T.1.bit x ∘ T.2.2.2) ∧ _ at hIH
      rw [HC] at hIH
      refine ⟨?_,hIH.2⟩
      change 4^(r+1)*(a^2+b)+valueBase4 (P.chunkValue x ∘ chunks) = _
      rw [pow_succ,valueBase4]
      change 4^r*4*(a^2+b)+(4^r*c+valueBase4 (fun i => P.chunkValue x (chunks i.succ))) = _
      calc
        _ = 4^r*(4*(a^2+b)+c)+valueBase4 (fun i => P.chunkValue x (chunks i.succ)) := by ring
        _ = _ := by rw [Hstep.1]; exact hIH.1

end Prefix
end HermiteWordCircuit

set_option maxHeartbeats 0
set_option maxRecDepth 3000
namespace HermiteWordCircuit.Prefix

def signedMultiply {n m : ℕ} (P : Prefix n) (zero : Wire P)
    (a b : SignedWord P m) :
    Σ Q : Prefix n, (Wire P → Wire Q) × SignedWord Q m :=
  let X := P.xor (a 0) (b 0)
  let e := X.2.1
  let T := X.1.multiply (e zero) (fun i : Fin m => e (a i.succ)) (fun i : Fin m => e (b i.succ))
  ⟨T.1,T.2.1 ∘ e,Fin.cons (T.2.1 X.2.2) T.2.2⟩

theorem signedMultiply_size {n m : ℕ} (P : Prefix n) (zero : Wire P) (a b : SignedWord P m) :
    (P.signedMultiply zero a b).1.gates.length = P.gates.length+12*m*m+4 := by
  simp only [signedMultiply,multiply_size,xor_size]
  omega

@[simp] theorem signedMultiply_lift {n m : ℕ} (P : Prefix n) (zero w : Wire P)
    (a b : SignedWord P m) (x : Fin n → Bool) :
    (P.signedMultiply zero a b).1.bit x ((P.signedMultiply zero a b).2.1 w) = P.bit x w := by
  simp only [signedMultiply,Function.comp_apply,multiply_lift,xor_lift_bit]

theorem signedMultiply_correct {n m : ℕ} (P : Prefix n) (zero : Wire P)
    (a b : SignedWord P m) (x : Fin n → Bool) (hz : P.bit x zero = false)
    (hfit : valueLE (fun i : Fin m => P.bit x (a i.succ))*
      valueLE (fun i : Fin m => P.bit x (b i.succ)) < 2^m) :
    let T := P.signedMultiply zero a b
    signedValue (T.1.bit x ∘ T.2.2) = signedValue (P.bit x ∘ a)*signedValue (P.bit x ∘ b) := by
  let X := P.xor (a 0) (b 0)
  let e := X.2.1
  let a' : Fin m → Wire X.1 := fun i => e (a i.succ)
  let b' : Fin m → Wire X.1 := fun i => e (b i.succ)
  let T := X.1.multiply (e zero) a' b'
  have ha : X.1.bit x ∘ a' = fun i => P.bit x (a i.succ) := by funext i; simp [X,e,a']
  have hb : X.1.bit x ∘ b' = fun i => P.bit x (b i.succ) := by funext i; simp [X,e,b']
  have H := multiply_correct X.1 (e zero) a' b' x (by simpa [X,e] using hz)
  change valueLE (T.1.bit x ∘ T.2.2) =
    (valueLE (X.1.bit x ∘ a')*valueLE (X.1.bit x ∘ b'))%(2^m) at H
  rw [ha,hb,Nat.mod_eq_of_lt hfit] at H
  change signedValue (T.1.bit x ∘ Fin.cons (T.2.1 X.2.2) T.2.2) = _
  unfold signedValue
  simp only [Function.comp_apply,Fin.cons_zero,Fin.cons_succ]
  rw [show T.1.bit x (T.2.1 X.2.2) = Bool.xor (P.bit x (a 0)) (P.bit x (b 0)) from
    (multiply_lift _ _ _ _ _ _).trans (xor_bit P (a 0) (b 0) x)]
  change (if Bool.xor (P.bit x (a 0)) (P.bit x (b 0)) then
      -(valueLE (T.1.bit x ∘ T.2.2):ℤ) else _) = _
  rw [H]
  have H' : (valueLE (fun i => T.1.bit x (T.2.2 i)):ℤ) =
      (valueLE (fun i => P.bit x (a i.succ)):ℤ)*(valueLE (fun i => P.bit x (b i.succ)):ℤ) := by
    exact_mod_cast H
  cases P.bit x (a 0) <;> cases P.bit x (b 0) <;> simp [H']

theorem signedValue_cons {m : ℕ} (f : Bool) (x : Fin m → Bool) :
    signedValue (Fin.cons f x) = if f then -(valueLE x:ℤ) else (valueLE x:ℤ) := by
  simp [signedValue]

theorem valueLE_sum {m : ℕ} (a : Fin m → Bool) :
    valueLE a = ∑ i : Fin m, digit (a i)*2^i.val := by
  induction m with
  | zero => simp [valueLE]
  | succ m ih =>
      rw [valueLE,ih,Fin.sum_univ_succ,Finset.mul_sum]
      simp only [Fin.val_zero,pow_zero,mul_one]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      simp [Fin.val_succ,pow_succ]
      ring

theorem valueBE_sum {m : ℕ} (a : Fin m → Bool) :
    valueBE a = ∑ i : Fin m, digit (a i)*2^(m-1-i.val) := by
  induction m with
  | zero => simp [valueBE]
  | succ m ih =>
      rw [valueBE,ih,Fin.sum_univ_succ]
      simp only [Fin.val_zero,Nat.sub_zero,Nat.add_sub_cancel]
      have h : 2^m*digit (a 0) = digit (a 0)*2^m := by ring
      rw [h]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      have e : m-i.succ.val = m-1-i.val := by simp; omega
      rw [e]

theorem valueBE_rev {m : ℕ} (a : Fin m → Bool) :
    valueBE (a ∘ Fin.rev) = valueLE a := by
  rw [valueBE_sum,valueLE_sum,← Equiv.sum_comp Fin.revPerm]
  apply Finset.sum_congr rfl
  intro i _
  have h : m-1-i.rev.val = i.val := by simp [Fin.val_rev]; omega
  change digit (a (i.rev.rev))*2^(m-1-i.rev.val) = digit (a i)*2^i.val
  rw [Fin.rev_rev,h]

theorem valueLE_rev {m : ℕ} (a : Fin m → Bool) :
    valueLE (a ∘ Fin.rev) = valueBE a := by
  have H := valueBE_rev (a ∘ Fin.rev)
  have e : (a ∘ Fin.rev) ∘ Fin.rev = a := by funext i; simp
  rw [e] at H
  exact H.symm

def anyWord {n : ℕ} (P : Prefix n) (zero : Wire P) {m : ℕ} (a : Fin m → Wire P) :
    Σ Q : Prefix n, (Wire P → Wire Q) × Wire Q :=
  match m with
  | 0 => ⟨P,id,zero⟩
  | m+1 =>
      let S := P.anyWord zero (fun i : Fin m => a i.succ)
      let w := S.2.1 (a 0)
      let T := S.1.append .or w S.2.2
      ⟨T,S.1.lift .or w S.2.2 ∘ S.2.1,S.1.last .or w S.2.2⟩
termination_by m

theorem anyWord_size {n m : ℕ} (P : Prefix n) (zero : Wire P) (a : Fin m → Wire P) :
    (P.anyWord zero a).1.gates.length = P.gates.length+m := by
  induction m with
  | zero => rw [anyWord]; rfl
  | succ m ih => rw [anyWord,append_length,ih]; omega

@[simp] theorem anyWord_lift {n m : ℕ} (P : Prefix n) (zero w : Wire P)
    (a : Fin m → Wire P) (x : Fin n → Bool) :
    (P.anyWord zero a).1.bit x ((P.anyWord zero a).2.1 w) = P.bit x w := by
  induction m with
  | zero => rw [anyWord]; rfl
  | succ m ih => rw [anyWord]; simp only [Function.comp_apply,lift_bit,ih]

theorem anyWord_correct {n m : ℕ} (P : Prefix n) (zero : Wire P)
    (a : Fin m → Wire P) (x : Fin n → Bool) (hz : P.bit x zero = false) :
    (P.anyWord zero a).1.bit x (P.anyWord zero a).2.2 = decide (valueLE (P.bit x ∘ a) ≠ 0) := by
  induction m with
  | zero => rw [anyWord]; simpa [valueLE] using hz
  | succ m ih =>
      rw [anyWord]
      simp only [last_bit,anyWord_lift,ih,valueLE,Function.comp_apply]
      have hl (b : Bool) (u : ℕ) :
          (b || decide (u ≠ 0)) = decide (digit b+2*u ≠ 0) := by
        cases b <;> by_cases hu : u=0 <;> simp [digit,hu]
      exact hl _ _



end HermiteWordCircuit.Prefix

open QAlgorithms
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace HermiteWordCircuit.Prefix
theorem valueBase4_sum {m : ℕ} (a : Fin m → ℕ) :
    valueBase4 a = ∑ i : Fin m, a i*4^(m-1-i.val) := by
  induction m with
  | zero => simp [valueBase4]
  | succ m ih =>
      rw [valueBase4,ih,Fin.sum_univ_succ]
      simp only [Fin.val_zero,Nat.sub_zero,Nat.add_sub_cancel]
      rw [mul_comm (4^m) (a 0)]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      have e : m-i.succ.val = m-1-i.val := by simp; omega
      rw [e]

theorem paired_value {n r : ℕ} (P : Prefix n) (x : Fin n → Bool)
    (w : Fin (r*2) → Wire P) :
    valueBase4 (fun i : Fin r =>
      P.chunkValue x (w (finProdFinEquiv (i.rev,1)),w (finProdFinEquiv (i.rev,0)))) =
      valueLE (P.bit x ∘ w) := by
  rw [valueBase4_sum,valueLE_sum,← Equiv.sum_comp finProdFinEquiv,Fintype.sum_prod_type,
    ← Equiv.sum_comp Fin.revPerm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fin.sum_univ_two]
  have H : r-1-i.rev.val = i.val := by simp [Fin.val_rev]; omega
  simp only [Fin.revPerm_apply,Fin.rev_rev,H,Function.comp_apply,chunkValue]
  have E₀ : (finProdFinEquiv (i,(0:Fin 2))).val = 2*i.val := by
    change 0+2*i.val = _
    ring
  have E₁ : (finProdFinEquiv (i,(1:Fin 2))).val = 2*i.val+1 := by
    change 1+2*i.val = _
    ring
  rw [E₀,E₁,pow_succ,pow_mul,show (2:ℕ)^2 = 4 by decide]
  ring

def unsignedSqrt {n r : ℕ} (P : Prefix n) (zero one : Wire P)
    (a : Fin (r*2) → Wire P) :
    Σ Q : Prefix n, (Wire P → Wire Q) × (Fin (r*2) → Wire Q) :=
  let Z := P.squareRootLoop zero one (fun _ => zero) (fun _ => zero)
    (fun i : Fin r => (a (finProdFinEquiv (i.rev,1)),a (finProdFinEquiv (i.rev,0))))
  ⟨Z.1,Z.2.1,Z.2.2.1⟩

theorem unsignedSqrt_size {n r : ℕ} (P : Prefix n) (zero one : Wire P)
    (a : Fin (r*2) → Wire P) :
    (P.unsignedSqrt zero one a).1.gates.length = P.gates.length+(15*(r*2)+1)*r :=
  squareRootLoop_size .. 

@[simp] theorem unsignedSqrt_lift {n r : ℕ} (P : Prefix n) (zero one w : Wire P)
    (a : Fin (r*2) → Wire P) (x : Fin n → Bool) :
    (P.unsignedSqrt zero one a).1.bit x ((P.unsignedSqrt zero one a).2.1 w) = P.bit x w :=
  squareRootLoop_lift .. 

theorem unsignedSqrt_correct {n r : ℕ} (P : Prefix n) (zero one : Wire P)
    (a : Fin (r*2) → Wire P) (x : Fin n → Bool) (hz : P.bit x zero = false)
    (ho : P.bit x one = true) (hr : 3 ≤ r) :
    let T := P.unsignedSqrt zero one a
    valueLE (T.1.bit x ∘ T.2.2) = Nat.sqrt (valueLE (P.bit x ∘ a)) := by
  let c : Fin r → Wire P × Wire P := fun i =>
    (a (finProdFinEquiv (i.rev,1)),a (finProdFinEquiv (i.rev,0)))
  let z : Fin (r*2) → Wire P := fun _ => zero
  have VZ : valueLE (P.bit x ∘ z) = 0 := by
    rw [show P.bit x ∘ z = (fun _ => false) from funext (fun _ => hz)]
    exact valueLE_const_false _
  have H := squareRootLoop_correct P zero one z z c x hz ho 0 (by omega)
    (by rw [VZ]; decide) (by rw [VZ]; decide)
  dsimp only at H
  rw [VZ] at H
  have E : valueBase4 (P.chunkValue x ∘ c) = valueLE (P.bit x ∘ a) := paired_value P x a
  rw [E] at H
  simp only [zero_pow (by decide : (2:ℕ) ≠ 0),zero_add,mul_zero] at H
  change valueLE (P.bit x ∘ a) =
    valueLE ((P.unsignedSqrt zero one a).1.bit x ∘ (P.unsignedSqrt zero one a).2.2)^2 + _ ∧ _ at H
  let w := valueLE ((P.unsignedSqrt zero one a).1.bit x ∘ (P.unsignedSqrt zero one a).2.2)
  let rv := valueLE ((P.squareRootLoop zero one z z c).1.bit x ∘
    (P.squareRootLoop zero one z z c).2.2.2)
  change valueLE (P.bit x ∘ a) = w^2+rv ∧ rv < 2*w+1 at H
  change w = Nat.sqrt (valueLE (P.bit x ∘ a))
  apply Nat.eq_sqrt'.mpr
  exact ⟨by linarith [H.1],by nlinarith [H.1,H.2]⟩

end HermiteWordCircuit.Prefix

namespace HermiteWordCircuit.Prefix

private theorem valueLE_testBit {m : ℕ} (a : ℕ) :
    valueLE (fun i : Fin m => a.testBit i.val) = a%(2^m) := by
  induction m generalizing a with
  | zero => simp [valueLE,Nat.mod_one]
  | succ m ih =>
      rw [valueLE]
      have E : (fun i : Fin m => a.testBit i.succ.val) =
          fun i => (a/2).testBit i.val := by
        funext i
        rw [Nat.testBit_div_two]
        rfl
      rw [E,ih]
      have HB : digit (a.testBit 0) = a%2 := by
        rw [Nat.testBit_eq_decide_div_mod_eq]
        simp only [pow_zero,Nat.div_one,digit,decide_eq_true_eq]
        have := Nat.mod_lt a (by decide : 0 < 2)
        split_ifs <;> omega
      change digit (a.testBit 0)+2*(a/2%2^m) = a%2^(m+1)
      rw [HB,pow_succ,mul_comm (2^m) 2]
      exact (Nat.mod_mul (x := a) (a := 2) (b := 2^m)).symm

def constantWord {n : ℕ} (P : Prefix n) (zero one : Wire P) (m : ℕ) (a : ℤ) :
    SignedWord P m :=
  Fin.cons (if a < 0 then one else zero)
    (fun i => if a.natAbs.testBit i.val then one else zero)

theorem signedValue_natural_magnitude {m : ℕ} (a : Fin (m+1) → Bool) :
    (signedValue a).natAbs = valueLE (fun i : Fin m => a i.succ) := by
  unfold signedValue
  split_ifs <;> simp

theorem constantWord_correct {n m : ℕ} (P : Prefix n) (zero one : Wire P) (a : ℤ)
    (x : Fin n → Bool) (hz : P.bit x zero = false) (ho : P.bit x one = true)
    (ha : a.natAbs < 2^m) :
    signedValue (P.bit x ∘ constantWord P zero one m a) = a := by
  have E : P.bit x ∘ constantWord P zero one m a =
      Fin.cons (decide (a<0)) (fun i : Fin m => a.natAbs.testBit i.val) := by
    funext j
    refine Fin.cases ?_ (fun i => ?_) j
    · simp [constantWord]
      split_ifs <;> simp_all
    · simp only [constantWord,Fin.cons_succ,Function.comp_apply]
      cases a.natAbs.testBit i.val <;> simp_all
  rw [E,signedValue_cons,valueLE_testBit,Nat.mod_eq_of_lt ha]
  by_cases h : a<0
  · have H : (a.natAbs:ℤ) = -a := Int.ofNat_natAbs_of_nonpos h.le
    simp [h,H]
  · have H : (a.natAbs:ℤ) = a := Int.natAbs_of_nonneg (le_of_not_gt h)
    simp [h,H]

private theorem signedValue_of_nonnegative {m : ℕ} (a : Fin (m+1) → Bool)
    (h : 0 ≤ signedValue a) :
    signedValue a = (valueLE (fun i : Fin m => a i.succ):ℤ) := by
  unfold signedValue at *
  split_ifs at * <;> omega


def constantCertified (m : ℕ) (a : ℤ) : CertifiedWordOp m 0 where
  value := fun _ => a
  valid := fun _ => a.natAbs < 2^m
  cost := 0
  extend := fun P z o _ => ⟨P,id,constantWord P z o m a⟩
  size_bound := by intro; simp
  preserve := fun _ _ _ _ _ _ => rfl
  correct := by
    intro n P z o as x hz ho values ha
    exact constantWord_correct P z o a x hz ho ha

def mulCertified (m : ℕ) : CertifiedWordOp m 2 where
  value := fun as => as 0 * as 1
  valid := fun as => (as 0).natAbs*(as 1).natAbs < 2^m
  cost := 12*m*m+4
  extend := fun P z _ as => P.signedMultiply z (as 0) (as 1)
  size_bound := by intro n P z o as; rw [signedMultiply_size]; omega
  preserve := fun P z o w as x => signedMultiply_lift P z w (as 0) (as 1) x
  correct := by
    intro n P z o as x hz ho values h
    apply signedMultiply_correct P z (as 0) (as 1) x hz
    simpa only [values,signedValue_natural_magnitude,Function.comp_apply] using h

def negateCertified (m : ℕ) : CertifiedWordOp m 1 where
  value := fun as => -as 0
  valid := fun _ => True
  cost := 1
  extend := fun P _ _ as =>
    let w := as 0 0
    let Q := P.append .not w w
    let L := P.lift .not w w
    ⟨Q,L,Fin.cons (P.last .not w w) (fun j => L (as 0 j.succ))⟩
  size_bound := by intro n P z o as; exact (append_length ..).le
  preserve := fun P _ _ w as x => lift_bit P .not (as 0 0) (as 0 0) w x
  correct := by
    intro n P z o as x hz ho values h
    let w := as 0 0
    let Q := P.append .not w w
    let e := P.lift .not w w
    change signedValue (Q.bit x ∘ Fin.cons (P.last .not w w) (fun j => e (as 0 j.succ))) = _
    have E : Q.bit x ∘ Fin.cons (P.last .not w w) (fun j => e (as 0 j.succ)) =
        Fin.cons (!P.bit x w) (fun j => P.bit x (as 0 j.succ)) := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp [Q,w,e]
    rw [E,signedValue_cons]
    dsimp [values,signedValue]
    change (if !P.bit x w then -(valueLE _ : ℤ) else _) =
      -(if P.bit x w then -(valueLE _ : ℤ) else _)
    cases P.bit x w <;> simp

def signSelect {n m : ℕ} (P : Prefix n) (zero : Wire P)
    (test a b : SignedWord P m) :
    Σ Q : Prefix n, (Wire P → Wire Q) × SignedWord Q m :=
  let Z := P.anyWord zero (fun i : Fin m => test i.succ)
  let e := Z.2.1
  let s := e (test 0)
  let Q := Z.1.append .and s Z.2.2
  let f := Z.1.lift .and s Z.2.2
  let T := Q.muxWord (Z.1.last .and s Z.2.2) (f ∘ e ∘ a) (f ∘ e ∘ b)
  ⟨T.1,T.2.1 ∘ f ∘ e,T.2.2⟩

theorem signSelect_size {n m : ℕ} (P : Prefix n) (zero : Wire P) (t a b : SignedWord P m) :
    (P.signSelect zero t a b).1.gates.length = P.gates.length+4*m+5 := by
  simp only [signSelect,anyWord_size,muxWord_size,append_length]
  omega

@[simp] theorem signSelect_lift {n m : ℕ} (P : Prefix n) (zero w : Wire P)
    (t a b : SignedWord P m) (x : Fin n → Bool) :
    (P.signSelect zero t a b).1.bit x ((P.signSelect zero t a b).2.1 w) = P.bit x w := by
  simp only [signSelect,Function.comp_apply,muxWord_lift,lift_bit,anyWord_lift]

theorem signSelect_correct {n m : ℕ} (P : Prefix n) (zero : Wire P) (t a b : SignedWord P m)
    (x : Fin n → Bool) (hz : P.bit x zero = false) :
    let T := P.signSelect zero t a b
    signedValue (T.1.bit x ∘ T.2.2) =
      if signedValue (P.bit x ∘ t) < 0 then signedValue (P.bit x ∘ a) else signedValue (P.bit x ∘ b) := by
  let ts : Fin m → Wire P := fun i => t i.succ
  let Z := P.anyWord zero ts
  let e := Z.2.1
  let s := e (t 0)
  let C := Z.1.append .and s Z.2.2
  let f := Z.1.lift .and s Z.2.2
  let c := Z.1.last .and s Z.2.2
  let T := C.muxWord c (f ∘ e ∘ a) (f ∘ e ∘ b)
  have cond : C.bit x c = decide (signedValue (P.bit x ∘ t) < 0) := by
    rw [last_bit,show Z.1.bit x s = P.bit x (t 0) from anyWord_lift _ _ _ _ _,
      show Z.1.bit x Z.2.2 = decide (valueLE (P.bit x ∘ ts) ≠ 0) from
        anyWord_correct _ _ _ _ hz]
    change (P.bit x (t 0) && decide (valueLE (P.bit x ∘ ts) ≠ 0)) =
      decide ((if P.bit x (t 0) then -(valueLE (P.bit x ∘ ts):ℤ) else _) < 0)
    have h (s : Bool) (m : ℕ) : (s && decide (m≠0)) =
        decide ((if s then -(m:ℤ) else (m:ℤ))<0) := by
      cases s <;> by_cases q : m=0 <;> simp [q] <;> omega
    exact h _ _
  have E : T.1.bit x ∘ T.2.2 =
      if signedValue (P.bit x ∘ t) < 0 then P.bit x ∘ a else P.bit x ∘ b := by
    funext j
    change T.1.bit x (T.2.2 j) = _
    rw [muxWord_correct,cond]
    have H (w : Wire P) : C.bit x (f (e w)) = P.bit x w :=
      (lift_bit _ _ _ _ _ _).trans (anyWord_lift _ _ _ _ _)
    by_cases h : signedValue (P.bit x ∘ t) < 0 <;> simp [h,H]
  change signedValue (T.1.bit x ∘ T.2.2) = _
  rw [E]
  split_ifs <;> rfl

def selectCertified (m : ℕ) : CertifiedWordOp m 3 where
  value := fun as => if as 0 < 0 then as 1 else as 2
  valid := fun _ => True
  cost := 4*m+5
  extend := fun P z _ as => P.signSelect z (as 0) (as 1) (as 2)
  size_bound := by intro n P z o as; rw [signSelect_size]; omega
  preserve := fun P z o w as x => signSelect_lift P z w (as 0) (as 1) (as 2) x
  correct := by
    intro n P z o as x hz ho values h
    exact signSelect_correct P z (as 0) (as 1) (as 2) x hz

def sqrtCertified (r : ℕ) (hr : 3 ≤ r) : CertifiedWordOp (r*2) 1 where
  value := fun a => (Nat.sqrt (a 0).natAbs:ℤ)
  valid := fun a => 0 ≤ a 0
  cost := (15*(r*2)+1)*r
  extend := fun P z o as =>
    let T := P.unsignedSqrt z o (fun j => as 0 j.succ)
    ⟨T.1,T.2.1,Fin.cons (T.2.1 z) T.2.2⟩
  size_bound := by
    intro n P z o as
    exact (unsignedSqrt_size P z o (fun j => as 0 j.succ)).le
  preserve := fun P z o w as x => unsignedSqrt_lift P z o w (fun i => as 0 i.succ) x
  correct := by
    intro n P z o as x hz ho values h
    let T := P.unsignedSqrt z o (fun j => as 0 j.succ)
    have H := unsignedSqrt_correct P z o (fun j => as 0 j.succ) x hz ho hr
    change signedValue (T.1.bit x ∘ Fin.cons (T.2.1 z) T.2.2) = _
    have E : T.1.bit x ∘ Fin.cons (T.2.1 z) T.2.2 =
        Fin.cons false (T.1.bit x ∘ T.2.2) := by
      funext i
      refine Fin.cases ?_ (fun _ => rfl) i
      exact (unsignedSqrt_lift P z o z (fun j => as 0 j.succ) x).trans hz
    rw [E,signedValue_cons]
    simp only [values,Bool.false_eq_true,if_false,signedValue_natural_magnitude,Function.comp_apply]
    exact_mod_cast H





end HermiteWordCircuit.Prefix

open QAlgorithms HermiteWordCircuit HermiteWordCircuit.Prefix Section5Verified.HermiteArithmetic
set_option maxHeartbeats 0
theorem solution :
    ∀ r : ℕ, 3 ≤ r →
      (∀ a : ℤ, ∀ dst : ℕ, ∃ j : WordInstruction (r*2), Implements j ⟨.constant a,dst⟩) ∧
      (∀ a dst : ℕ, ∃ j : WordInstruction (r*2), Implements j ⟨.neg a,dst⟩) ∧
      (∀ a b dst : ℕ, ∃ j : WordInstruction (r*2), Implements j ⟨.mul a b,dst⟩) ∧
      (∀ a dst : ℕ, ∃ j : WordInstruction (r*2), Implements j ⟨.sqrt a,dst⟩) ∧
      (∀ a b c dst : ℕ, ∃ j : WordInstruction (r*2), Implements j ⟨.select a b c,dst⟩) := by
  intro r hr
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro a dst
    exact ⟨⟨0,constantCertified _ a,Fin.elim0,dst⟩,fun _ => rfl,fun _ => Iff.rfl,by simp [constantCertified]⟩
  · intro a dst
    exact ⟨⟨1,negateCertified _,fun _ => a,dst⟩,fun _ => rfl,fun _ => Iff.rfl,
      by change 1 ≤ _; nlinarith [Nat.zero_le r, Nat.zero_le (r*r)]⟩
  · intro a b dst
    exact ⟨⟨2,mulCertified _,![a,b],dst⟩,fun _ => rfl,fun _ => Iff.rfl,
      by change 12*(r*2)*(r*2)+4 ≤ _; nlinarith [Nat.zero_le r, Nat.zero_le (r*r)]⟩
  · intro a dst
    exact ⟨⟨1,sqrtCertified r hr,fun _ => a,dst⟩,fun _ => rfl,fun _ => Iff.rfl,
      by change (15*(r*2)+1)*r ≤ _; nlinarith [Nat.zero_le r, Nat.zero_le (r*r)]⟩
  · intro a b c dst
    exact ⟨⟨3,selectCertified _,![a,b,c],dst⟩,fun _ => rfl,fun _ => Iff.rfl,
      by change 4*(r*2)+5 ≤ _; nlinarith [Nat.zero_le r, Nat.zero_le (r*r)]⟩
