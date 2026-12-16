-- Prove2me | solution 1 for XYSort.fast_multiplication
-- status  : ACCEPTED   (prove)
-- author  : @orz
-- created : 2026-12-16T01:10:47.685547+00:00
-- url     : https://prove2.me/submissions/81ab87d3-ca1d-4682-b1fb-89192bb4687d

import Definitions.hex_f3.hex_f5.Def_XYMachine
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open XYSort

namespace XYSort.Fast
open Finset
variable {R d : ℕ} {α : Type} [CommSemiring α]

abbrev Vec (R d : ℕ) := Fin d → Fin R
abbrev Mat (R : ℕ) (α : Type) := Fin R → Fin R → α

def plate (M : Mat R α) (j : Fin d) (x : Vec R d → α) (i : Vec R d) :=
  ∑ t, M (i j) t * x (Function.update i j t)

def sweep (M : Mat R α) (x : Vec R d → α) : ℕ → Vec R d → α
  | 0 => x
  | j+1 => if h : j<d then plate M ⟨j,h⟩ (sweep M x j) else sweep M x j

def tensor (M : Mat R α) (x : Vec R d → α) := sweep M x d

private def entry (M : Mat R α) (l : ℕ) (i k : Vec R d) (j : Fin d) : α :=
  if j.val < l then M (i j) (k j) else if i j = k j then 1 else 0

private theorem digit_step (M : Mat R α) (j : Fin d) (i k : Vec R d) :
    ∑ t, M (i j) t * ∏ v, entry M j.val (Function.update i j t) k v =
    ∏ v, entry M (j.val+1) i k v := by
  have part (t : Fin R) : ∏ v, entry M j.val (Function.update i j t) k v =
      (if t=k j then 1 else 0) * ∏ v ∈ univ.erase j, entry M (j.val+1) i k v := by
    rw [← mul_prod_erase univ _ (mem_univ j)]
    congr 1
    · simp [entry]
    · apply prod_congr rfl
      intro v hv
      have ne : v ≠ j := (mem_erase.mp hv).1
      have n : v.val ≠ j.val := fun e => ne (Fin.ext e)
      simp only [entry, Function.update_of_ne ne,show v.val < j.val+1 ↔ v.val < j.val by omega]
  simp_rw [part, ← mul_assoc]
  rw [← sum_mul, ← mul_prod_erase univ _ (mem_univ j)]
  simp [entry]

theorem sweep_apply (M : Mat R α) (x : Vec R d → α) (l : ℕ) (bound : l ≤ d) (i : Vec R d) :
    sweep M x l i = ∑ k, (∏ v, entry M l i k v) * x k := by
  induction l generalizing i with
  | zero =>
    simp only [sweep, entry, Nat.not_lt_zero, if_false, prod_boole, mem_univ, forall_const,
      ← funext_iff, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, if_true]
  | succ l ih =>
    rw [sweep, dif_pos (show l < d from bound),plate]
    simp_rw [ih (Nat.le_of_succ_le bound),mul_sum,← mul_assoc]
    rw [sum_comm]
    apply sum_congr rfl
    intro k _
    rw [← sum_mul]
    exact congrArg (· * x k) (digit_step M ⟨l,bound⟩ i k)

theorem tensor_apply (M : Mat R α) (x : Vec R d → α) (i : Vec R d) :
    tensor M x i = ∑ k, (∏ v, M (i v) (k v)) * x k := by
  rw [tensor,sweep_apply _ _ _ le_rfl]
  simp only [entry,Fin.isLt,if_true]

def op (U V W : Mat R α) (x y : Vec R d → α) (j : Vec R d) :=
  tensor W (fun t => tensor U x t * tensor V y t) j

theorem op_expand (U V W : Mat R α) (x y : Vec R d → α) (j : Vec R d) :
    op U V W x y j =
      ∑ a, ∑ b, (∏ i, ∑ t, W (j i) t * U t (a i) * V t (b i)) * (x a * y b) := by
  simp only [op,tensor_apply,sum_mul,mul_sum]
  conv_rhs => rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [Fintype.prod_sum (κ := fun _ : Fin d => Fin R),sum_mul]
  apply sum_congr rfl
  intro t _
  rw [prod_mul_distrib,prod_mul_distrib]
  ring

theorem op_map {β : Type} [CommSemiring β] (g : α →+* β)
    (U V W : Mat R α) (x y : Vec R d → α) (j : Vec R d) :
    g (op U V W x y j) = op (fun i k => g (U i k)) (fun i k => g (V i k))
      (fun i k => g (W i k)) (g ∘ x) (g ∘ y) j := by
  simp only [op_expand,map_sum,map_mul,map_prod,Function.comp_apply]

def address (i : Vec R d) := (finFunctionFinEquiv i).val

theorem address_lt (i : Vec R d) : address i < R^d := (finFunctionFinEquiv i).isLt

theorem address_digit (i : Vec R d) (j : Fin d) :
    address i / R^j.val % R = (i j).val := by
  change ((finFunctionFinEquiv.symm (finFunctionFinEquiv i)) j).val = _
  rw [Equiv.symm_apply_apply]

theorem address_update (i : Vec R d) (j : Fin d) (t : Fin R) :
    address (Function.update i j t) =
      address i - address i / R^j.val % R * R^j.val + t.val*R^j.val := by
  rw [address_digit]
  unfold address
  rw [finFunctionFinEquiv_apply,finFunctionFinEquiv_apply,
    ← add_sum_erase univ _ (mem_univ j),← add_sum_erase univ (fun v => (i v).val * R^v.val) (mem_univ j)]
  have part : ∑ v ∈ univ.erase j, (Function.update i j t v).val * R^v.val =
      ∑ v ∈ univ.erase j, (i v).val * R^v.val := by
    apply sum_congr rfl
    intro v hv
    rw [Function.update_of_ne (mem_erase.mp hv).1]
  rw [part,Function.update_self]
  omega

end XYSort.Fast

namespace XYSort.Fast
open Finset Matrix
variable {K d : ℕ}

def points (K : ℕ) (t : Fin (2*K)) : ℤ := t.val
def vand (K : ℕ) := Matrix.vandermonde (points K)
def scale (K : ℕ) := (vand K).det.natAbs

theorem scale_pos (K : ℕ) : 0 < scale K := by
  apply Int.natAbs_pos.mpr
  apply Matrix.det_vandermonde_ne_zero_iff.mpr
  intro i j h
  exact Fin.ext (Int.natCast_inj.mp h)

def forward (K : ℕ) : Mat (2*K) ℤ := fun t i => vand K t i
noncomputable def back (K : ℕ) : Mat (2*K) ℤ :=
  fun j t => (vand K).det.sign * (vand K).adjugate j t

theorem interpolate (i j a : Fin (2*K)) (h : i.val+j.val<2*K) :
    ∑ t, back K a t * forward K t i * forward K t j =
      if i.val+j.val=a.val then (scale K : ℤ) else 0 := by
  let b : Fin (2*K) := ⟨i.val+j.val,h⟩
  have mul (t : Fin (2*K)) : forward K t i * forward K t j = vand K t b := by
    change (points K t) ^ i.val * (points K t) ^ j.val = (points K t) ^ (i.val+j.val)
    rw [pow_add]
  simp_rw [mul_assoc,mul,back,mul_assoc]
  rw [← mul_sum, ← Matrix.mul_apply, Matrix.adjugate_mul, Matrix.smul_apply, Matrix.one_apply]
  by_cases he : a=b
  · rw [if_pos he,smul_eq_mul,mul_one,Int.sign_mul_self]
    rw [if_pos (show i.val+j.val=a.val from congrArg Fin.val he.symm)]
    rfl
  · rw [if_neg he,smul_eq_mul,mul_zero,mul_zero]
    exact (if_neg (fun e => he (Fin.ext e.symm))).symm

def exponent {R : ℕ} (K : ℕ) (a : Vec R d) := ∑ j, (a j).val * K^j.val

def Fits (K : ℕ) (a : Vec (2*K) d) := ∀ j, (a j).val < K

instance fitsDecidable (a : Vec (2*K) d) : Decidable (Fits K a) := by
  unfold Fits
  infer_instance

def source (K : ℕ) (x : ℕ) (a : Vec (2*K) d) :=
  if Fits K a then x / 2^(exponent K a) % 2 else 0

def coeff (K x y : ℕ) (j : Vec (2*K) d) :=
  ∑ a : Vec (2*K) d, ∑ b : Vec (2*K) d,
    if ∀ l, (a l).val + (b l).val = (j l).val then source K x a * source K y b else 0

theorem coeff_bound (K x y : ℕ) (j : Vec (2*K) d) :
    coeff K x y j ≤ ((2*K)^d)^2 := by
  have one (x : ℕ) (a : Vec (2*K) d) : source K x a ≤ 1 := by
    unfold source
    split
    · exact Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
    · decide
  unfold coeff
  refine (sum_le_sum (s := univ) (g := fun _ : Vec (2*K) d => ∑ _ : Vec (2*K) d, 1)
    (fun a _ => sum_le_sum fun b _ => ?_)).trans ?_
  · split
    · exact Nat.mul_le_mul (one _ _) (one _ _)
    · decide
  · simp [Vec,sq]

theorem coeff_expand (K x y : ℕ) (j : Vec (2*K) d) :
    op (forward K) (forward K) (back K)
      (fun a => (source K x a : ℤ)) (fun a => (source K y a : ℤ)) j =
      (↑(scale K)^d:ℤ) * (coeff K x y j : ℤ) := by
  rw [op_expand,coeff]
  simp only [Nat.cast_sum,mul_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  by_cases ha : Fits K a
  · by_cases hb : Fits K b
    · have h (l : Fin d) := interpolate (a l) (b l) (j l) (by
        have := ha l
        have := hb l
        omega)
      simp_rw [h]
      rw [prod_ite_zero]
      simp only [mem_univ,forall_const,prod_const,card_univ,Fintype.card_fin]
      split <;> simp
    · simp [source,hb]
  · simp [source,ha]

theorem restore (K x y : ℕ) (j : Vec (2*K) d) {R : ℕ} [NeZero R]
    (room : scale K ^ d * ((2*K)^d)^2 < R) :
    (op (fun i t => (forward K i t : ZMod R)) (fun i t => (forward K i t : ZMod R))
      (fun i t => (back K i t : ZMod R)) (fun a => (source K x a : ZMod R))
      (fun a => (source K y a : ZMod R)) j).val / (scale K ^ d) = coeff K x y j := by
  have h := congrArg (Int.castRingHom (ZMod R)) (coeff_expand K x y j)
  rw [op_map] at h
  simp only [Int.coe_castRingHom,Function.comp_def,Int.cast_natCast,Int.cast_pow,Int.cast_mul] at h
  have lim := (Nat.mul_le_mul_left (scale K ^ d) (coeff_bound K x y j)).trans_lt room
  rw [h,← Nat.cast_pow,← Nat.cast_mul,ZMod.val_natCast_of_lt lim]
  exact Nat.mul_div_cancel_left _ (Nat.pow_pos (scale_pos K))

end XYSort.Fast

namespace XYSort.Fast
open Finset
variable {K d : ℕ}

private theorem bit_sum (x u : ℕ) :
    ∑ i ∈ range u, (x / 2^i % 2)*2^i = x % 2^u := by
  induction u with
  | zero => simp [Nat.mod_one]
  | succ u ih =>
    rw [sum_range_succ,ih,pow_succ]
    have h := Nat.mod_add_div x (2^u)
    have g := Nat.mod_add_div (x / 2^u) 2
    have b := Nat.mod_add_div x (2^u*2)
    rw [← Nat.div_div_eq_div_mul] at b
    have p := congrArg (fun z => 2^u * z) g
    rw [Nat.mul_add,← Nat.mul_assoc,Nat.mul_comm (2^u)] at p
    omega

def inflate (a : Vec K d) : Vec (2*K) d := fun j => ⟨(a j).val,by have := (a j).isLt; omega⟩

theorem inflate_ok (a : Vec K d) : Fits K (inflate a) := fun j => (a j).isLt

theorem source_sum (K d x : ℕ) (h : x < 2^(K^d)) :
    ∑ a : Vec (2*K) d, source K x a * 2^(exponent K a) = x := by
  have he : ∑ a : Vec (2*K) d, source K x a * 2^(exponent K a) =
      ∑ a ∈ (univ : Finset (Vec (2*K) d)).filter (Fits K), (x / 2^(exponent K a) % 2) * 2^(exponent K a) := by
    simp [sum_filter,source,ite_mul]
  rw [he]
  conv_rhs => rw [← Nat.mod_eq_of_lt h,← bit_sum]
  apply sum_bij (fun a _ => exponent K a)
  · intro a ha
    have hm := (mem_filter.mp ha).2
    let a' : Vec K d := fun j => ⟨(a j).val,hm j⟩
    exact mem_range.mpr (address_lt a')
  · intro a ha b hb eq
    have hm := (mem_filter.mp ha).2
    have hn := (mem_filter.mp hb).2
    let a' : Vec K d := fun j => ⟨(a j).val,hm j⟩
    let b' : Vec K d := fun j => ⟨(b j).val,hn j⟩
    have h' : a'=b' := finFunctionFinEquiv.injective (Fin.ext eq)
    funext j
    exact Fin.ext (congrArg (@Fin.val K) (congrFun h' j))
  · intro i hi
    let t : Fin (K^d) := ⟨i,mem_range.mp hi⟩
    let a : Vec K d := finFunctionFinEquiv.symm t
    exact ⟨inflate a,mem_filter.mpr ⟨mem_univ _,inflate_ok a⟩,
      congrArg Fin.val (finFunctionFinEquiv.apply_symm_apply t)⟩
  · intro a _
    rfl

theorem coeff_sum (K d x y : ℕ) (hx : x < 2^(K^d)) (hy : y < 2^(K^d)) :
    ∑ j : Vec (2*K) d, coeff K x y j * 2^(exponent K j) = x*y := by
  conv_rhs => rw [← source_sum K d x hx,← source_sum K d y hy]
  simp only [coeff,sum_mul,mul_sum]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  by_cases ha : Fits K a
  · by_cases hb : Fits K b
    · let c : Vec (2*K) d := fun j => ⟨(a j).val+(b j).val,by
        have := ha j
        have := hb j
        omega⟩
      have hc : exponent K c = exponent K a + exponent K b := by
        simp only [exponent,c,Nat.add_mul,sum_add_distrib]
      rw [Fintype.sum_eq_single c]
      · rw [if_pos (by intro j; rfl),hc,pow_add]
        ring
      · intro t ht
        rw [if_neg (fun h => ht (funext fun j => Fin.ext (h j).symm)),zero_mul]
    · simp [source,hb]
  · simp [source,ha]

end XYSort.Fast

namespace XYSort
variable {n : ℕ} (P : Program) (X Y : Fin n → ℝ)

theorem radix_pos (m : ℕ) : 0 < radix P m := by
  unfold radix
  positivity

end XYSort

namespace XYSort
variable {n : ℕ} (P : Program) (X Y : Fin n → ℝ)

noncomputable def runFrom (s : State) (tape : ℕ → Fin (radix P n)) : ℕ → State
  | 0 => s
  | t+1 => step P X Y (runFrom s tape t) (tape t)

theorem runFrom_add (s : State) (tape : ℕ → Fin (radix P n)) (a b : ℕ) :
    runFrom P X Y s tape (a+b) =
    runFrom P X Y (runFrom P X Y s tape a) (fun i => tape (a+i)) b := by
  induction b with
  | zero => rfl
  | succ b ih => rw [← Nat.add_assoc,runFrom,ih,runFrom]

theorem runFrom_one (s : State) (tape : ℕ → Fin (radix P n)) :
    runFrom P X Y s tape 1 = step P X Y s (tape 0) := rfl

end XYSort

namespace XYSort.RAM

/-- Registers and memory, with the program counter supplied by compilation. -/
structure Data where
  reg : ℕ → ℕ
  mem : ℕ → ℕ

def Data.atPC (s : Data) (pc : ℕ) : State := ⟨pc,s.reg,s.mem⟩

def Data.write (s : Data) (B d v : ℕ) : Data :=
  ⟨fun i => if i = d then v % B else s.reg i, s.mem⟩

def Data.store (s : Data) (a x : ℕ) : Data :=
  ⟨s.reg,fun i => if i = s.reg a then s.reg x else s.mem i⟩

inductive Prim where
  | const (dst value : ℕ)
  | bin (dst : ℕ) (op : Op) (x y : ℕ)
  | load (dst addr : ℕ)
  | store (addr src : ℕ)
  | random (dst : ℕ)
  | query (dst : ℕ) (lhs rhs : List (Bool × ℕ))

def Prim.instr : Prim → Instr
  | .const d v => .const d v
  | .bin d op x y => .bin d op x y
  | .load d a => .load d a
  | .store a x => .store a x
  | .random d => .random d
  | .query d l r => .query d l r

noncomputable def Prim.eval {n : ℕ} (p : Prim) (P : Program) (X Y : Fin n → ℝ)
    (s : Data) (coin : Fin (radix P n)) : Data :=
  let B := radix P n
  match p with
  | .const d v => s.write B d v
  | .bin d op x y => s.write B d (op.eval B (s.reg x) (s.reg y))
  | .load d a => s.write B d (s.mem (s.reg a))
  | .store a x => s.store a x
  | .random d => s.write B d coin.val
  | .query d l r =>
    let a := readSum X Y (s.atPC 0) l
    let b := readSum X Y (s.atPC 0) r
    s.write B d (if a < b then 0 else if a = b then 1 else 2)

inductive Cmd where
  | skip
  | prim (p : Prim)
  | seq (first second : Cmd)
  | ifLE (x y : ℕ) (yes no : Cmd)
  | whileLE (x y : ℕ) (body : Cmd)

namespace Cmd

abbrev const (d v : ℕ) : Cmd := .prim (.const d v)
abbrev bin (d : ℕ) (op : Op) (x y : ℕ) : Cmd := .prim (.bin d op x y)

def size : Cmd → ℕ
  | .skip => 0
  | .prim _ => 1
  | .seq a b => a.size + b.size
  | .ifLE _ _ yes no => 1 + no.size + 1 + yes.size
  | .whileLE _ _ body => 2 + body.size + 1

/-- All jump targets are computed relative to the segment's base address.
An unconditional jump compares register zero with itself, preserving its value. -/
def code : Cmd → ℕ → List Instr
  | .skip, _ => []
  | .prim p, _ => [p.instr]
  | .seq a b, pc => a.code pc ++ b.code (pc + a.size)
  | .ifLE x y yes no, pc =>
    let target := pc + 1 + no.size + 1
    .branchLE x y target ::
      (no.code (pc+1) ++ (.branchLE 0 0 (target + yes.size) :: yes.code target))
  | .whileLE x y body, pc =>
    .branchLE x y (pc+2) :: .branchLE 0 0 (pc+2+body.size+1) ::
      (body.code (pc+2) ++ [.branchLE 0 0 pc])

@[simp] theorem length_code (c : Cmd) (pc : ℕ) : (c.code pc).length = c.size := by
  induction c generalizing pc with
  | skip => rfl
  | prim => rfl
  | seq a b ih jh => simp [code,size,ih,jh]
  | ifLE x y yes no ih jh => simp [code,size,ih,jh]; omega
  | whileLE x y body ih => simp [code,size,ih]; omega

/-- The machine reads a halt instruction when the counter reaches the end. -/
def program (c : Cmd) (factor : ℕ) : Program := ⟨factor,c.code 0⟩
end Cmd

def dropTape {α : Type} (tape : ℕ → α) (t : ℕ) : ℕ → α := fun i => tape (t+i)

/-- Exact timed big-step semantics. The two tests used to exit a loop are
a conditional branch and an unconditional jump. -/
inductive Exec {n : ℕ} (P : Program) (X Y : Fin n → ℝ) :
    (ℕ → Fin (radix P n)) → Cmd → Data → ℕ → Data → Prop where
  | skip {tape s} : Exec P X Y tape .skip s 0 s
  | prim {tape s} (p : Prim) :
      Exec P X Y tape (.prim p) s 1 (p.eval P X Y s (tape 0))
  | seq {tape a b s m z t u} :
      Exec P X Y tape a s t m →
      Exec P X Y (dropTape tape t) b m u z →
      Exec P X Y tape (.seq a b) s (t+u) z
  | ifTrue {tape x y yes no s z t} :
      s.reg x ≤ s.reg y →
      Exec P X Y (dropTape tape 1) yes s t z →
      Exec P X Y tape (.ifLE x y yes no) s (1+t) z
  | ifFalse {tape x y yes no s z t} :
      ¬ s.reg x ≤ s.reg y →
      Exec P X Y (dropTape tape 1) no s t z →
      Exec P X Y tape (.ifLE x y yes no) s (1+t+1) z
  | whileFalse {tape x y s body} :
      ¬ s.reg x ≤ s.reg y →
      Exec P X Y tape (.whileLE x y body) s 2 s
  | whileTrue {tape x y body s m z t u} :
      s.reg x ≤ s.reg y →
      Exec P X Y (dropTape tape 1) body s t m →
      Exec P X Y (dropTape tape (1+t+1)) (.whileLE x y body) m u z →
      Exec P X Y tape (.whileLE x y body) s (1+t+1+u) z

/-- A code segment occupying exactly the indicated addresses in P. -/
def Segment (P : Program) (pc : ℕ) (L : List Instr) : Prop :=
  ∀ i op, L[i]? = some op → P.code[pc+i]? = some op

variable {P : Program} {pc n t u x y label : ℕ} {X Y : Fin n → ℝ}
  {tape : ℕ → Fin (radix P n)} {s m z : Data} {c : Cmd}

namespace Segment

theorem whole (P : Program) : Segment P 0 P.code := by
  intro i op hi
  rwa [zero_add]

theorem cons {op : Instr} {L : List Instr} (h : Segment P pc (op :: L)) :
    P.code[pc]? = some op ∧ Segment P (pc+1) L := by
  refine ⟨h 0 op rfl,?_⟩
  intro i a hi
  rw [Nat.add_assoc, Nat.add_comm 1]
  exact h (i+1) a hi

theorem append {A B : List Instr} (h : Segment P pc (A ++ B)) :
    Segment P pc A ∧ Segment P (pc+A.length) B := by
  constructor
  · intro i op hi
    have lt : i < A.length := by
      by_contra! he
      rw [List.getElem?_eq_none he] at hi
      contradiction
    exact h _ _ ((List.getElem?_append_left lt).trans hi)
  · intro i op hi
    rw [Nat.add_assoc]
    apply h
    rw [List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left,hi]

theorem append_code {B : List Instr} (h : Segment P pc (c.code pc ++ B)) :
    Segment P pc (c.code pc) ∧ Segment P (pc+c.size) B := by
  simpa only [Cmd.length_code] using h.append

end Segment

theorem instruction_at {op : Instr} (h : P.code[pc]? = some op) (s : Data) :
    instruction P (s.atPC pc) = op := by
  simp [instruction, Data.atPC, h]

theorem step_prim {p : Prim} (h : P.code[pc]? = some p.instr)
    (coin : Fin (radix P n)) :
    step P X Y (s.atPC pc) coin = (p.eval P X Y s coin).atPC (pc+1) := by
  unfold step
  rw [instruction_at h]
  cases p <;> rfl

theorem step_le (h : P.code[pc]? = some (.branchLE x y label))
    (hle : s.reg x ≤ s.reg y) (coin : Fin (radix P n)) :
    step P X Y (s.atPC pc) coin = s.atPC label := by
  unfold step
  rw [instruction_at h]
  simp [Data.atPC,hle]

theorem step_gt (h : P.code[pc]? = some (.branchLE x y label))
    (hgt : ¬ s.reg x ≤ s.reg y) (coin : Fin (radix P n)) :
    step P X Y (s.atPC pc) coin = s.atPC (pc+1) := by
  unfold step
  rw [instruction_at h]
  simp [Data.atPC,hgt]

theorem step_jump (h : P.code[pc]? = some (.branchLE 0 0 label))
    (coin : Fin (radix P n)) : step P X Y (s.atPC pc) coin = s.atPC label :=
  step_le h le_rfl coin

theorem runFrom_split (P : Program) (X Y : Fin n → ℝ) (u : State)
    (tape : ℕ → Fin (radix P n)) (a b : ℕ) :
    runFrom P X Y u tape (a+b) =
      runFrom P X Y (runFrom P X Y u tape a) (dropTape tape a) b :=
  runFrom_add P X Y u tape a b

/-- Compiled commands work in any surrounding code, with exactly the
same state changes, tape positions and elapsed time as the derivation. -/
theorem Exec.runFrom_eq (h : Exec P X Y tape c s t z) (seg : Segment P pc (c.code pc)) :
    runFrom P X Y (s.atPC pc) tape t = z.atPC (pc+c.size) := by
  induction h generalizing pc with
  | skip => rfl
  | prim p =>
    rw [Cmd.code] at seg
    exact step_prim seg.cons.1 _
  | seq ha hb iha ihb =>
    rw [Cmd.code] at seg
    obtain ⟨sa,sb⟩ := seg.append_code
    rw [runFrom_split,iha sa,ihb sb,Cmd.size,Nat.add_assoc]
  | @ifTrue tape x y yes no s z t hle hyes ih =>
    rw [Cmd.code] at seg
    obtain ⟨test,rest⟩ := seg.cons
    have syes := rest.append_code.2.cons.2
    rw [runFrom_split,runFrom_one,step_le test hle,ih syes,Cmd.size]
    simp only [Nat.add_assoc]
  | @ifFalse tape x y yes no s z t hgt hno ih =>
    rw [Cmd.code] at seg
    obtain ⟨test,rest⟩ := seg.cons
    obtain ⟨sno,tail⟩ := rest.append_code
    rw [runFrom,runFrom_split,runFrom_one,step_gt test hgt,ih sno,
      step_jump tail.cons.1,Cmd.size]
    simp only [Nat.add_assoc]
  | whileFalse hgt =>
    rw [Cmd.code] at seg
    obtain ⟨test,rest⟩ := seg.cons
    rw [show 2 = 1+1 by rfl,runFrom,runFrom_one,step_gt test hgt,
      step_jump rest.cons.1,Cmd.size]
    simp only [Nat.add_assoc]
  | @whileTrue tape x y body s m z t u hle hbody hloop ihbody ihloop =>
    have full := seg
    rw [Cmd.code] at seg
    obtain ⟨test,rest⟩ := seg.cons
    obtain ⟨inside,tail⟩ := rest.cons.2.append_code
    rw [runFrom_split,runFrom,runFrom_split,runFrom_one,step_le test hle,ihbody inside,
      step_jump tail.cons.1,ihloop full]

theorem Cmd.halted_end (c : Cmd) (factor : ℕ) (s : Data) :
    halted (c.program factor) (s.atPC c.size) = true := by
  have h : (c.program factor).code.length ≤ c.size := by simp [program]
  simp [halted,instruction,Data.atPC,List.getElem?_eq_none h]

end XYSort.RAM

namespace XYSort.RAM
variable {n : ℕ} (P : Program) (X Y : Fin n → ℝ)

def straight : List Prim → Cmd
  | [] => .skip
  | p :: ps => .seq (.prim p) (straight ps)

noncomputable def calculate (tape : ℕ → Fin (radix P n)) (s : Data) : List Prim → Data
  | [] => s
  | p :: ps => calculate (dropTape tape 1) (p.eval P X Y s (tape 0)) ps

theorem straight_exec (ps : List Prim) (tape : ℕ → Fin (radix P n)) (s : Data) :
    Exec P X Y tape (straight ps) s ps.length (calculate P X Y tape s ps) := by
  induction ps generalizing s tape with
  | nil => exact .skip
  | cons p ps ih =>
    rw [List.length_cons,Nat.add_comm]
    exact .seq (.prim p) (ih _ _)

end XYSort.RAM

namespace XYSort.RAM.Count

def descend (src : ℕ) (body : Cmd) : Cmd :=
  .seq (.bin 2 .add src 9) (.whileLE 1 2 (.seq (.bin 2 .sub 2 1) body))

/-- Invariant I describes memory after processing all indices at least i.
Registers 0, 1, 9 and the parameter registers from 22 on are protected. -/
theorem exec_descend {n : ℕ} (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data) (src m : ℕ) (body : Cmd) (cost : ℕ)
    (I : ℕ → (ℕ → ℕ) → Prop)
    (one : s.reg 1 = 1) (zero : s.reg 9 = 0)
    (start : s.reg src = m) (fit : m < radix P n) (init : I m s.mem)
    (step : ∀ i < m, ∀ (a : Data) (w : ℕ → Fin (radix P n)),
      a.reg 2 = i → (∀ j, j < 2 ∨ j = 9 ∨ 21 < j → a.reg j = s.reg j) → I (i+1) a.mem →
      ∃ b, Exec P X Y w body a cost b ∧ b.reg 2 = i ∧
        (∀ j, j < 2 ∨ j = 9 ∨ 21 < j → b.reg j = a.reg j) ∧ I i b.mem) :
    ∃ z, Exec P X Y tape (descend src body) s ((cost+3)*m+3) z ∧
      (∀ j, j < 2 ∨ j = 9 ∨ 21 < j → z.reg j = s.reg j) ∧ I 0 z.mem := by
  let loop := Cmd.whileLE 1 2 (.seq (.bin 2 .sub 2 1) body)
  have go (i : ℕ) (hi : i ≤ m) (a : Data) (w : ℕ → Fin (radix P n))
      (atI : a.reg 2 = i) (keep : ∀ j, j < 2 ∨ j = 9 ∨ 21 < j → a.reg j = s.reg j)
      (inv : I i a.mem) :
      ∃ z, Exec P X Y w loop a ((cost+3)*i+2) z ∧
        (∀ j, j < 2 ∨ j = 9 ∨ 21 < j → z.reg j = s.reg j) ∧ I 0 z.mem := by
    have one' := (keep 1 (by decide)).trans one
    induction i generalizing a w with
    | zero => exact ⟨a,.whileFalse (by omega),keep,inv⟩
    | succ i ih =>
      let b := a.write (radix P n) 2 (a.reg 2 + radix P n - a.reg 1)
      have dec : Exec P X Y (dropTape w 1) (.bin 2 .sub 2 1) a 1 b := .prim _
      have bi : b.reg 2 = i := by
        change (a.reg 2 + radix P n - a.reg 1) % radix P n = _
        rw [show a.reg 2 + radix P n - a.reg 1 = radix P n + i by omega,
          Nat.add_mod_left,Nat.mod_eq_of_lt (by omega)]
      have bk (j) (hj : j < 2 ∨ j = 9 ∨ 21 < j) : b.reg j = s.reg j :=
        (show b.reg j = a.reg j from if_neg (by omega)).trans (keep j hj)
      obtain ⟨c,run,ci,ck,cinv⟩ := step i hi b (dropTape (dropTape w 1) 1) bi bk inv
      have cs (j) (hj : j < 2 ∨ j = 9 ∨ 21 < j) : c.reg j = s.reg j :=
        (ck j hj).trans (bk j hj)
      obtain ⟨z,rest,zk,zinv⟩ := ih (by omega) c (dropTape w (1+(1+cost)+1))
        ci cs cinv ((cs 1 (by decide)).trans one)
      refine ⟨z,?_,zk,zinv⟩
      rw [show (cost+3)*(i+1)+2 = 1+(1+cost)+1+((cost+3)*i+2) by rw [Nat.mul_succ]; omega]
      exact .whileTrue (by omega) (.seq dec run) rest
  let a := s.write (radix P n) 2 (s.reg src + s.reg 9)
  have first : Exec P X Y tape (.bin 2 .add src 9) s 1 a := .prim _
  have ai : a.reg 2 = m := by simp [a,Data.write,start,zero,Nat.mod_eq_of_lt fit]
  obtain ⟨z,hz,post⟩ := go m le_rfl a (dropTape tape 1) ai
    (fun _ _ => if_neg (by omega)) init
  rw [show (cost+3)*m+3 = 1+((cost+3)*m+2) by omega]
  exact ⟨z,.seq first hz,post⟩

end XYSort.RAM.Count

namespace XYSort.RAM
open Finset

/-- The current register is the address of this iteration. The supplied
body preserves it, the last address and a register holding one. -/
def rangeLoop (cur last one : ℕ) (body : Cmd) : Cmd :=
  .whileLE cur last (.seq body (.bin cur .add cur one))

/-- Prefix cost, counting the guard, increment and jump in each iteration.
The final unsuccessful guard and exit jump add two further instructions. -/
def rangeCost (bodyCost : ℕ → ℕ) (m : ℕ) : ℕ :=
  (∑ i ∈ range m, bodyCost i) + 3*m

theorem rangeCost_succ (c : ℕ → ℕ) (i : ℕ) :
    rangeCost c (i+1) = rangeCost c i + c i + 3 := by
  unfold rangeCost
  rw [sum_range_succ]
  omega

theorem rangeCost_const (c m : ℕ) : rangeCost (fun _ => c) m = (c+3)*m := by
  simp [rangeCost]
  ring

variable {n cur last one base m : ℕ}
  (P : Program) (X Y : Fin n → ℝ)

/-- A loop invariant may include arbitrary conditions on registers and
memory. Body runtimes can vary with data and tape, with per-index bounds. -/
theorem exec_range_bounds (tape : ℕ → Fin (radix P n)) (s : Data)
    (body : Cmd) (I : ℕ → Data → Prop) (lo hi : ℕ → ℕ)
    (diff : cur ≠ last) (diff' : cur ≠ one)
    (pos : 0 < base+m) (space : base+m < radix P n)
    (start : s.reg cur = base) (stop : s.reg last = base+m-1) (unit : s.reg one = 1)
    (init : I 0 s)
    (body_ok : ∀ i < m, ∀ (a : Data) (w : ℕ → Fin (radix P n)),
      a.reg cur = base+i → a.reg last = base+m-1 → a.reg one = 1 → I i a →
      ∃ t b, Exec P X Y w body a t b ∧ lo i ≤ t ∧ t ≤ hi i ∧
        b.reg cur = base+i ∧ b.reg last = base+m-1 ∧ b.reg one = 1 ∧
        I (i+1) (b.write (radix P n) cur (base+i+1))) :
    ∃ t z, Exec P X Y tape (rangeLoop cur last one body) s t z ∧
      rangeCost lo m + 2 ≤ t ∧ t ≤ rangeCost hi m + 2 ∧
      z.reg cur = base+m ∧ z.reg last = base+m-1 ∧ z.reg one = 1 ∧ I m z := by
  have go (remaining i : ℕ) (he : i+remaining = m)
      (a : Data) (w : ℕ → Fin (radix P n))
      (hc : a.reg cur = base+i) (hl : a.reg last = base+m-1)
      (ho : a.reg one = 1) (inv : I i a) :
      ∃ t z, Exec P X Y w (rangeLoop cur last one body) a t z ∧
        rangeCost lo m + 2 ≤ rangeCost lo i + t ∧
        rangeCost hi i + t ≤ rangeCost hi m + 2 ∧
        z.reg cur = base+m ∧ z.reg last = base+m-1 ∧ z.reg one = 1 ∧ I m z := by
    induction remaining generalizing i a w with
    | zero =>
      rw [Nat.add_zero] at he
      subst i
      exact ⟨2,a,.whileFalse (by omega),le_rfl,le_rfl,hc,hl,ho,inv⟩
    | succ remaining ih =>
      obtain ⟨t,b,hb,low,high,bc,bl,bo,bI⟩ :=
        body_ok i (by omega) a (dropTape w 1) hc hl ho inv
      let d := b.write (radix P n) cur (base+i+1)
      have hinc : base+i+1 < radix P n := by omega
      have dc : d.reg cur = base+(i+1) := by
        rw [← Nat.add_assoc]
        simp [d,Data.write,Nat.mod_eq_of_lt hinc]
      have dl : d.reg last = base+m-1 := by simp [d,Data.write,diff.symm,bl]
      have do' : d.reg one = 1 := by simp [d,Data.write,diff'.symm,bo]
      have bodyExec : Exec P X Y (dropTape w 1) (.seq body (.bin cur .add cur one)) a (t+1) d := by
        apply Exec.seq hb
        change Exec _ _ _ _ _ _ _ (b.write _ _ _)
        rw [show base+i+1 = b.reg cur + b.reg one by rw [bc,bo]]
        exact .prim (.bin cur .add cur one)
      obtain ⟨u,z,hz,hlo,hhi,post⟩ := ih (i+1) (by omega) d
        (dropTape w (1+(t+1)+1)) dc dl do' bI
      rw [rangeCost_succ] at hlo hhi
      exact ⟨_,z,.whileTrue (by omega) bodyExec hz,by omega,by omega,post⟩
  simpa [rangeCost] using go m 0 (by omega) s tape start stop unit init

/-- Constant-cost loop body, with exact total running time. -/
theorem exec_range (tape : ℕ → Fin (radix P n)) (s : Data)
    (body : Cmd) (I : ℕ → Data → Prop) (cost : ℕ)
    (diff : cur ≠ last) (diff' : cur ≠ one)
    (pos : 0 < base+m) (space : base+m < radix P n)
    (start : s.reg cur = base) (stop : s.reg last = base+m-1) (unit : s.reg one = 1)
    (init : I 0 s)
    (body_ok : ∀ i < m, ∀ (a : Data) (w : ℕ → Fin (radix P n)),
      a.reg cur = base+i → a.reg last = base+m-1 → a.reg one = 1 → I i a →
      ∃ b, Exec P X Y w body a cost b ∧
        b.reg cur = base+i ∧ b.reg last = base+m-1 ∧ b.reg one = 1 ∧
        I (i+1) (b.write (radix P n) cur (base+i+1))) :
    ∃ z, Exec P X Y tape (rangeLoop cur last one body) s ((cost+3)*m+2) z ∧
      z.reg cur = base+m ∧ z.reg last = base+m-1 ∧ z.reg one = 1 ∧ I m z := by
  have step (i) (h : i < m) (a : Data) (w : ℕ → Fin (radix P n))
      (hc : a.reg cur = base+i) (hl : a.reg last = base+m-1)
      (ho : a.reg one = 1) (inv : I i a) := body_ok i h a w hc hl ho inv
  obtain ⟨t,z,hz,hlo,hhi,post⟩ := exec_range_bounds P X Y tape s body I
    (fun _ => cost) (fun _ => cost) diff diff' pos space start stop unit init (by
      intro i h a w hc hl ho inv
      obtain ⟨b,hb,rest⟩ := step i h a w hc hl ho inv
      exact ⟨_,b,hb,le_rfl,le_rfl,rest⟩)
  rw [rangeCost_const] at hlo hhi
  exact ⟨z,le_antisymm hhi hlo ▸ hz,post⟩

end XYSort.RAM

namespace XYSort.RAM.MS
variable {n : ℕ}

def Frame (s z : Data) (u l : ℕ) : Prop :=
  ∀ i, i < u ∨ u+l ≤ i → z.mem i = s.mem i

def Apart (u l v k : ℕ) := u+l ≤ v ∨ v+k ≤ u

def Stable (s z : Data) (m : ℕ) : Prop :=
  ∀ j, j < 2 ∨ j = 9 ∨ m < j → z.reg j = s.reg j

def Base (n : ℕ) (s : Data) : Prop :=
  s.reg 0 = n ∧ s.reg 1 = 1 ∧ s.reg 9 = 0

end XYSort.RAM.MS

namespace XYSort.RAM.FM
open XYSort.Fast MS

scoped instance nonzero (P : Program) (n : ℕ) : NeZero (radix P n) :=
  ⟨(radix_pos P n).ne'⟩

def At {R d : ℕ} (P : Program) (n : ℕ) (s : Data) (a : ℕ)
    (x : Vec R d → ZMod (radix P n)) :=
  ∀ i, s.mem (a+address i) = (x i).val

def Table {R : ℕ} (P : Program) (n : ℕ) (s : Data) (c : ℕ) (M : Mat R (ZMod (radix P n))) :=
  ∀ i j, s.mem (c+i.val*R+j.val) = (M i j).val

theorem addr_eq {R d i : ℕ} (hi : i < R^d) :
    address (finFunctionFinEquiv.symm (⟨i,hi⟩ : Fin (R^d))) = i := by
  unfold address
  rw [Equiv.apply_symm_apply]

theorem addr_inj {R d : ℕ} {i j : Vec R d} (h : address i = address j) : i=j :=
  finFunctionFinEquiv.injective (Fin.ext h)

theorem At.move {P : Program} {n R d a b m : ℕ} {s z : Data}
    {x : Vec R d → ZMod (radix P n)} (h : At P n s a x) (fr : Frame s z b m)
    (apart : Apart a (R^d) b m) : At P n z a x := by
  intro i
  have := address_lt i
  unfold Apart at apart
  rw [fr _ (by omega),h]

theorem Table.move {P : Program} {n R a b m : ℕ} {s z : Data}
    {M : Mat R (ZMod (radix P n))} (h : Table P n s a M) (fr : Frame s z b m)
    (apart : Apart a (R*R) b m) : Table P n z a M := by
  intro i j
  have hi := Nat.mul_le_mul_right R (show i.val+1≤R from i.isLt)
  rw [Nat.succ_mul] at hi
  have := j.isLt
  unfold Apart at apart
  rw [fr _ (by omega),h]

theorem base_keep {s z : Data} {n k : ℕ} (h : Base n s) (f : Stable s z k) : Base n z :=
  ⟨(f 0 (by omega)).trans h.1,(f 1 (by omega)).trans h.2.1,(f 9 (by omega)).trans h.2.2⟩

end XYSort.RAM.FM

namespace XYSort.RAM.FM
open XYSort.Fast MS Finset
variable {n R d a c : ℕ} (P : Program) (X Y : Fin n → ℝ)
  (tape : ℕ → Fin (radix P n)) (s : Data)

def dotCode : List Prim := [
  .bin 11 .mul 8 27, .bin 12 .add 5 11, .load 13 12,
  .bin 14 .add 6 8, .load 15 14, .bin 16 .mul 15 13, .bin 7 .add 7 16]

def dotCmd := rangeLoop 8 10 1 (straight dotCode)

def dot {m : ℕ} (x y : Fin R → ZMod m) (u : ℕ) :=
  ∑ t : Fin R, if t.val < u then y t * x t else 0

theorem dot_succ {m : ℕ} (x y : Fin R → ZMod m) (u : Fin R) :
    dot x y (u.val+1) = dot x y u.val + y u * x u := by
  have split (t : Fin R) : (if t.val < u.val+1 then y t*x t else 0) =
      (if t.val < u.val then y t*x t else 0) + (if t=u then y t*x t else 0) := by
    by_cases h : t=u
    · subst t; simp
    · have ne : t.val ≠ u.val := fun e => h (Fin.ext e)
      simp [h,show t.val < u.val+1 ↔ t.val < u.val by omega]
  unfold dot
  simp_rw [split,sum_add_distrib]
  simp

def Hold (s z : Data) :=
  z.mem=s.mem ∧ ∀ j, j<7 ∨ j=9 ∨ j=10 ∨ 16<j → z.reg j=s.reg j

set_option maxHeartbeats 800000 in
theorem dot_correct {e : ℕ} (x y : Fin R → ZMod (radix P n))
    (hR : 0<R) (size : R<radix P n)
    (rr : s.reg 8=0) (rs : s.reg 10=R-1) (ru : s.reg 1=1) (rz : s.reg 7=0)
    (ra : s.reg 5=a) (rc : s.reg 6=c) (re : s.reg 27=e)
    (ha : ∀ t : Fin R, a+t.val*e < radix P n) (hc : c+R < radix P n)
    (hx : ∀ t : Fin R, s.mem (a+t.val*e)=(x t).val)
    (hy : ∀ t : Fin R, s.mem (c+t.val)=(y t).val) :
    ∃ z, Exec P X Y tape dotCmd s (10*R+2) z ∧ Hold s z ∧
      z.reg 7=(∑ t, y t*x t).val := by
  let I (u : ℕ) (v : Data) := Hold s v ∧ v.reg 7=(dot x y u).val
  have init : I 0 s := ⟨⟨rfl,fun _ _ => rfl⟩,by simp [dot,rz]⟩
  have step (u : ℕ) (hu : u<R) (v : Data) (w : ℕ → Fin (radix P n))
      (start : v.reg 8=0+u) (stop : v.reg 10=0+R-1) (one : v.reg 1=1) (inv : I u v) :
      ∃ z, Exec P X Y w (straight dotCode) v 7 z ∧ z.reg 8=0+u ∧
        z.reg 10=0+R-1 ∧ z.reg 1=1 ∧ I (u+1) (z.write (radix P n) 8 (0+u+1)) := by
    let t : Fin R := ⟨u,hu⟩
    obtain ⟨⟨mem,stay⟩,sum⟩ := inv
    let z := calculate P X Y w v dotCode
    have keep (j : ℕ) (hj : j<7 ∨ 7<j ∧ j<11 ∨ 16<j) : z.reg j=v.reg j := by
      simp only [z,calculate,dotCode,Prim.eval,Data.write,show j ≠ 7 by omega,
        show j ≠ 11 by omega,show j ≠ 12 by omega,show j ≠ 13 by omega,
        show j ≠ 14 by omega,show j ≠ 15 by omega,show j ≠ 16 by omega,if_false]
    refine ⟨z,straight_exec P X Y dotCode w v,(keep 8 (by decide)).trans start,
      (keep 10 (by decide)).trans stop,(keep 1 (by decide)).trans one,⟨mem,?_⟩,?_⟩
    · intro j hj
      exact (show (z.write _ 8 _).reg j = z.reg j from if_neg (by omega)).trans
        ((keep j (by omega)).trans (stay j hj))
    have sa : a+u*e < radix P n := ha t
    have se : u*e < radix P n := by omega
    have sc : c+u < radix P n := by omega
    have xm : s.mem (a+u*e)=(x t).val := hx t
    have ym : s.mem (c+u)=(y t).val := hy t
    have out : (dot x y (u+1)).val = ((dot x y u).val + ((y t).val * (x t).val % radix P n)) % radix P n :=
      (congrArg ZMod.val (dot_succ x y t)).trans (by rw [ZMod.val_add,ZMod.val_mul])
    simp (config := {decide:=true}) only [z,calculate,dotCode,Prim.eval,Data.write,Op.eval,
      if_false,if_true,start,zero_add,sum,stay 5 (by decide),stay 6 (by decide),
      stay 27 (by decide),ra,rc,re,mem,Nat.mod_eq_of_lt se,Nat.mod_eq_of_lt sa,
      Nat.mod_eq_of_lt sc,xm,ym,Nat.mod_eq_of_lt (x t).val_lt,Nat.mod_eq_of_lt (y t).val_lt,out]
  obtain ⟨z,run,_,_,_,keep,out⟩ := exec_range (cur:=8) (last:=10) (one:=1) (base:=0) (m:=R)
    P X Y tape s (straight dotCode) I 7 (by decide) (by decide) (by omega) (by omega)
      rr (by omega) ru init step
  refine ⟨z,run,keep,?_⟩
  simpa [dot, Fin.isLt] using out

end XYSort.RAM.FM

namespace XYSort.RAM.FM
open XYSort.Fast MS Finset
variable {n R d a c : ℕ} (P : Program) (X Y : Fin n → ℝ)
  (tape : ℕ → Fin (radix P n)) (s : Data)

def prepareDot : List Prim := [
  .bin 3 .div 2 27,.bin 3 .rem 3 25,.bin 4 .mul 3 27,.bin 5 .sub 2 4,
  .bin 5 .add 22 5,.bin 6 .mul 3 25,.bin 6 .add 26 6,.const 7 0,.const 8 0,
  .bin 10 .sub 25 1]

def cell := Cmd.seq (straight prepareDot) dotCmd

set_option maxHeartbeats 800000 in
theorem cell_correct (i : Vec R d) (j : Fin d)
    {x : Vec R d → ZMod (radix P n)} {M : Mat R (ZMod (radix P n))}
    (base : Base n s) (ri : s.reg 2=address i)
    (ra : s.reg 22=a) (rr : s.reg 25=R) (rc : s.reg 26=c)
    (re : s.reg 27=R^j.val)
    (ha : a+R^d < radix P n) (hc : c+R*R < radix P n)
    (hx : At P n s a x) (hM : Table P n s c M) :
    ∃ z, Exec P X Y tape cell s (10+(10*R+2)) z ∧
      z.reg 2 = address i ∧ Stable s z 21 ∧ z.mem=s.mem ∧
      z.reg 7=(plate M j x i).val := by
  let v := calculate P X Y tape s prepareDot
  let A := a+(address i-(i j).val*R^j.val)
  let C := c+(i j).val*R
  have eq (t : Fin R) : A+t.val*R^j.val=a+address (Function.update i j t) := by
    rw [address_update,address_digit,← Nat.add_assoc]
  have off (t : Fin R) : A+t.val*R^j.val<radix P n := by
    rw [eq]; have := address_lt (Function.update i j t); omega
  have le := Nat.mul_le_mul_right (R^j.val) (Nat.mod_le (address i/R^j.val) R)
  rw [address_digit] at le
  have digit := le.trans (Nat.div_mul_le_self ..)
  have ai := address_lt i
  have di := Nat.div_le_self (address i) (R^j.val)
  have row := Nat.mul_le_mul_right R (show (i j).val+1≤R from (i j).isLt)
  rw [Nat.succ_mul] at row
  have hR := (i j).isLt
  have cc : C+R < radix P n := by unfold C; omega
  have keep (k : ℕ) (hk : k<3 ∨ k=9 ∨ 10<k) : v.reg k=s.reg k := by
    simp only [v,calculate,prepareDot,Prim.eval,Data.write,show k ≠ 3 by omega,
      show k ≠ 4 by omega,show k ≠ 5 by omega,show k ≠ 6 by omega,show k ≠ 7 by omega,
      show k ≠ 8 by omega,show k ≠ 10 by omega,if_false]
  have setup : v.reg 10=R-1 ∧ v.reg 5=A ∧ v.reg 6=C := by
    have part := off (i j)
    have mA : A < radix P n := by omega
    have mC : C < radix P n := by omega
    unfold A at mA
    unfold C at mC
    simp (config := {decide:=true}) only [v,calculate,prepareDot,Prim.eval,Data.write,Op.eval,
      if_false,if_true,ri,rr,re,rc,ra,base.2.1,A,C,
      Nat.mod_eq_of_lt (show address i / R^j.val < radix P n by omega),address_digit,
      Nat.mod_eq_of_lt (show (i j).val < radix P n by omega),
      Nat.mod_eq_of_lt (show (i j).val*R^j.val < radix P n by omega),
      Nat.mod_eq_of_lt (show (i j).val*R < radix P n by omega),
      show address i + radix P n - (i j).val*R^j.val =
        address i - (i j).val*R^j.val + radix P n by omega,
      show R + radix P n - 1 = R-1+radix P n by omega,Nat.add_mod_right,
      Nat.mod_eq_of_lt (show R-1 < radix P n by omega),
      Nat.mod_eq_of_lt (show address i-(i j).val*R^j.val < radix P n by omega),
      Nat.mod_eq_of_lt mA,Nat.mod_eq_of_lt mC,and_self]
  obtain ⟨z,run,⟨mem,k⟩,sum⟩ := dot_correct P X Y (dropTape tape 10) v
    (fun t => x (Function.update i j t)) (M (i j)) (by omega) (by omega)
    (by change 0%radix P n=0; simp) setup.1 base.2.1 (by change 0%radix P n=0; simp)
    setup.2.1 setup.2.2 re off cc
    (fun t => by rw [eq]; exact hx _) (fun t => hM _ _)
  refine ⟨z,.seq (straight_exec P X Y prepareDot tape s) run,
    (k 2 (by decide)).trans ri,?_,mem,sum⟩
  intro l hl
  exact (k l (by omega)).trans (keep l (by omega))

end XYSort.RAM.FM

namespace XYSort.RAM.FM
open XYSort.Fast MS _root_.XYSort.RAM.Count
variable {n R d a b c : ℕ} (P : Program) (X Y : Fin n → ℝ)
  (tape : ℕ → Fin (radix P n)) (s : Data)

def send (dst : ℕ) : List Prim := [.bin 17 .add dst 2,.store 17 7]
def pass (dst : ℕ) (f : Cmd) := descend 24 (.seq f (straight (send dst)))
def copy : List Prim := [.bin 3 .add 23 2,.load 7 3]
def layer := Cmd.seq (pass 23 cell) (pass 22 (straight copy))

theorem pass_correct (f : Cmd) (cost dst : ℕ)
    (y : Vec R d → ZMod (radix P n))
    (base : Base n s) (reg : 21<dst) (rb : s.reg dst=b) (rl : s.reg 24=R^d)
    (hb : b+R^d < radix P n)
    (compute : ∀ (i : Vec R d) (v : Data) (w : ℕ → Fin (radix P n)),
      v.reg 2=address i → Stable s v 21 → Frame s v b (R^d) →
      ∃ z, Exec P X Y w f v cost z ∧ z.reg 2 = address i ∧ Stable v z 21 ∧
        z.mem=v.mem ∧ z.reg 7=(y i).val) :
    ∃ z, Exec P X Y tape (pass dst f) s ((cost+2+3)*R^d+3) z ∧
      Stable s z 21 ∧ Frame s z b (R^d) ∧ At P n z b y := by
  let I (i : ℕ) (mem : ℕ → ℕ) :=
    (∀ j, j < b+i ∨ b+R^d ≤ j → mem j = s.mem j) ∧
    (∀ l, i ≤ address l → mem (b+address l) = (y l).val)
  have init : I (R^d) s.mem :=
    ⟨fun _ _ => rfl,fun l hl => False.elim ((address_lt l).not_ge hl)⟩
  have step (i : ℕ) (hi : i < R^d) (v : Data) (u : ℕ → Fin (radix P n))
      (vi : v.reg 2 = i) (keep : Stable s v 21) (inv : I (i+1) v.mem) :
      ∃ z, Exec P X Y u (.seq f (straight (send dst))) v (cost+2) z ∧ z.reg 2 = i ∧
        Stable v z 21 ∧ I i z.mem := by
    let l : Vec R d := finFunctionFinEquiv.symm ⟨i,hi⟩
    have al : address l = i := addr_eq hi
    obtain ⟨p,run,pi,stay,mem,out⟩ :=
      compute l v u (vi.trans al.symm) keep (fun j hj => inv.1 j (by omega))
    let z := calculate P X Y (dropTape u cost) p (send dst)
    have write (j : ℕ) : z.mem j =
        if j = b+i then (y l).val else v.mem j := by
      simp (config := {decide := true}) only [z,send,calculate,Prim.eval,Data.store,Data.write,
        Op.eval,if_false,if_true,(stay dst (by omega)).trans ((keep dst (by omega)).trans rb),
        pi,al,Nat.mod_eq_of_lt (show b+i < radix P n by omega),out,mem]
    refine ⟨z,.seq run (straight_exec P X Y (send dst) _ p),pi.trans al,?_,?_,?_⟩
    · intro j hj
      exact (show z.reg j=p.reg j from if_neg (by omega)).trans (stay j hj)
    · intro j hj
      rw [write,if_neg (by omega),inv.1 _ (by omega)]
    · intro m hm
      rw [write]
      split
      · rename_i e
        rw [show m = l from addr_inj (by omega)]
      · exact inv.2 m (by omega)
  obtain ⟨z,run,keep,frame,arr⟩ := exec_descend P X Y tape s 24 (R^d)
    (.seq f (straight (send dst))) (cost+2) I base.2.1 base.2.2 rl (by omega) init step
  exact ⟨z,run,keep,frame,fun l => arr l (Nat.zero_le _)⟩

def layerCost (R d : ℕ) := ((10+(10*R+2)+2+3)*R^d+3)+((2+2+3)*R^d+3)

theorem layer_correct (j : Fin d)
    {x : Vec R d → ZMod (radix P n)} {M : Mat R (ZMod (radix P n))}
    (base : Base n s)
    (ra : s.reg 22=a) (rb : s.reg 23=b) (rl : s.reg 24=R^d)
    (rr : s.reg 25=R) (rc : s.reg 26=c) (re : s.reg 27=R^j.val)
    (ha : a+R^d < radix P n) (hb : b+R^d < radix P n) (hc : c+R*R < radix P n)
    (sep : Apart a (R^d) b (R^d)) (tab : Apart c (R*R) b (R^d))
    (hx : At P n s a x) (hM : Table P n s c M) :
    ∃ z, Exec P X Y tape layer s (layerCost R d) z ∧ Stable s z 21 ∧
      (∀ k, (k<a ∨ a+R^d≤k) → (k<b ∨ b+R^d≤k) → z.mem k=s.mem k) ∧
      At P n z a (plate M j x) := by
  obtain ⟨v, run, stay, fr, out⟩ := pass_correct P X Y tape s cell (10+(10*R+2)) 23
    (plate M j x) base (by decide) rb rl hb
    (fun i v w vi keep fr => cell_correct P X Y w v i j (base_keep base keep) vi
      ((keep 22 (by decide)).trans ra) ((keep 25 (by decide)).trans rr)
      ((keep 26 (by decide)).trans rc) ((keep 27 (by decide)).trans re)
      ha hc (hx.move fr sep) (hM.move fr tab))
  obtain ⟨z, run', stay', fr', out'⟩ := pass_correct P X Y
    (dropTape tape ((10+(10*R+2)+2+3)*R^d+3)) v (straight copy) 2 22
    (plate M j x) (base_keep base stay) (by decide) ((stay 22 (by decide)).trans ra)
    ((stay 24 (by decide)).trans rl) ha (by
      intro i p w vi keep fp
      let q := calculate P X Y w p copy
      refine ⟨q,straight_exec P X Y copy w p,vi,?_,rfl,?_⟩
      · intro k hk
        simp only [q,calculate,copy,Prim.eval,Data.write,show k ≠ 3 by omega,
          show k ≠ 7 by omega,if_false]
      have := address_lt i
      have m := (fp (b+address i) (by unfold Apart at sep; omega)).trans (out i)
      simp (config := {decide:=true}) only [q,calculate,copy,Prim.eval,Data.write,Op.eval,
        if_false,if_true,(keep 23 (by decide)).trans ((stay 23 (by decide)).trans rb),
        vi,Nat.mod_eq_of_lt (show b+address i<radix P n by omega),m,
        Nat.mod_eq_of_lt (plate M j x i).val_lt])
  exact ⟨z,.seq run run',fun i hi => (stay' i hi).trans (stay i hi),
    fun k ka kb => (fr' k ka).trans (fr k kb),out'⟩

end XYSort.RAM.FM

namespace XYSort.RAM.FM
open XYSort.Fast MS
variable {n R d a b c : ℕ} (P : Program) (X Y : Fin n → ℝ)
  (tape : ℕ → Fin (radix P n)) (s : Data)

def initTensor : List Prim := [.const 27 1,.const 28 0,.bin 29 .sub 29 1]
def tensorBody := Cmd.seq layer (.bin 27 .mul 27 25)
def tensorCmd := Cmd.seq (straight initTensor) (rangeLoop 28 29 1 tensorBody)
def tensorCost (R d : ℕ) := 3+((layerCost R d+1+3)*d+2)

theorem tensor_correct
    {x : Vec R d → ZMod (radix P n)} {M : Mat R (ZMod (radix P n))}
    (base : Base n s)
    (ra : s.reg 22=a) (rb : s.reg 23=b) (rl : s.reg 24=R^d)
    (rr : s.reg 25=R) (rc : s.reg 26=c) (rd : s.reg 29=d)
    (hr : 0<R) (hd : 0<d) (fit : d<radix P n)
    (ha : a+R^d < radix P n) (hb : b+R^d < radix P n) (hc : c+R*R < radix P n)
    (sep : Apart a (R^d) b (R^d)) (tab : Apart c (R*R) b (R^d))
    (hx : At P n s a x) (hM : Table P n s c M)
    (ta : Apart c (R*R) a (R^d)) :
    ∃ z, Exec P X Y tape tensorCmd s (tensorCost R d) z ∧ Stable s z 29 ∧
      (∀ k, (k<a ∨ a+R^d≤k) → (k<b ∨ b+R^d≤k) → z.mem k=s.mem k) ∧
      At P n z a (tensor M x) := by
  let I (u : ℕ) (v : Data) :=
    (∀ k, k<2 ∨ k=9 ∨ (21<k ∧ k≤26) ∨ 29<k → v.reg k=s.reg k) ∧
    (∀ k, (k<a ∨ a+R^d≤k) → (k<b ∨ b+R^d≤k) → v.mem k=s.mem k) ∧
    v.reg 27=R^u ∧ Table P n v c M ∧ At P n v a (sweep M x u)
  let v := calculate P X Y tape s initTensor
  have init : I 0 v := by
    refine ⟨?_,fun _ _ _ => rfl,?_,hM,hx⟩
    · intro k hk
      simp only [v,calculate,initTensor,Prim.eval,Data.write,show k ≠ 27 by omega,
        show k ≠ 28 by omega,show k ≠ 29 by omega,if_false]
    · exact (Nat.mod_eq_of_lt (show 1<radix P n by omega)).trans (pow_zero R).symm
  have stop : v.reg 29=0+d-1 := by
    change (s.reg 29+radix P n-s.reg 1)%radix P n=_
    rw [rd,base.2.1,show d+radix P n-1=d-1+radix P n by omega,Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega),zero_add]
  have step (i : ℕ) (hi : i<d) (p : Data) (w : ℕ → Fin (radix P n))
      (st : p.reg 28=0+i) (sp : p.reg 29=0+d-1) (unit : p.reg 1=1)
      (inv : I i p) :
      ∃ q, Exec P X Y w tensorBody p (layerCost R d+1) q ∧
        q.reg 28=0+i ∧ q.reg 29=0+d-1 ∧ q.reg 1=1 ∧
        I (i+1) (q.write (radix P n) 28 (0+i+1)) := by
    obtain ⟨keep,frame,re,tbl,arr⟩ := inv
    have bp : Base n p := ⟨(keep 0 (by decide)).trans base.1,unit,
      (keep 9 (by decide)).trans base.2.2⟩
    have pr := (keep 25 (by decide)).trans rr
    obtain ⟨r,run,stay,fr,out⟩ := layer_correct P X Y w p ⟨i,hi⟩ bp
      ((keep 22 (by decide)).trans ra) ((keep 23 (by decide)).trans rb)
      ((keep 24 (by decide)).trans rl) pr ((keep 26 (by decide)).trans rc) re
      ha hb hc sep tab arr tbl
    let q := r.write (radix P n) 27 (r.reg 27*r.reg 25)
    have eq : Exec P X Y (dropTape w (layerCost R d)) (.bin 27 .mul 27 25) r 1 q := .prim _
    refine ⟨q,.seq run eq,(stay 28 (by decide)).trans st,(stay 29 (by decide)).trans sp,
      (stay 1 (by decide)).trans unit,?_,fun k ka kb => (fr k ka kb).trans (frame k ka kb),
      ?_,?_,?_⟩
    · intro k hk
      exact (show (q.write _ 28 _).reg k=q.reg k from if_neg (by omega)).trans
        ((show q.reg k=r.reg k from if_neg (by omega)).trans
          ((stay k (by omega)).trans (keep k hk)))
    · change (r.reg 27*r.reg 25)%radix P n=_
      have le := Nat.pow_le_pow_right hr (show i+1≤d from hi)
      rw [stay 27 (by decide),stay 25 (by decide),pr,re,← pow_succ,Nat.mod_eq_of_lt (by omega)]
    · intro l j
      have row := Nat.mul_le_mul_right R (show l.val+1≤R from l.isLt)
      rw [Nat.succ_mul] at row
      have := j.isLt
      unfold Apart at ta tab
      exact (fr (c+l.val*R+j.val) (by omega) (by omega)).trans (tbl _ _)
    · rw [sweep,dif_pos hi]
      exact out
  obtain ⟨z,run,_,_,_,keep,frame,_,_,arr⟩ := exec_range (cur:=28) (last:=29) (one:=1)
    (base:=0) (m:=d) P X Y (dropTape tape 3) v tensorBody I (layerCost R d+1)
    (by decide) (by decide) (by omega) (by omega) (by change 0%radix P n=0; simp)
    stop base.2.1 init step
  exact ⟨z,.seq (straight_exec P X Y initTensor tape s) run,
    fun k hk => keep k (by omega),frame,arr⟩

end XYSort.RAM.FM

namespace XYSort.RAM.FM
open XYSort.Fast MS _root_.XYSort.RAM.Count

private def point : List Prim :=
  [.bin 3 .add 22 2, .bin 4 .add 23 2, .load 5 3, .load 6 4, .bin 5 .mul 5 6, .store 3 5]

def pointwise := descend 24 (straight point)

theorem pointwise_correct {n R d a b : ℕ} (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data) {x y : Vec R d → ZMod (radix P n)}
    (base : Base n s) (ra : s.reg 22 = a) (rb : s.reg 23 = b) (rl : s.reg 24 = R^d)
    (ha : a+R^d < radix P n) (hb : b+R^d < radix P n) (sep : Apart a (R^d) b (R^d))
    (hx : At P n s a x) (hy : At P n s b y) :
    ∃ t ≤ 20*R^d+3, ∃ z, Exec P X Y tape pointwise s t z ∧ Stable s z 21 ∧
      Frame s z a (R^d) ∧ At P n z a (fun i => x i * y i) := by
  let I (i : ℕ) (mem : ℕ → ℕ) :=
    (∀ j, j < a+i ∨ a+R^d ≤ j → mem j = s.mem j) ∧
    (∀ l, i ≤ address l → mem (a+address l) = (x l * y l).val)
  have init : I (R^d) s.mem :=
    ⟨fun _ _ => rfl,fun l hl => False.elim ((address_lt l).not_ge hl)⟩
  have step (i : ℕ) (hi : i < R^d) (v : Data) (u : ℕ → Fin (radix P n))
      (vi : v.reg 2 = i) (keep : Stable s v 21) (inv : I (i+1) v.mem) :
      ∃ z, Exec P X Y u (straight point) v 6 z ∧ z.reg 2 = i ∧
        Stable v z 21 ∧ I i z.mem := by
    let l : Vec R d := finFunctionFinEquiv.symm ⟨i,hi⟩
    have al : address l = i := addr_eq hi
    have vx := (inv.1 (a+i) (by omega)).trans (by simpa only [al] using hx l :
      s.mem (a+i) = (x l).val)
    have vy := (inv.1 (b+i) (by unfold Apart at sep; omega)).trans (by simpa only [al] using hy l :
      s.mem (b+i) = (y l).val)
    let z := calculate P X Y u v point
    have write (j : ℕ) : z.mem j =
        if j = a+i then (x l * y l).val else v.mem j := by
      simp (config := {decide := true}) only [z,point,calculate,Prim.eval,Data.store,Data.write,
        Op.eval,if_false,if_true,(keep 22 (by decide)).trans ra,(keep 23 (by decide)).trans rb,
        vi,Nat.mod_eq_of_lt (show a+i < radix P n by omega),
        Nat.mod_eq_of_lt (show b+i < radix P n by omega),vx,vy,
        Nat.mod_eq_of_lt (ZMod.val_lt (x l)),Nat.mod_eq_of_lt (ZMod.val_lt (y l)), ZMod.val_mul]
    refine ⟨z,straight_exec P X Y point u v,vi,?_,?_,?_⟩
    · intro j hj
      simp only [z,point,calculate,Prim.eval,Data.store,Data.write,show j ≠ 3 by omega,
        show j ≠ 4 by omega,show j ≠ 5 by omega,show j ≠ 6 by omega,if_false]
    · intro j hj
      rw [write,if_neg (by omega),inv.1 _ (by omega)]
    · intro m hm
      rw [write]
      split
      · rename_i e
        rw [show m = l from addr_inj (by omega)]
      · exact inv.2 m (by omega)
  obtain ⟨z,run,keep,frame,arr⟩ := exec_descend P X Y tape s 24 (R^d)
    (straight point) 6 I base.2.1 base.2.2 rl (by omega) init step
  exact ⟨_,by omega,z,run,keep,frame,fun l => arr l (Nat.zero_le _)⟩

end XYSort.RAM.FM

namespace XYSort.RAM.FM
open XYSort.Fast MS
variable {n R d a b c : ℕ} (P : Program) (X Y : Fin n → ℝ)
  (tape : ℕ → Fin (radix P n)) (s : Data)

def dispatchCode (src mat : ℕ) : List Prim :=
  [.bin 22 .add src 9,.bin 23 .add 32 9,.bin 24 .add 33 9,
    .bin 25 .add 34 9,.bin 26 .add mat 9,.bin 29 .add 35 9]
def dispatch (src mat : ℕ) := Cmd.seq (straight (dispatchCode src mat)) tensorCmd
def pointCode : List Prim := [.bin 22 .add 30 9,.bin 23 .add 31 9,.bin 24 .add 33 9]
def runPoint := Cmd.seq (straight pointCode) pointwise

theorem dispatch_correct {src mat : ℕ}
    {x : Vec R d → ZMod (radix P n)} {M : Mat R (ZMod (radix P n))}
    (_hs : 29<src) (hm : 29<mat)
    (base : Base n s)
    (ra : s.reg src=a) (rb : s.reg 32=b) (rl : s.reg 33=R^d)
    (rr : s.reg 34=R) (rc : s.reg mat=c) (rd : s.reg 35=d)
    (hr : 0<R) (hd : 0<d) (fit : d<radix P n)
    (ha : a+R^d < radix P n) (hb : b+R^d < radix P n) (hc : c+R*R < radix P n)
    (sep : Apart a (R^d) b (R^d)) (tab : Apart c (R*R) b (R^d))
    (hx : At P n s a x) (hM : Table P n s c M)
    (ta : Apart c (R*R) a (R^d)) :
    ∃ z, Exec P X Y tape (dispatch src mat) s (6+tensorCost R d) z ∧ Stable s z 29 ∧
      (∀ k, (k<a ∨ a+R^d≤k) → (k<b ∨ b+R^d≤k) → z.mem k=s.mem k) ∧
      At P n z a (tensor M x) := by
  let p := calculate P X Y tape s (dispatchCode src mat)
  have keep : Stable s p 29 := by
    intro i hi
    simp only [p,calculate,dispatchCode,Prim.eval,Data.write,show i ≠ 22 by omega,
      show i ≠ 23 by omega,show i ≠ 24 by omega,show i ≠ 25 by omega,show i ≠ 26 by omega,
      show i ≠ 29 by omega,if_false]
  have rfit : R≤R^d := Nat.le_self_pow (show d≠0 by omega) R
  have regs : p.reg 22=a ∧ p.reg 23=b ∧ p.reg 24=R^d ∧ p.reg 25=R ∧
      p.reg 26=c ∧ p.reg 29=d := by
    simp (config := {decide := true}) only [p,calculate,dispatchCode,Prim.eval,Data.write,Op.eval,
      if_false,if_true,ra,rb,rl,rr,rd,rc,base.2.2,Nat.add_zero,show mat≠22 by omega,
      show mat≠23 by omega,show mat≠24 by omega,show mat≠25 by omega,
      Nat.mod_eq_of_lt (show a<radix P n by omega),Nat.mod_eq_of_lt (show b<radix P n by omega),
      Nat.mod_eq_of_lt (show R^d<radix P n by omega),Nat.mod_eq_of_lt (show R<radix P n by omega),
      Nat.mod_eq_of_lt (show c<radix P n by omega),Nat.mod_eq_of_lt fit,and_self]
  obtain ⟨pa,pb,pl,pr,pc,pd⟩ := regs
  obtain ⟨z,run,stay,frame,out⟩ := tensor_correct P X Y (dropTape tape 6) p
    (base_keep base keep) pa pb pl pr pc pd hr hd fit ha hb hc sep tab hx hM ta
  exact ⟨z,.seq (straight_exec P X Y (dispatchCode src mat) tape s) run,
    fun i hi => (stay i hi).trans (keep i hi),frame,out⟩

theorem runPoint_correct {x y : Vec R d → ZMod (radix P n)}
    (base : Base n s) (ra : s.reg 30=a) (rb : s.reg 31=b) (rl : s.reg 33=R^d)
    (ha : a+R^d < radix P n) (hb : b+R^d < radix P n) (sep : Apart a (R^d) b (R^d))
    (hx : At P n s a x) (hy : At P n s b y) :
    ∃ t ≤ 20*R^d+6, ∃ z, Exec P X Y tape runPoint s t z ∧ Stable s z 29 ∧
      Frame s z a (R^d) ∧ At P n z a (fun i => x i * y i) := by
  let p := calculate P X Y tape s pointCode
  have keep : Stable s p 29 := by
    intro i hi
    simp only [p,calculate,pointCode,Prim.eval,Data.write,show i ≠ 22 by omega,
      show i ≠ 23 by omega,show i ≠ 24 by omega,if_false]
  have regs : p.reg 22=a ∧ p.reg 23=b ∧ p.reg 24=R^d := by
    simp (config := {decide := true}) only [p,calculate,pointCode,Prim.eval,Data.write,Op.eval,
      if_false,if_true,ra,rb,rl,base.2.2,Nat.add_zero,
      Nat.mod_eq_of_lt (show a<radix P n by omega),Nat.mod_eq_of_lt (show b<radix P n by omega),
      Nat.mod_eq_of_lt (show R^d<radix P n by omega),and_self]
  obtain ⟨t,ht,z,run,stay,frame,out⟩ := pointwise_correct P X Y (dropTape tape 3) p
    (base_keep base keep) regs.1 regs.2.1 regs.2.2 ha hb sep hx hy
  exact ⟨3+t,by omega,z,.seq (straight_exec P X Y pointCode tape s) run,
    fun i hi => (stay i (by omega)).trans (keep i hi),frame,out⟩

end XYSort.RAM.FM

namespace XYSort.RAM.FM
open XYSort.Fast MS
variable {n R d a u v w : ℕ} (P : Program) (X Y : Fin n → ℝ)
  (tape : ℕ → Fin (radix P n)) (s : Data)

def kernel := Cmd.seq (dispatch 30 36)
  (.seq (dispatch 31 37) (.seq runPoint (dispatch 30 38)))

theorem kernel_cost {q : ℕ} (hr : 0 < R) (hq : q ≤ 20*R^d+6) :
    (6+tensorCost R d)+((6+tensorCost R d)+(q+(6+tensorCost R d))) ≤
      (30*R+200)*(d+1)*R^d := by
  have hn : 1 ≤ R^d := Nat.pow_pos hr
  have hdn := Nat.mul_le_mul_left d hn
  rw [Nat.mul_one,Nat.mul_comm d] at hdn
  rw [tensorCost,layerCost]
  ring_nf
  omega

theorem kernel_correct
    {x y : Vec R d → ZMod (radix P n)}
    {U V W : Mat R (ZMod (radix P n))}
    (base : Base n s)
    (ra : s.reg 30=a) (rb : s.reg 31=a+R^d) (rc : s.reg 32=a+2*R^d)
    (rl : s.reg 33=R^d) (rr : s.reg 34=R) (rd : s.reg 35=d)
    (ru : s.reg 36=u) (rv : s.reg 37=v) (rw : s.reg 38=w)
    (hr : 0<R) (hd : 0<d) (fit : d<radix P n)
    (ha : a+3*R^d < radix P n)
    (hu : u+R*R < radix P n) (hv : v+R*R < radix P n) (hw : w+R*R < radix P n)
    (su : Apart u (R*R) a (3*R^d)) (sv : Apart v (R*R) a (3*R^d))
    (sw : Apart w (R*R) a (3*R^d))
    (hx : At P n s a x) (hy : At P n s (a+R^d) y)
    (tU : Table P n s u U) (tV : Table P n s v V) (tW : Table P n s w W) :
    ∃ t ≤ (30*R+200)*(d+1)*R^d, ∃ z, Exec P X Y tape kernel s t z ∧
      Stable s z 29 ∧ Frame s z a (3*R^d) ∧ At P n z a (op U V W x y) := by
  unfold Apart at su sv sw
  have ha' : a+R^d < radix P n := by omega
  have hb' : (a+R^d)+R^d < radix P n := by omega
  have hc' : (a+2*R^d)+R^d < radix P n := by omega
  obtain ⟨p,r₁,k₁,f₁,o₁⟩ := dispatch_correct P X Y tape s (src:=30) (mat:=36)
    (by decide) (by decide) base ra rc rl rr ru rd hr hd fit ha' hc' hu
    (.inl (by omega)) (by unfold Apart; omega) hx tU (by unfold Apart; omega)
  have s₁ : Frame s p a (3*R^d) := fun i hi => f₁ i (by omega) (by omega)
  have y₁ : At P n p (a+R^d) y := by
    intro i
    have := address_lt i
    exact (f₁ _ (by omega) (by omega)).trans (hy i)
  let w₁ := dropTape tape (6+tensorCost R d)
  obtain ⟨q,r₂,k₂,f₂,o₂⟩ := dispatch_correct P X Y w₁ p (src:=31) (mat:=37)
    (by decide) (by decide) (base_keep base k₁) ((k₁ 31 (by decide)).trans rb)
    ((k₁ 32 (by decide)).trans rc) ((k₁ 33 (by decide)).trans rl) ((k₁ 34 (by decide)).trans rr)
    ((k₁ 37 (by decide)).trans rv) ((k₁ 35 (by decide)).trans rd) hr hd fit hb' hc' hv
    (.inl (by omega)) (by unfold Apart; omega) y₁ (tV.move s₁ sv) (by unfold Apart; omega)
  have s₂ : Frame s q a (3*R^d) :=
    fun i hi => (f₂ i (by omega) (by omega)).trans (s₁ i hi)
  have g₂ : Stable s q 29 := fun i hi => (k₂ i hi).trans (k₁ i hi)
  have x₂ : At P n q a (tensor U x) := by
    intro i
    have := address_lt i
    exact (f₂ _ (by omega) (by omega)).trans (o₁ i)
  let w₂ := dropTape w₁ (6+tensorCost R d)
  obtain ⟨t,ht,r,r₃,k₃,f₃,o₃⟩ := runPoint_correct P X Y w₂ q (base_keep base g₂)
    ((g₂ 30 (by decide)).trans ra) ((g₂ 31 (by decide)).trans rb)
    ((g₂ 33 (by decide)).trans rl) ha' hb' (.inl le_rfl) x₂ o₂
  have s₃ : Frame s r a (3*R^d) :=
    fun i hi => (f₃ i (by omega)).trans (s₂ i hi)
  have g₃ : Stable s r 29 := fun i hi => (k₃ i hi).trans (g₂ i hi)
  obtain ⟨z,r₄,k₄,f₄,o₄⟩ := dispatch_correct P X Y (dropTape w₂ t) r (src:=30) (mat:=38)
    (by decide) (by decide) (base_keep base g₃) ((g₃ 30 (by decide)).trans ra)
    ((g₃ 32 (by decide)).trans rc) ((g₃ 33 (by decide)).trans rl) ((g₃ 34 (by decide)).trans rr)
    ((g₃ 38 (by decide)).trans rw) ((g₃ 35 (by decide)).trans rd) hr hd fit ha' hc' hw
    (.inl (by omega)) (by unfold Apart; omega) o₃ (tW.move s₃ sw) (by unfold Apart; omega)
  exact ⟨_,kernel_cost hr ht,z,.seq r₁ (.seq r₂ (.seq r₃ r₄)),
    fun i hi => (k₄ i hi).trans (g₃ i hi),
    fun i hi => (f₄ i (by omega) (by omega)).trans (s₃ i hi),o₄⟩

end XYSort.RAM.FM

namespace XYSort.RAM.FM
open XYSort.Fast MS

variable {n R a : ℕ}

def installOps (k : ℕ) (x : ℤ) : List Prim :=
  [.const 2 x.toNat,.const 3 (-x).toNat,.bin 2 .sub 2 3,
   .const 3 k,.bin 3 .add 22 3,.store 3 2]

def installList (M : Mat R ℤ) : List (Fin R × Fin R) → Cmd
  | [] => .skip
  | (i,j)::is => .seq (installList M is) (straight (installOps (i.val*R+j.val) (M i j)))

noncomputable def install (M : Mat R ℤ) := installList M Finset.univ.toList

private theorem signed_word {r : ℕ} [NeZero r] (x : ℤ) :
    (x.toNat%r+r-(-x).toNat%r)%r = (x : ZMod r).val := by
  have hr : (-x).toNat%r ≤ x.toNat%r+r :=
    (Nat.mod_lt _ (NeZero.pos r)).le.trans (Nat.le_add_left _ _)
  rw [← ZMod.val_natCast,Nat.cast_sub hr,Nat.cast_add,ZMod.natCast_mod,ZMod.natCast_mod,
    ZMod.natCast_self,add_zero]
  have e : (x.toNat:ℤ) - ((-x).toNat:ℤ) = x := by omega
  exact congrArg ZMod.val (by simpa only [Int.cast_sub,Int.cast_natCast] using congrArg (fun z : ℤ => (z : ZMod r)) e)

private theorem matrix_off (i j : Fin R) :
    i.val*R+j.val < R*R := by
  have le := Nat.mul_le_mul_right R (show i.val+1≤R from i.isLt)
  rw [Nat.succ_mul] at le
  omega

private theorem matrix_inj {i j k l : Fin R}
    (h : a+i.val*R+j.val = a+(k.val*R+l.val)) : (i,j)=(k,l) := by
  have e : i.val=k.val := by
    rcases lt_trichotomy i.val k.val with lt|eq|gt
    · have le := Nat.mul_le_mul_right R (show i.val+1≤k.val from lt)
      rw [Nat.succ_mul] at le
      omega
    · exact eq
    · have le := Nat.mul_le_mul_right R (show k.val+1 ≤ i.val from gt)
      rw [Nat.succ_mul] at le
      omega
  rw [e] at h
  exact Prod.ext (Fin.ext e) (Fin.ext (by change j.val=l.val; omega))

private theorem installList_correct (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data) (M : Mat R ℤ) (is : List (Fin R × Fin R))
    (ra : s.reg 22=a) (ha : a+R*R < radix P n) :
    ∃ z, Exec P X Y tape (installList M is) s (6*is.length) z ∧ Stable s z 21 ∧
      Frame s z a (R*R) ∧ ∀ i j : Fin R, z.mem (a+i.val*R+j.val) =
        if (i,j)∈is then (M i j : ZMod (radix P n)).val else s.mem (a+i.val*R+j.val) := by
  induction is with
  | nil =>
    rw [installList,List.length_nil,mul_zero]
    exact ⟨s,.skip,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => if_neg (by simp) |>.symm⟩
  | cons p is ih =>
    obtain ⟨k,l⟩ := p
    obtain ⟨w,ew,sw,fw,tw⟩ := ih
    let z := calculate P X Y (dropTape tape (6*is.length)) w
      (installOps (k.val*R+l.val) (M k l))
    have ez : Exec P X Y (dropTape tape (6*is.length))
        (straight (installOps (k.val*R+l.val) (M k l))) w 6 z :=
      straight_exec P X Y _ _ _
    have off := matrix_off k l
    have w22 := (sw 22 (by decide)).trans ra
    have writes (m : ℕ) : z.mem m = if m=a+(k.val*R+l.val) then
        (M k l : ZMod (radix P n)).val else w.mem m := by
      simp (config := {decide := true}) only [z,installOps,calculate,Prim.eval,Data.store,
        Data.write,Op.eval,if_true,if_false,w22,
        Nat.mod_eq_of_lt (show k.val*R+l.val<radix P n by omega),
        Nat.mod_eq_of_lt (show a+(k.val*R+l.val)<radix P n by omega),signed_word]
    rw [List.length_cons,Nat.mul_succ,installList]
    refine ⟨z,.seq ew ez,?_,?_,?_⟩
    · intro m hm
      simp only [z,installOps,calculate,Prim.eval,Data.write,Data.store,if_false,
        show m≠2 by omega,show m≠3 by omega,sw m hm]
    · intro m hm
      rw [writes,if_neg (by omega),fw _ hm]
    · intro i j
      simp only [writes,List.mem_cons]
      by_cases e : (i,j)=(k,l)
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
        rw [if_pos (by omega),if_pos (Or.inl rfl)]
      · simp only [if_neg (fun eq => e (matrix_inj eq)),or_iff_right e,tw]

theorem install_correct (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data) (M : Mat R ℤ) (_base : Base n s)
    (ra : s.reg 22=a) (ha : a+R*R < radix P n) :
    ∃ t ≤ 10*R*R+1, ∃ z, Exec P X Y tape (install M) s t z ∧ Stable s z 21 ∧
      Frame s z a (R*R) ∧ Table P n z a (fun i j => (M i j : ZMod (radix P n))) := by
  obtain ⟨z,ez,sz,fz,tz⟩ := installList_correct P X Y tape s M Finset.univ.toList ra ha
  refine ⟨_,?_,z,ez,sz,fz,?_⟩
  · simp only [Finset.length_toList, Finset.card_univ,Fintype.card_prod,Fintype.card_fin,
      Nat.mul_assoc]
    omega
  · intro i j
    simpa using tz i j

end XYSort.RAM.FM

namespace XYSort.RAM.FM
open XYSort.Fast MS Finset

def expInit : List Prim := [.const 2 0,.const 3 1,.const 4 1,.const 5 1,.const 6 1]
def expOps : List Prim :=
  [.bin 7 .div 20 6, .bin 7 .rem 7 25, .bin 8 .mul 7 5, .bin 2 .add 2 8,
   .bin 5 .mul 5 26, .bin 6 .mul 6 25]
def expFlag : Cmd := .ifLE 26 7 (.const 3 0) .skip
def expStep : Cmd := .seq (straight expOps) expFlag
def exponentCmd : Cmd := .seq (straight expInit) (rangeLoop 4 27 1 expStep)

variable {n K d : ℕ}

private def digit (K x j : ℕ) := x/(2*K)^j%(2*K)
private def digPrefix (K x h : ℕ) := ∑ j ∈ range h, digit K x j * K^j
private def flag (K x : ℕ) : ℕ → ℕ
  | 0 => 1
  | h+1 => if K ≤ digit K x h then 0 else flag K x h

private theorem flag_eq (K x h : ℕ) :
    flag K x h = if ∀ j : Fin h, digit K x j.val < K then 1 else 0 := by
  induction h with
  | zero => simp [flag]
  | succ h ih =>
    have iff : (∀ j : Fin (h+1), digit K x j.val < K) ↔
        (∀ j : Fin h, digit K x j.val < K) ∧ digit K x h < K := by
      constructor
      · intro H
        exact ⟨fun j => H j.castSucc,H (Fin.last h)⟩
      rintro ⟨g,w⟩ j
      by_cases e : j.val=h
      · rw [e]; exact w
      · exact g ⟨j.val,by omega⟩
    simp only [flag,ih,iff]
    split_ifs <;> grind

private theorem flag_full (i : Vec (2*K) d) :
    flag K (address i) d = (if Fits K i then 1 else 0) := by
  rw [flag_eq]
  simp only [digit,address_digit,Fits]

private theorem prefix_full (i : Vec (2*K) d) :
    digPrefix K (address i) d = exponent K i := by
  rw [digPrefix,← Fin.sum_univ_eq_sum_range (fun j => digit K (address i) j*K^j)]
  simp only [digit,address_digit,exponent]

private theorem prefix_next (K x j : ℕ) :
    digPrefix K x (j+1) = digPrefix K x j + digit K x j*K^j := sum_range_succ _ _

private theorem prefix_lt (x h : ℕ) (hk : 2≤K) :
    digPrefix K x h < (2*K)^h := by
  induction h with
  | zero => simp [digPrefix]
  | succ j ih =>
    have dg : digit K x j < 2*K := Nat.mod_lt _ (by omega)
    have le := Nat.mul_le_mul_right ((2*K)^j) dg
    rw [Nat.succ_mul, Nat.mul_comm (2*K) (_^_)] at le
    have sub := Nat.mul_le_mul_left (digit K x j) (Nat.pow_le_pow_left (show K≤2*K by omega) j)
    rw [prefix_next,pow_succ]
    omega

theorem axis_room {R : ℕ} (hk : 2≤K) (space : 4*((2*K)^d)^3+2<R) :
    (2*K)^d+1<R ∧ d+1<R ∧ 1<R := by
  have le : (2*K)^d ≤ ((2*K)^d)^3 := Nat.le_self_pow (by decide) _
  have lt : d < (2*K)^d := Nat.lt_two_pow_self.trans_le
    (Nat.pow_le_pow_left (by omega) _)
  omega

theorem exponent_correct (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data) (i : Vec (2*K) d)
    (hk : 2≤K) (space : 4*((2*K)^d)^3+2<radix P n)
    (base : Base n s) (ri : s.reg 20=address i)
    (r25 : s.reg 25=2*K) (r26 : s.reg 26=K) (r27 : s.reg 27=d) :
    ∃ u ≤ 30*(d+1), ∃ z, Exec P X Y tape exponentCmd s u z ∧ z.mem=s.mem ∧ Stable s z 19 ∧
      z.reg 2=exponent K i ∧ z.reg 3=(if Fits K i then 1 else 0) := by
  obtain ⟨size,hd,one⟩ := axis_room hk space
  let x := address i
  have addr : x < radix P n := (address_lt i).trans (by omega)
  let I := fun (j : ℕ) (w : Data) =>
    w.mem=s.mem ∧ Stable s w 19 ∧ w.reg 2=digPrefix K x j ∧
    w.reg 3=flag K x j ∧ w.reg 5=K^j ∧ w.reg 6=(2*K)^j
  let y := calculate P X Y tape s expInit
  have ey : Exec P X Y tape (straight expInit) s 5 y := straight_exec P X Y expInit tape s
  have sy (l : ℕ) (hl : l<2 ∨ 6<l) : y.reg l = s.reg l := by
    simp only [y,expInit,calculate,Prim.eval,Data.write,if_false,
      show l≠2 by omega,show l≠3 by omega,show l≠4 by omega,show l≠5 by omega,show l≠6 by omega]
  have start : I 0 y := by
    refine ⟨rfl,fun j hj => sy j (by omega),?_,?_,?_,?_⟩ <;>
      simp (config := {decide := true}) [y,expInit,calculate,Prim.eval,Data.write,digPrefix,flag,
        Nat.mod_eq_of_lt one]
  have step (j : ℕ) (hj : j<d) (w : Data) (τ : ℕ → Fin (radix P n))
      (cur : w.reg 4=1+j) (stop : w.reg 27=1+d-1) (unit : w.reg 1=1) (inv : I j w) :
      ∃ b, Exec P X Y τ expStep w 8 b ∧ b.reg 4=1+j ∧ b.reg 27=1+d-1 ∧ b.reg 1=1 ∧
        I (j+1) (b.write (radix P n) 4 (1+j+1)) := by
    obtain ⟨mw,sw,w2,w3,w5,w6⟩ := inv
    let v := calculate P X Y τ w expOps
    have ev : Exec P X Y τ (straight expOps) w 6 v := straight_exec P X Y expOps τ w
    have sv (l : ℕ) (hl : l<2 ∨ l=3 ∨ l=4 ∨ 8<l) : v.reg l=w.reg l := by
      simp only [v,expOps,calculate,Prim.eval,Data.write,if_false,show l≠2 by omega,
        show l≠5 by omega,show l≠6 by omega,show l≠7 by omega,show l≠8 by omega]
    have quot : x/(2*K)^j < radix P n := (Nat.div_le_self _ _).trans_lt addr
    have dg : digit K x j < radix P n := (Nat.mod_le _ _).trans_lt quot
    have bp : (2*K)^(j+1)<radix P n :=
      (Nat.pow_le_pow_right (by omega) hj).trans_lt (by omega)
    have kp : K^(j+1)<radix P n :=
      (Nat.pow_le_pow_left (show K≤2*K by omega) _).trans_lt bp
    have ph := (prefix_lt x (j+1) hk).trans bp
    have high : digPrefix K x j + digit K x j*K^j <radix P n := (prefix_next K x j) ▸ ph
    have mul : digit K x j*K^j<radix P n := by omega
    have vals : v.reg 2=digPrefix K x (j+1) ∧ v.reg 5=K^(j+1) ∧ v.reg 6=(2*K)^(j+1) ∧
        v.reg 7=digit K x j := by
      have h20 : w.reg 20=x := (sw 20 (by decide)).trans ri
      have h25 := (sw 25 (by decide)).trans r25
      have h26 := (sw 26 (by decide)).trans r26
      rw [pow_succ] at bp kp
      unfold digit at dg high mul
      simp (config := {decide := true}) only [v,expOps,calculate,Prim.eval,Data.write,Op.eval,
        if_false,if_true,w2,w5,w6,h20,h25,h26,Nat.mod_eq_of_lt quot,Nat.mod_eq_of_lt dg,
        Nat.mod_eq_of_lt mul,Nat.mod_eq_of_lt high,Nat.mod_eq_of_lt bp,Nat.mod_eq_of_lt kp,
        prefix_next,digit,pow_succ,and_self]
    have v26 := (sv 26 (by decide)).trans ((sw 26 (by decide)).trans r26)
    have choose : ∃ b, Exec P X Y (dropTape τ 6) expFlag v 2 b ∧ b.mem=v.mem ∧
        (∀ l, l≠3 → b.reg l=v.reg l) ∧ b.reg 3=flag K x (j+1) := by
      rw [flag]
      split
      next yes =>
        have le : v.reg 26≤v.reg 7 := by rw [v26,vals.2.2.2]; exact yes
        refine ⟨_,.ifTrue le (.prim _),rfl,fun _ h => if_neg h,Nat.zero_mod _⟩
      next no =>
        have gt : ¬ v.reg 26≤v.reg 7 := by rw [v26,vals.2.2.2]; exact no
        exact ⟨v,.ifFalse gt .skip,rfl,fun _ _ => rfl,(sv _ (by decide)).trans w3⟩
    obtain ⟨b,eb,mb,sb,b3⟩ := choose
    refine ⟨b,.seq ev eb,?_,?_,?_,mb.trans mw,?_,?_,?_,?_,?_⟩
    · rw [sb _ (by decide),sv _ (by decide),cur]
    · rw [sb _ (by decide),sv _ (by decide),stop]
    · rw [sb _ (by decide),sv _ (by decide),unit]
    · intro l hl
      exact (show (b.write (radix P n) 4 (1+j+1)).reg l=b.reg l from if_neg (by omega)).trans
        ((sb l (by omega)).trans ((sv l (by omega)).trans (sw l hl)))
    · exact (sb _ (by decide)).trans vals.1
    · exact b3
    · exact (sb _ (by decide)).trans vals.2.1
    · exact (sb _ (by decide)).trans vals.2.2.1
  obtain ⟨z,ez,_,_,_,mz,sz,z2,z3,_⟩ := exec_range (base:=1) (m:=d) (cur:=4) (last:=27) (one:=1)
    P X Y (dropTape tape 5) y expStep I 8 (by decide) (by decide)
    (by omega) (by omega) (Nat.mod_eq_of_lt one) ((sy 27 (by decide)).trans (by omega))
    ((sy 1 (by decide)).trans base.2.1) start step
  exact ⟨_,by omega,z,.seq ey ez,mz,sz,z2.trans (prefix_full i),z3.trans (flag_full i)⟩

end XYSort.RAM.FM

namespace XYSort.RAM.FM
open XYSort.Fast MS

def padInit : List Prim := [.const 20 0, .bin 21 .sub 24 1]
def padLoad : List Prim := [.bin 2 .add 22 2, .load 2 2]
def padRead : Cmd := .ifLE 3 9 (.const 2 0) (straight padLoad)
def padWrite : List Prim := [.bin 4 .add 23 20,.store 4 2]
def padStep : Cmd := .seq (.seq exponentCmd padRead) (straight padWrite)
def padCmd : Cmd := .seq (straight padInit) (rangeLoop 20 21 1 padStep)

variable {n K d : ℕ}

theorem fits_exponent_lt {i : Vec (2*K) d} (h : Fits K i) :
    exponent K i < K^d := by
  let j : Vec K d := fun l => ⟨(i l).val,h l⟩
  have e : address j=exponent K i := by
    unfold address
    rw [finFunctionFinEquiv_apply]
    rfl
  exact e ▸ address_lt j

private theorem padRead_correct (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data) (a x : ℕ) (i : Vec (2*K) d)
    (af : a+K^d<radix P n)
    (r2 : s.reg 2=exponent K i) (r3 : s.reg 3=(if Fits K i then 1 else 0))
    (r9 : s.reg 9=0) (ra : s.reg 22=a)
    (src : ∀ j<K^d, s.mem (a+j)=x/2^j%2) :
    ∃ u ≤ 4, ∃ z, Exec P X Y tape padRead s u z ∧ z.mem=s.mem ∧ Stable s z 19 ∧
      z.reg 2 = ((source K x i : ZMod (radix P n))).val := by
  by_cases h : Fits K i
  · have gt : ¬s.reg 3≤s.reg 9 := by rw [r3,if_pos h,r9]; decide
    let z := calculate P X Y (dropTape tape 1) s padLoad
    have ex : Exec P X Y (dropTape tape 1) (straight padLoad) s 2 z :=
      straight_exec P X Y padLoad _ _
    refine ⟨4,le_rfl,z,.ifFalse gt ex,rfl,?_,?_⟩
    · intro l hl
      simp only [z,padLoad,calculate,Prim.eval,Data.write,if_false,show l≠2 by omega]
    have bound := fits_exponent_lt h
    simp (config := {decide := true}) only [z,padLoad,calculate,Prim.eval,Data.write,Op.eval,
      if_true,r2,ra,Nat.mod_eq_of_lt (show a+exponent K i < radix P n by omega),
      src _ bound,source,if_pos h,ZMod.val_natCast]
  · have le : s.reg 3≤s.reg 9 := by rw [r3,if_neg h,r9]
    refine ⟨2,by decide,_,.ifTrue le (.prim _),rfl,fun l hl => if_neg (by omega),?_⟩
    change 0 % radix P n = _
    simp [source,h]

set_option maxHeartbeats 800000 in
theorem pad_correct (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data) (a b x : ℕ)
    (hk : 2≤K) (space : 4*((2*K)^d)^3+2<radix P n)
    (af : a+K^d<radix P n) (bf : b+(2*K)^d<radix P n)
    (sep : Apart a (K^d) b ((2*K)^d)) (base : Base n s)
    (ra : s.reg 22=a) (rb : s.reg 23=b) (r24 : s.reg 24=(2*K)^d)
    (r25 : s.reg 25=2*K) (r26 : s.reg 26=K) (r27 : s.reg 27=d)
    (src : ∀ j<K^d, s.mem (a+j)=x/2^j%2) :
    ∃ u ≤ 60*(d+1)*((2*K)^d), ∃ z, Exec P X Y tape padCmd s u z ∧ Stable s z 29 ∧
      Frame s z b ((2*K)^d) ∧
      At P n z b (fun i : Vec (2*K) d => (source K x i : ZMod (radix P n))) := by
  have pos : 0 < (2*K)^d := by positivity
  let I := fun (j : ℕ) (w : Data) =>
    Stable s w 21 ∧ Frame s w b ((2*K)^d) ∧
    ∀ i : Vec (2*K) d, address i < j →
      w.mem (b+address i) = ((source K x i : ZMod (radix P n))).val
  let y := calculate P X Y tape s padInit
  have ey : Exec P X Y tape (straight padInit) s 2 y := straight_exec P X Y padInit tape s
  have sy : Stable s y 21 := by
    intro l hl
    simp only [y,padInit,calculate,Prim.eval,Data.write,if_false,show l≠20 by omega,
      show l≠21 by omega]
  have y20 : y.reg 20=0 := by simp [y,padInit,calculate,Prim.eval,Data.write]
  have y21 : y.reg 21=0+(2*K)^d-1 := by
    simp (config := {decide := true}) only [y,padInit,calculate,Prim.eval,Data.write,Op.eval,
      if_true,if_false,r24,base.2.1,show (2*K)^d+radix P n-1 = (2*K)^d-1+radix P n by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (show (2*K)^d-1<radix P n by omega),zero_add]
  have start : I 0 y := ⟨sy,fun _ _ => rfl,fun _ h => absurd h (Nat.not_lt_zero _)⟩
  have step (j : ℕ) (hj : j<(2*K)^d) (w : Data) (τ : ℕ → Fin (radix P n))
      (cur : w.reg 20=0+j) (stop : w.reg 21=0+(2*K)^d-1) (unit : w.reg 1=1)
      (inv : I j w) :
      ∃ t z, Exec P X Y τ padStep w t z ∧ 0≤t ∧ t≤30*(d+1)+6 ∧
        z.reg 20=0+j ∧ z.reg 21=0+(2*K)^d-1 ∧ z.reg 1=1 ∧
        I (j+1) (z.write (radix P n) 20 (0+j+1)) := by
    obtain ⟨sw,mw,atw⟩ := inv
    let i : Vec (2*K) d := finFunctionFinEquiv.symm (⟨j,hj⟩ : Fin ((2*K)^d))
    have hi : address i=j := addr_eq hj
    obtain ⟨u,hu,v,ev,mv,sv,v2,v3⟩ := exponent_correct P X Y τ w i hk space
      (base_keep base sw) (cur.trans (by omega)) ((sw _ (by decide)).trans r25)
      ((sw _ (by decide)).trans r26) ((sw _ (by decide)).trans r27)
    have srcv (l : ℕ) (hl : l<K^d) : v.mem (a+l)=x/2^l%2 := by
      unfold Apart at sep
      rw [mv,mw _ (by omega),src _ hl]
    obtain ⟨p,hp,r,er,mr,sr,r2⟩ := padRead_correct P X Y (dropTape τ u) v a x i af v2 v3
      (base_keep (base_keep base sw) sv).2.2
      ((sv _ (by decide)).trans ((sw _ (by decide)).trans ra)) srcv
    have rwreg : Stable w r 19 := fun l h => (sr _ h).trans (sv _ h)
    let z := calculate P X Y (dropTape τ (u+p)) r padWrite
    have ez : Exec P X Y (dropTape τ (u+p)) (straight padWrite) r 2 z :=
      straight_exec P X Y padWrite _ _
    have sz : Stable w z 19 := by
      intro l hl
      simp only [z,padWrite,calculate,Prim.eval,Data.write,Data.store,if_false,show l≠4 by omega,
        rwreg l hl]
    have r23 := (rwreg 23 (by decide)).trans ((sw _ (by decide)).trans rb)
    have r20 : r.reg 20=j := (rwreg _ (by decide)).trans (cur.trans (zero_add _))
    have writes (l : ℕ) : z.mem l =
        if l=b+j then ((source K x i : ZMod (radix P n))).val else w.mem l := by
      simp (config := {decide := true}) only [z,padWrite,calculate,Prim.eval,Data.write,Data.store,
        Op.eval,if_true,if_false,r20,r23,r2,Nat.mod_eq_of_lt (show b+j<radix P n by omega),mr,mv]
    refine ⟨u+p+2,z,.seq (.seq ev er) ez,Nat.zero_le _,by omega,
      (sz _ (by decide)).trans cur,(sz _ (by decide)).trans stop,
      (sz _ (by decide)).trans unit,?_,?_,?_⟩
    · intro l hl
      exact (show (z.write (radix P n) 20 (0+j+1)).reg l=z.reg l from if_neg (by omega)).trans
        ((sz _ (by omega)).trans (sw _ hl))
    · intro l hl
      change z.mem l = _
      rw [writes,if_neg (by omega),mw _ hl]
    · intro k h
      change z.mem (b+address k) = _
      rw [writes]
      split
      next e => rw [addr_inj (show address i=address k by omega)]
      next e => exact atw _ (by omega)
  obtain ⟨t,z,ez,_,bound,_,_,_,sz,mz,atz⟩ := exec_range_bounds
    (base:=0) (m:=(2*K)^d) (cur:=20) (last:=21) (one:=1)
    P X Y (dropTape tape 2) y padStep I (fun _ => 0) (fun _ => 30*(d+1)+6)
    (by decide) (by decide) (by omega) (by omega) y20 y21
    ((sy _ (by decide)).trans base.2.1) start step
  refine ⟨2+t,?_,z,.seq ey ez,fun l h => sz l (by omega),mz,fun i => atz i (address_lt i)⟩
  rw [rangeCost_const] at bound
  have le := Nat.mul_le_mul_right ((2*K)^d)
    (show 30*(d+1)+6+3+4≤60*(d+1) by omega)
  rw [Nat.add_mul] at le
  omega

end XYSort.RAM.FM

namespace XYSort.Fast
open Finset

def bucket (K d x y i r : ℕ) :=
  ∑ j : Vec (2*K) d, if address j < i ∧ exponent K j = r then coeff K x y j else 0

theorem bucket_zero (K d x y r : ℕ) : bucket K d x y 0 r = 0 := by simp [bucket]

theorem bucket_le (K d x y i r : ℕ) : bucket K d x y i r ≤ ((2*K)^d)^3 := by
  unfold bucket
  refine (sum_le_sum (s := univ) (g := fun _ : Vec (2*K) d => ((2*K)^d)^2)
    (fun j _ => ?_)).trans ?_
  · split
    · exact coeff_bound K x y j
    · exact Nat.zero_le _
  · simp [Vec,show ∀ t : ℕ, t^3 = t*t^2 from fun t => by ring]

theorem bucket_succ {K d : ℕ} (x y r : ℕ) (j : Vec (2*K) d) :
    bucket K d x y (address j+1) r = bucket K d x y (address j) r +
      (if exponent K j = r then coeff K x y j else 0) := by
  let w (l : Vec (2*K) d) := if l = j then
      (if exponent K j = r then coeff K x y j else 0) else 0
  have hw : ∑ l, w l = (if exponent K j = r then coeff K x y j else 0) := by simp [w]
  unfold bucket
  conv_rhs => rw [← hw,← sum_add_distrib]
  apply sum_congr rfl
  intro l _
  by_cases he : l=j
  · simp [w,he]
  · have hn : address l ≠ address j := fun h => he (RAM.FM.addr_inj h)
    simp only [w,if_neg he,add_zero,show address l < address j+1 ↔ address l < address j by omega]

theorem bucket_sum {K d x y : ℕ} (hx : x < 2^(K^d)) (hy : y < 2^(K^d)) :
    ∑ r ∈ range (2*K^d), bucket K d x y ((2*K)^d) r * 2^r = x*y := by
  have hp : x*y < 2^(2*K^d) := by
    rw [two_mul,pow_add]
    exact Nat.mul_lt_mul_of_lt_of_lt hx hy
  conv_rhs => rw [← coeff_sum K d x y hx hy]
  simp only [bucket,sum_mul,address_lt,true_and,ite_mul,zero_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  simp only [sum_ite_eq,mem_range]
  split
  · rfl
  · rename_i h
    by_cases e : coeff K x y j = 0
    · rw [e,zero_mul]
    · have hb : coeff K x y j * 2^exponent K j ≤ x*y := by
        rw [← coeff_sum K d x y hx hy]
        exact single_le_sum (f := fun j : Vec (2*K) d => coeff K x y j * 2^exponent K j)
          (fun _ _ => Nat.zero_le _) (mem_univ _)
      have hm : 2^(2*K^d) ≤ 2^exponent K j :=
        Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt h)
      have hh : 2^exponent K j ≤ coeff K x y j * 2^exponent K j :=
        Nat.le_mul_of_pos_left _ (by omega)
      omega

def tailValue (f : ℕ → ℕ) (m i : ℕ) :=
  ∑ k ∈ range (m-i), f (i+k) * 2^k

theorem tailValue_succ (f : ℕ → ℕ) {m i : ℕ} (hi : i < m) :
    tailValue f m i = f i + tailValue f m (i+1) * 2 := by
  unfold tailValue
  rw [show m-i=m-(i+1)+1 by omega,sum_range_succ',add_comm,sum_mul]
  simp only [add_zero,pow_zero,mul_one,pow_succ,← mul_assoc]
  congr 1
  apply sum_congr rfl
  intro k _
  rw [show i+(k+1) = i+1+k by omega]

theorem tailValue_step {f : ℕ → ℕ} {m i c v : ℕ} (hi : i<m)
    (h : v / 2^i = c + tailValue f m i) :
    (c + f i) % 2 = v / 2^i % 2 ∧ v / 2^(i+1) = (c + f i) / 2 + tailValue f m (i+1) := by
  rw [tailValue_succ f hi,← add_assoc] at h
  rw [pow_succ,← Nat.div_div_eq_div_mul,h]
  omega

end XYSort.Fast

namespace XYSort.RAM.FM
open XYSort.Fast MS

private def addHere : List Prim :=
  [.bin 3 .add 22 20,.load 3 3,.bin 3 .div 3 28,.bin 4 .add 23 2,
   .load 5 4,.bin 5 .add 5 3,.store 4 5]

private def scatterOne := Cmd.ifLE 29 2 .skip (straight addHere)

private theorem scatterOne_ok {n K d a b x y : ℕ} (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data) (j : Vec (2*K) d)
    (space : 4*((2*K)^d)^3+2 < radix P n)
    (re : s.reg 2 = exponent K j) (ri : s.reg 20 = address j)
    (ra : s.reg 22 = a) (rb : s.reg 23 = b)
    (r28 : s.reg 28 = scale K ^ d) (r29 : s.reg 29 = 2*K^d)
    (ha : a+(2*K)^d < radix P n) (hb : b+2*K^d < radix P n)
    (val : s.mem (a+address j) < radix P n)
    (read : s.mem (a+address j) / scale K ^ d = coeff K x y j)
    (tab : ∀ r < 2*K^d, s.mem (b+r) = Fast.bucket K d x y (address j) r) :
    ∃ u ≤ 9, ∃ z, Exec P X Y tape scatterOne s u z ∧ Stable s z 19 ∧ Frame s z b (2*K^d) ∧
      ∀ r < 2*K^d, z.mem (b+r) = Fast.bucket K d x y (address j+1) r := by
  by_cases hl : 2*K^d ≤ exponent K j
  · refine ⟨1,by decide,s,.ifTrue (by omega) .skip,fun _ _ => rfl,fun _ _ => rfl,?_⟩
    intro r hr
    rw [bucket_succ,if_neg (by omega),add_zero,tab r hr]
  · let z := calculate P X Y (dropTape tape 1) s addHere
    have fit : a+address j < radix P n := by have := address_lt j; omega
    have fit' : b+exponent K j < radix P n := by omega
    have ht := tab (exponent K j) (by omega)
    have hlim := bucket_le K d x y (address j+1) (exponent K j)
    rw [bucket_succ,if_pos rfl] at hlim
    have hprev : s.mem (b+exponent K j) < radix P n := by omega
    have hc : coeff K x y j < radix P n := by omega
    have hs : s.mem (b+exponent K j) + coeff K x y j < radix P n := by omega
    have update (i : ℕ) : z.mem i = if i=b+exponent K j then
        s.mem (b+exponent K j) + coeff K x y j else s.mem i := by
      simp (config := {decide := true}) only [z,addHere,calculate,Prim.eval,Data.store,Data.write,
        Op.eval,if_false,if_true,ra,rb,re,ri,r28,Nat.mod_eq_of_lt fit,Nat.mod_eq_of_lt val,
        read,Nat.mod_eq_of_lt hc,Nat.mod_eq_of_lt fit',Nat.mod_eq_of_lt hprev,Nat.mod_eq_of_lt hs]
    refine ⟨9,le_rfl,z,.ifFalse (by omega) (straight_exec P X Y addHere (dropTape tape 1) s),?_,?_,?_⟩
    · intro k hk
      simp only [z,addHere,calculate,Prim.eval,Data.store,Data.write,show k ≠ 3 by omega,
        show k ≠ 4 by omega,show k ≠ 5 by omega,if_false]
    · intro i hi
      rw [update,if_neg (by omega)]
    · intro r hr
      rw [update,bucket_succ]
      by_cases e : exponent K j = r
      · subst r
        rw [if_pos rfl,if_pos rfl,ht]
      · rw [if_neg e,if_neg (by omega),add_zero,tab r hr]

private def initScatter : List Prim :=
  [.bin 20 .add 9 9,.bin 21 .sub 24 1]

private def scatterBody := Cmd.seq exponentCmd scatterOne

def scatter := Cmd.seq (straight initScatter) (rangeLoop 20 21 1 scatterBody)

theorem scatter_correct {n K d a b x y : ℕ} (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data) {v : Vec (2*K) d → ZMod (radix P n)}
    (hk : 2≤K) (space : 4*((2*K)^d)^3+2<radix P n) (base : Base n s)
    (ra : s.reg 22 = a) (rb : s.reg 23 = b) (rl : s.reg 24 = (2*K)^d)
    (r25 : s.reg 25=2*K) (r26 : s.reg 26=K) (r27 : s.reg 27=d)
    (r28 : s.reg 28=scale K ^ d) (r29 : s.reg 29=2*K^d)
    (ha : a+(2*K)^d < radix P n) (hb : b+2*K^d < radix P n)
    (sep : Apart a ((2*K)^d) b (2*K^d)) (hv : At P n s a v)
    (hc : ∀ j, (v j).val / scale K ^ d = coeff K x y j)
    (empty : ∀ r < 2*K^d, s.mem (b+r) = 0) :
    ∃ t ≤ (30*(d+1)+12)*(2*K)^d + 4, ∃ z, Exec P X Y tape scatter s t z ∧
      Stable s z 21 ∧ Frame s z b (2*K^d) ∧
      ∀ r < 2*K^d, z.mem (b+r) = Fast.bucket K d x y ((2*K)^d) r := by
  let p := calculate P X Y tape s initScatter
  have first : Exec P X Y tape (straight initScatter) s 2 p := straight_exec P X Y _ _ _
  have stable : Stable s p 21 := by
    intro j hj
    simp only [p,initScatter,calculate,Prim.eval,Data.write,show j ≠ 20 by omega,
      show j ≠ 21 by omega,if_false]
  have hpos : 0 < (2*K)^d := Nat.pow_pos (by omega)
  have dec : ((2*K)^d+radix P n-1) % radix P n = (2*K)^d-1 := by
    rw [show (2*K)^d+radix P n-1 = radix P n+((2*K)^d-1) by omega,Nat.add_mod_left,
      Nat.mod_eq_of_lt (by omega)]
  have pp : p.reg 20=0 ∧ p.reg 21=(2*K)^d-1 := by
    simp (config := {decide := true}) only [p,initScatter,calculate,Prim.eval,Data.write,Op.eval,
      if_false,if_true,base.2.1,base.2.2,rl,add_zero,dec,Nat.zero_mod,and_self]
  let I (i : ℕ) (q : Data) := Stable s q 21 ∧ Frame s q b (2*K^d) ∧
    ∀ r < 2*K^d, q.mem (b+r) = Fast.bucket K d x y i r
  have init : I 0 p := by
    refine ⟨stable,fun _ _ => rfl,?_⟩
    intro r hr
    rw [bucket_zero]
    exact empty r hr
  have next (i : ℕ) (hi : i<(2*K)^d) (q : Data) (w : ℕ → Fin (radix P n))
      (q20 : q.reg 20=0+i) (q21 : q.reg 21=0+(2*K)^d-1) (q1 : q.reg 1=1) (inv : I i q) :
      ∃ t z, Exec P X Y w scatterBody q t z ∧ 0 ≤ t ∧ t ≤ 30*(d+1)+9 ∧
        z.reg 20=0+i ∧ z.reg 21=0+(2*K)^d-1 ∧ z.reg 1=1 ∧
        I (i+1) (z.write (radix P n) 20 (0+i+1)) := by
    obtain ⟨keep,frame,tab⟩ := inv
    let j : Vec (2*K) d := finFunctionFinEquiv.symm ⟨i,hi⟩
    have aj : address j=i := addr_eq hi
    obtain ⟨t,ht,w',ex,mem,km,re,_⟩ :=
      exponent_correct P X Y w q j hk space (base_keep base keep) (by omega)
        ((keep 25 (by decide)).trans r25) ((keep 26 (by decide)).trans r26)
        ((keep 27 (by decide)).trans r27)
    have ks : Stable s w' 21 := fun k h => (km k (by omega)).trans (keep k h)
    have read : w'.mem (a+address j) = (v j).val := by
      rw [mem]
      exact At.move hv frame sep j
    obtain ⟨u,hu,z,act,zk,zf,zt⟩ := scatterOne_ok P X Y (dropTape w t) w' j
      (x := x) (y := y) space re ((km 20 (by decide)).trans (by omega))
      ((ks 22 (by decide)).trans ra) ((ks 23 (by decide)).trans rb)
      ((ks 28 (by decide)).trans r28) ((ks 29 (by decide)).trans r29)
      ha hb (by rw [read]; exact ZMod.val_lt _) (by rw [read]; exact hc j)
      (by rw [mem,aj]; exact tab)
    have kq : Stable q z 19 := fun k h => (zk k h).trans (km k h)
    refine ⟨_,z,.seq ex act,Nat.zero_le _,by omega,(kq 20 (by decide)).trans q20,
      (kq 21 (by decide)).trans q21,(kq 1 (by decide)).trans q1,?_,?_,?_⟩
    · intro k h
      simp only [Data.write,if_neg (show k ≠ 20 by omega)]
      exact (kq k (by omega)).trans (keep k h)
    · intro k h
      change z.mem k = s.mem k
      rw [zf k h,mem,frame k h]
    · rw [aj] at zt
      exact zt
  obtain ⟨t,z,run,_,bound,_,_,_,keep,frame,arr⟩ :=
    exec_range_bounds P X Y (dropTape tape 2) p scatterBody I (fun _ => 0) (fun _ => 30*(d+1)+9)
      (cur := 20) (last := 21) (one := 1) (base := 0) (m := (2*K)^d)
      (by decide) (by decide) (by omega) (by omega) pp.1 (by rw [zero_add]; exact pp.2)
      ((stable 1 (by decide)).trans base.2.1) init next
  rw [rangeCost_const,Nat.add_assoc (30*(d+1)) 9 3] at bound
  change t ≤ (30*(d+1)+12)*(2*K)^d + 2 at bound
  exact ⟨2+t,by omega,z,.seq first run,keep,frame,arr⟩

end XYSort.RAM.FM

namespace XYSort.RAM.FM
open XYSort.Fast MS _root_.XYSort.RAM.Count Finset

def emptyOut := descend 29 (straight [.bin 3 .add 23 2,.store 3 9])

theorem empty_correct {n b m : ℕ} (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data) (base : Base n s)
    (rb : s.reg 23 = b) (rm : s.reg 29 = m) (fit : b+m < radix P n) :
    ∃ z, Exec P X Y tape emptyOut s (5*m+3) z ∧ Stable s z 21 ∧
      Frame s z b m ∧ ∀ i < m, z.mem (b+i) = 0 := by
  let I (i : ℕ) (mem : ℕ → ℕ) :=
    (∀ j, j < b ∨ b+m ≤ j → mem j = s.mem j) ∧
    (∀ j, i ≤ j → j < m → mem (b+j) = 0)
  have init : I m s.mem := ⟨fun _ _ => rfl,fun _ _ _ => by omega⟩
  let ps : List Prim := [.bin 3 .add 23 2,.store 3 9]
  have step (i : ℕ) (hi : i < m) (v : Data) (u : ℕ → Fin (radix P n))
      (vi : v.reg 2 = i) (keep : Stable s v 21) (inv : I (i+1) v.mem) :
      ∃ z, Exec P X Y u (straight ps) v 2 z ∧ z.reg 2 = i ∧
        Stable v z 21 ∧ I i z.mem := by
    let z := calculate P X Y u v ps
    have write (j : ℕ) : z.mem j = if j = b+i then 0 else v.mem j := by
      simp (config := {decide := true}) only [z,ps,calculate,Prim.eval,Data.store,Data.write,
        Op.eval,if_false,if_true,(keep 23 (by decide)).trans rb,(keep 9 (by decide)).trans base.2.2,
        vi,Nat.mod_eq_of_lt (show b+i < radix P n by omega)]
    refine ⟨z,straight_exec P X Y ps u v,vi,?_,?_,?_⟩
    · intro j hj
      exact if_neg (by omega)
    · intro j hj
      rw [write,if_neg (by omega),inv.1 _ hj]
    · intro j hj h
      rw [write]
      split
      · rfl
      · exact inv.2 j (by omega) h
  obtain ⟨z,run,keep,frame,arr⟩ := exec_descend P X Y tape s 29 m
    (straight ps) 2 I base.2.1 base.2.2 rm (by omega) init step
  exact ⟨z,run,keep,frame,fun i hi => arr i (Nat.zero_le _) hi⟩

private def startCarry : List Prim :=
  [.bin 2 .add 23 9,.bin 3 .add 23 29,.bin 3 .sub 3 1,.bin 4 .add 9 9,.bin 7 .add 1 1]

private def carryOne : List Prim :=
  [.load 5 2,.bin 5 .add 4 5,.bin 6 .rem 5 7,.store 2 6,.bin 4 .div 5 7]

def carry := Cmd.seq (straight startCarry) (rangeLoop 2 3 1 (straight carryOne))

theorem carry_correct {n b m v L : ℕ} (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data) (f : ℕ → ℕ) (base : Base n s)
    (rb : s.reg 23 = b) (rm : s.reg 29 = m) (pos : 0 < m) (fit : b+m < radix P n)
    (space : 2*L+2 < radix P n) (bound : ∀ i, f i ≤ L)
    (total : ∑ i ∈ range m, f i * 2^i = v) (tab : ∀ i < m, s.mem (b+i) = f i) :
    ∃ z, Exec P X Y tape carry s (5+(8*m+2)) z ∧ Stable s z 21 ∧
      Frame s z b m ∧ ∀ i < m, z.mem (b+i) = v/2^i%2 := by
  let a := calculate P X Y tape s startCarry
  have first : Exec P X Y tape (straight startCarry) s 5 a := straight_exec P X Y _ _ _
  have stable : Stable s a 21 := by
    intro j hj
    simp only [a,startCarry,calculate,Prim.eval,Data.write,show j ≠ 2 by omega,show j ≠ 3 by omega,
      show j ≠ 4 by omega,show j ≠ 7 by omega,if_false]
  have dec : (b+m+radix P n-1) % radix P n = b+m-1 := by
    rw [show b+m+radix P n-1 = radix P n+(b+m-1) by omega,Nat.add_mod_left,
      Nat.mod_eq_of_lt (by omega)]
  have h2 : 2 < radix P n := by omega
  have aa : a.reg 2=b ∧ a.reg 3=b+m-1 ∧ a.reg 4=0 ∧ a.reg 7=2 := by
    simp (config := {decide := true}) only [a,startCarry,calculate,Prim.eval,Data.write,Op.eval,
      if_false,if_true,base.2.1,base.2.2,rb,rm,add_zero,Nat.mod_eq_of_lt (show b<radix P n by omega),
      Nat.mod_eq_of_lt fit,dec,show 1+1=2 by rfl,Nat.mod_eq_of_lt h2,Nat.zero_mod,and_self]
  let I (i : ℕ) (p : Data) := Stable s p 21 ∧ Frame s p b i ∧ p.reg 7=2 ∧
    p.reg 4 ≤ L ∧ v/2^i=p.reg 4 + tailValue f m i ∧
    ∀ j < i, p.mem (b+j) = v/2^j%2
  have init : I 0 a := by
    refine ⟨stable,fun _ _ => rfl,aa.2.2.2,by rw [aa.2.2.1]; omega,?_,fun _ h => by omega⟩
    simp [tailValue,aa.2.2.1,total]
  have next (i : ℕ) (hi : i<m) (p : Data) (w : ℕ → Fin (radix P n))
      (p2 : p.reg 2=b+i) (p3 : p.reg 3=b+m-1) (p1 : p.reg 1=1) (inv : I i p) :
      ∃ z, Exec P X Y w (straight carryOne) p 5 z ∧ z.reg 2=b+i ∧ z.reg 3=b+m-1 ∧
        z.reg 1=1 ∧ I (i+1) (z.write (radix P n) 2 (b+i+1)) := by
    obtain ⟨keep,frame,p7,p4,eq,bits⟩ := inv
    have read : p.mem (b+i) = f i := (frame _ (Or.inr le_rfl)).trans (tab i hi)
    have fi := bound i
    have hval : f i < radix P n := by omega
    have hsum : p.reg 4 + f i < radix P n := by omega
    have hdiv : (p.reg 4 + f i) / 2 < radix P n := by omega
    have hmod : v/2^i % 2 < radix P n := by omega
    obtain ⟨bit,cont⟩ := tailValue_step hi eq
    let z := calculate P X Y w p carryOne
    have update : z.reg 4 = (p.reg 4 + f i)/2 ∧
        ∀ j, z.mem j = if j = b+i then v/2^i%2 else p.mem j := by
      simp (config := {decide := true}) only [z,carryOne,calculate,Prim.eval,Data.write,Op.eval,
        Data.store,if_false,if_true,p2,p7,read,Nat.mod_eq_of_lt hval,Nat.mod_eq_of_lt hsum,
        Nat.mod_eq_of_lt hdiv,Nat.mod_eq_of_lt hmod,bit,forall_const, and_self]
    refine ⟨z,straight_exec P X Y carryOne w p,p2,p3,p1,?_,?_,p7,?_,?_,?_⟩
    · intro j hj
      simp only [z,carryOne,calculate,Prim.eval,Data.write,Data.store,show j ≠ 2 by omega,
        show j ≠ 4 by omega,show j ≠ 5 by omega,show j ≠ 6 by omega,if_false,keep j hj]
    · intro j hj
      change z.mem j = s.mem j
      rw [update.2,if_neg (by omega),frame _ (by omega)]
    · change z.reg 4 ≤ L
      rw [update.1]; omega
    · change _ = z.reg 4 + _
      rw [update.1,cont]
    · intro j hj
      change z.mem (b+j) = _
      rw [update.2]
      split
      · rw [show j=i by omega]
      · exact bits j (by omega)
  obtain ⟨z,run,_,_,_,keep,frame,_,_,_,arr⟩ :=
    exec_range P X Y (dropTape tape 5) a (straight carryOne) I 5 (cur := 2) (last := 3)
      (one := 1) (base := b) (m := m) (by decide) (by decide) (by omega) fit
      aa.1 aa.2.1 ((stable 1 (by decide)).trans base.2.1) init next
  exact ⟨z,.seq first run,keep,frame,arr⟩

end XYSort.RAM.FM

namespace XYSort.RAM.FM
open XYSort.Fast MS

def repack := Cmd.seq emptyOut (.seq scatter carry)

theorem repack_correct {n K d a b x y : ℕ} (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data) {v : Vec (2*K) d → ZMod (radix P n)}
    (hk : 2≤K) (space : 4*((2*K)^d)^3+2<radix P n) (base : Base n s)
    (ra : s.reg 22 = a) (rb : s.reg 23 = b) (rl : s.reg 24 = (2*K)^d)
    (r25 : s.reg 25=2*K) (r26 : s.reg 26=K) (r27 : s.reg 27=d)
    (r28 : s.reg 28=scale K ^ d) (r29 : s.reg 29=2*K^d)
    (ha : a+(2*K)^d < radix P n) (hb : b+2*K^d < radix P n)
    (sep : Apart a ((2*K)^d) b (2*K^d))
    (hx : x < 2^(K^d)) (hy : y < 2^(K^d)) (hv : At P n s a v)
    (hc : ∀ j, (v j).val / scale K ^ d = coeff K x y j) :
    ∃ t ≤ 100*(d+1)*(2*K)^d, ∃ z, Exec P X Y tape repack s t z ∧ Stable s z 21 ∧
      Frame s z b (2*K^d) ∧ ∀ i < 2*K^d, z.mem (b+i) = x*y/2^i%2 := by
  have hp : 0 < K^d := Nat.pow_pos (by omega)
  obtain ⟨p,first,pk,pf,zeros⟩ := empty_correct P X Y tape s base rb r29 hb
  let w := dropTape tape (5*(2*K^d)+3)
  obtain ⟨u,hu,q,second,qk,qf,buckets⟩ :=
    scatter_correct P X Y w p hk space (base_keep base pk)
      ((pk 22 (by decide)).trans ra) ((pk 23 (by decide)).trans rb)
      ((pk 24 (by decide)).trans rl) ((pk 25 (by decide)).trans r25)
      ((pk 26 (by decide)).trans r26) ((pk 27 (by decide)).trans r27)
      ((pk 28 (by decide)).trans r28) ((pk 29 (by decide)).trans r29)
      ha hb sep (hv.move pf sep) hc zeros
  have ks : Stable s q 21 := fun i h => (qk i h).trans (pk i h)
  obtain ⟨z,last,zk,zf,bits⟩ :=
    carry_correct P X Y (dropTape w u) q (Fast.bucket K d x y ((2*K)^d)) (base_keep base ks)
      ((ks 23 (by decide)).trans rb) ((ks 29 (by decide)).trans r29) (by omega) hb
      (L := ((2*K)^d)^3) (by omega) (bucket_le _ _ _ _ _) (bucket_sum hx hy) buckets
  refine ⟨_,?_,z,.seq first (.seq second last),fun i h => (zk i h).trans (ks i h),
    fun i h => (zf i h).trans ((qf i h).trans (pf i h)),bits⟩
  have h1 := Nat.pow_le_pow_left (show K≤2*K by omega) d
  have h2 : (2*K)^d ≤ (d+1)*(2*K)^d := Nat.le_mul_of_pos_left _ (by omega)
  rw [Nat.add_mul, Nat.mul_assoc 30] at hu
  rw [Nat.mul_assoc 100]
  omega

end XYSort.RAM.FM

namespace XYSort.RAM.FM
open XYSort.Fast MS
variable {n K d a b x y : ℕ} (P : Program) (X Y : Fin n → ℝ)
  (tape : ℕ → Fin (radix P n)) (s : Data)

def padArgs (src dst : ℕ) : List Prim :=
  [.bin 22 .add src 9,.bin 23 .add dst 9,.bin 24 .add 33 9,
   .bin 25 .add 34 9,.bin 26 .add 47 9,.bin 27 .add 35 9]

def repackArgs : List Prim :=
  [.bin 22 .add 30 9,.bin 23 .add 46 9,.bin 24 .add 33 9,
   .bin 25 .add 34 9,.bin 26 .add 47 9,.bin 27 .add 35 9,
   .bin 28 .add 43 9,.bin 29 .add 44 9]

def runPad (src dst : ℕ) := Cmd.seq (straight (padArgs src dst)) padCmd
def runRepack := Cmd.seq (straight repackArgs) repack

theorem runPad_correct {src dst : ℕ} (_hs : 38<src) (hd : 29<dst)
    (base : Base n s) (ra : s.reg src=a) (rb : s.reg dst=b)
    (rl : s.reg 33=(2*K)^d) (rr : s.reg 34=2*K) (rd : s.reg 35=d) (rk : s.reg 47=K)
    (hk : 2≤K) (dd : 0<d) (space : 4*((2*K)^d)^3+2<radix P n)
    (af : a+K^d<radix P n) (bf : b+(2*K)^d<radix P n)
    (sep : Apart a (K^d) b ((2*K)^d)) (bits : ∀ j<K^d, s.mem (a+j)=x/2^j%2) :
    ∃ u ≤ 70*(d+1)*((2*K)^d), ∃ z, Exec P X Y tape (runPad src dst) s u z ∧
      Stable s z 29 ∧ Frame s z b ((2*K)^d) ∧
      At P n z b (fun i : Vec (2*K) d => (source K x i : ZMod (radix P n))) := by
  let p := calculate P X Y tape s (padArgs src dst)
  have keep : Stable s p 29 := by
    intro i hi
    simp only [p,calculate,padArgs,Prim.eval,Data.write,show i ≠ 22 by omega,
      show i ≠ 23 by omega,show i ≠ 24 by omega,show i ≠ 25 by omega,show i ≠ 26 by omega,
      show i ≠ 27 by omega,if_false]
  obtain ⟨size,df,_⟩ := axis_room hk space
  have le := Nat.le_self_pow (show d≠0 by omega) (2*K)
  have regs : p.reg 22=a ∧ p.reg 23=b ∧ p.reg 24=(2*K)^d ∧ p.reg 25=2*K ∧
      p.reg 26=K ∧ p.reg 27=d := by
    simp (config := {decide := true}) only [p,calculate,padArgs,Prim.eval,Data.write,Op.eval,
      if_false,if_true,ra,rb,rl,rr,rd,rk,base.2.2,Nat.add_zero,show dst≠22 by omega,
      Nat.mod_eq_of_lt (show a<radix P n by omega),Nat.mod_eq_of_lt (show b<radix P n by omega),
      Nat.mod_eq_of_lt (show (2*K)^d<radix P n by omega),Nat.mod_eq_of_lt (show 2*K<radix P n by omega),
      Nat.mod_eq_of_lt (show K<radix P n by omega),Nat.mod_eq_of_lt (show d<radix P n by omega),and_self]
  obtain ⟨pa,pb,pl,pr,pk,pd⟩ := regs
  obtain ⟨u,hu,z,run,stay,frame,out⟩ := pad_correct P X Y (dropTape tape 6) p a b x
    hk space af bf sep (base_keep base keep) pa pb pl pr pk pd bits
  refine ⟨6+u,?_,z,.seq (straight_exec P X Y (padArgs src dst) tape s) run,
    fun i hi => (stay i hi).trans (keep i hi),frame,out⟩
  have h : 0 < (d+1)*(2*K)^d := Nat.mul_pos (by omega) (by omega)
  rw [Nat.mul_assoc 60] at hu
  rw [Nat.mul_assoc 70]; omega

theorem runRepack_correct {v : Vec (2*K) d → ZMod (radix P n)}
    (hk : 2≤K) (dd : 0<d) (space : 4*((2*K)^d)^3+2<radix P n)
    (scale_fit : scale K^d < radix P n) (base : Base n s)
    (ra : s.reg 30 = a) (rb : s.reg 46 = b) (rl : s.reg 33 = (2*K)^d)
    (r25 : s.reg 34=2*K) (r26 : s.reg 47=K) (r27 : s.reg 35=d)
    (r28 : s.reg 43=scale K ^ d) (r29 : s.reg 44=2*K^d)
    (ha : a+(2*K)^d < radix P n) (hb : b+2*K^d < radix P n)
    (sep : Apart a ((2*K)^d) b (2*K^d))
    (hx : x < 2^(K^d)) (hy : y < 2^(K^d)) (hv : At P n s a v)
    (hc : ∀ j, (v j).val / scale K ^ d = coeff K x y j) :
    ∃ t ≤ 110*(d+1)*(2*K)^d, ∃ z, Exec P X Y tape runRepack s t z ∧ Stable s z 29 ∧
      Frame s z b (2*K^d) ∧ ∀ i < 2*K^d, z.mem (b+i) = x*y/2^i%2 := by
  let p := calculate P X Y tape s repackArgs
  have keep : Stable s p 29 := by
    intro i hi
    simp only [p,calculate,repackArgs,Prim.eval,Data.write,show i ≠ 22 by omega,
      show i ≠ 23 by omega,show i ≠ 24 by omega,show i ≠ 25 by omega,show i ≠ 26 by omega,
      show i ≠ 27 by omega,show i ≠ 28 by omega,show i ≠ 29 by omega,if_false]
  obtain ⟨size,df,_⟩ := axis_room hk space
  have le := Nat.le_self_pow (show d≠0 by omega) (2*K)
  have regs : p.reg 22=a ∧ p.reg 23=b ∧ p.reg 24=(2*K)^d ∧ p.reg 25=2*K ∧
      p.reg 26=K ∧ p.reg 27=d ∧ p.reg 28=scale K^d ∧ p.reg 29=2*K^d := by
    simp (config := {decide := true}) only [p,calculate,repackArgs,Prim.eval,Data.write,Op.eval,
      if_false,if_true,ra,rb,rl,r25,r26,r27,r28,r29,base.2.2,Nat.add_zero,
      Nat.mod_eq_of_lt (show a<radix P n by omega),Nat.mod_eq_of_lt (show b<radix P n by omega),
      Nat.mod_eq_of_lt (show (2*K)^d<radix P n by omega),Nat.mod_eq_of_lt (show 2*K<radix P n by omega),
      Nat.mod_eq_of_lt (show K<radix P n by omega),Nat.mod_eq_of_lt (show d<radix P n by omega),
      Nat.mod_eq_of_lt scale_fit,Nat.mod_eq_of_lt (show 2*K^d<radix P n by omega),and_self]
  obtain ⟨pa,pb,pl,pr,pk,pd,ps,pm⟩ := regs
  obtain ⟨u,hu,z,run,stay,frame,out⟩ := repack_correct P X Y (dropTape tape 8) p
    hk space (base_keep base keep) pa pb pl pr pk pd ps pm ha hb sep hx hy hv hc
  refine ⟨8+u,?_,z,.seq (straight_exec P X Y repackArgs tape s) run,
    fun i hi => (stay i (by omega)).trans (keep i hi),frame,out⟩
  have h : 0 < (d+1)*(2*K)^d := Nat.mul_pos (by omega) (by omega)
  rw [Nat.mul_assoc 100] at hu
  rw [Nat.mul_assoc 110]; omega

end XYSort.RAM.FM

namespace XYSort.RAM.FM
open XYSort.Fast MS

def DisjointMul (K d a u b c e : ℕ) : Prop :=
  Apart a (3*(2*K)^d) u (2*((2*K)*(2*K))) ∧
  Apart a (3*(2*K)^d) b (K^d) ∧ Apart a (3*(2*K)^d) c (K^d) ∧
  Apart a (3*(2*K)^d) e (2*K^d) ∧
  Apart u (2*((2*K)*(2*K))) b (K^d) ∧ Apart u (2*((2*K)*(2*K))) c (K^d)

def MulSpec (K : ℕ) (cmd : Cmd) : Prop :=
  ∀ {n d a u x y b c e : ℕ} (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data),
    2≤K → 0<d → 4*((2*K)^d)^3+2<radix P n →
    scale K ^ d * ((2*K)^d)^2 < radix P n →
    a+3*(2*K)^d < radix P n → u+2*((2*K)*(2*K)) < radix P n →
    b+K^d < radix P n → c+K^d < radix P n → e+2*K^d < radix P n →
    Base n s → s.reg 30=a → s.reg 35=d → s.reg 36=u →
    s.reg 39=b → s.reg 45=c → s.reg 46=e →
    DisjointMul K d a u b c e → x < 2^(K^d) → y < 2^(K^d) →
    (∀ j<K^d, s.mem (b+j)=x/2^j%2) → (∀ j<K^d, s.mem (c+j)=y/2^j%2) →
    ∃ t ≤ (100*K*K+1000)*(d+1)*(2*K)^d, ∃ z,
      Exec P X Y tape cmd s t z ∧ Stable s z 47 ∧
      (∀ k, (k<a ∨ a+3*(2*K)^d≤k) → (k<u ∨ u+2*((2*K)*(2*K))≤k) →
        (k<e ∨ e+2*K^d≤k) → z.mem k=s.mem k) ∧
      ∀ i < 2*K^d, z.mem (e+i) = x*y/2^i%2

end XYSort.RAM.FM

namespace XYSort.RAM.FM
open XYSort.Fast MS
variable {n R K d a u x y b c : ℕ} (P : Program) (X Y : Fin n → ℝ)
  (tape : ℕ → Fin (radix P n)) (s : Data)

noncomputable def put (src : ℕ) (M : Mat R ℤ) :=
  Cmd.seq (.bin 22 .add src 9) (install M)
noncomputable def tables (K : ℕ) := Cmd.seq (put 36 (forward K)) (put 38 (back K))

theorem put_correct {src : ℕ} (M : Mat R ℤ)
    (base : Base n s) (ra : s.reg src=a) (ha : a+R*R < radix P n) :
    ∃ t ≤ 10*R*R+2, ∃ z, Exec P X Y tape (put src M) s t z ∧ Stable s z 29 ∧
      Frame s z a (R*R) ∧ Table P n z a (fun i j => (M i j : ZMod (radix P n))) := by
  let p := s.write (radix P n) 22 (s.reg src+s.reg 9)
  have ex : Exec P X Y tape (.bin 22 .add src 9) s 1 p := .prim _
  have k : Stable s p 29 := fun i hi => if_neg (by omega)
  have reg : p.reg 22=a := by
    change (s.reg src+s.reg 9)%radix P n=_
    rw [ra,base.2.2,Nat.add_zero,Nat.mod_eq_of_lt (by omega)]
  obtain ⟨t,ht,z,run,keep,fr,out⟩ := install_correct P X Y (dropTape tape 1) p M
    (base_keep base k) reg ha
  exact ⟨1+t,by omega,z,.seq ex run,fun i hi => (keep i (by omega)).trans (k i hi),fr,out⟩

theorem tables_correct {K : ℕ}
    (base : Base n s) (ru : s.reg 36=u) (rw : s.reg 38=u+(2*K)*(2*K))
    (hu : u+2*((2*K)*(2*K)) < radix P n) :
    ∃ t ≤ 80*K*K+4, ∃ z, Exec P X Y tape (tables K) s t z ∧ Stable s z 29 ∧
      Frame s z u (2*((2*K)*(2*K))) ∧
      Table P n z u (fun i j => (forward K i j : ZMod (radix P n))) ∧
      Table P n z (u+(2*K)*(2*K)) (fun i j => (back K i j : ZMod (radix P n))) := by
  obtain ⟨t,ht,p,r₁,k₁,f₁,o₁⟩ := put_correct P X Y tape s (forward K) base ru (by omega)
  obtain ⟨l,hl,z,r₂,k₂,f₂,o₂⟩ := put_correct P X Y (dropTape tape t) p (back K)
    (base_keep base k₁) ((k₁ 38 (by decide)).trans rw) (by omega)
  refine ⟨t+l,?_,z,.seq r₁ r₂,fun i hi => (k₂ i hi).trans (k₁ i hi),
    fun i hi => (f₂ i (by omega)).trans (f₁ i (by omega)),o₁.move f₂ (.inl le_rfl),o₂⟩
  rw [show 80*K*K+4=(10*(2*K)*(2*K)+2)+(10*(2*K)*(2*K)+2) by ring]
  exact Nat.add_le_add ht hl

def pads := Cmd.seq (runPad 39 30) (runPad 45 31)

theorem pads_correct
    (hk : 2≤K) (dd : 0<d) (space : 4*((2*K)^d)^3+2<radix P n)
    (ha : a+3*(2*K)^d < radix P n) (hb : b+K^d < radix P n) (hc : c+K^d < radix P n)
    (base : Base n s) (ra : s.reg 30=a) (ra' : s.reg 31=a+(2*K)^d)
    (rl : s.reg 33=(2*K)^d) (rr : s.reg 34=2*K) (rd : s.reg 35=d)
    (rb : s.reg 39=b) (rc : s.reg 45=c) (rk : s.reg 47=K)
    (ab : Apart a (3*(2*K)^d) b (K^d)) (ac : Apart a (3*(2*K)^d) c (K^d))
    (vx : ∀ j<K^d, s.mem (b+j)=x/2^j%2) (vy : ∀ j<K^d, s.mem (c+j)=y/2^j%2) :
    ∃ t ≤ 140*(d+1)*(2*K)^d, ∃ z, Exec P X Y tape pads s t z ∧ Stable s z 29 ∧
      Frame s z a (3*(2*K)^d) ∧
      At P n z a (fun i : Vec (2*K) d => (source K x i : ZMod (radix P n))) ∧
      At P n z (a+(2*K)^d) (fun i : Vec (2*K) d => (source K y i : ZMod (radix P n))) := by
  unfold Apart at ab ac
  obtain ⟨t,ht,p,r₁,k₁,f₁,o₁⟩ := runPad_correct P X Y tape s (src:=39) (dst:=30)
    (by decide) (by decide) base rb ra rl rr rd rk hk dd space hb (by omega)
    (by unfold Apart; omega) vx
  obtain ⟨l,hl,z,r₂,k₂,f₂,o₂⟩ := runPad_correct P X Y (dropTape tape t) p (src:=45) (dst:=31)
    (by decide) (by decide) (base_keep base k₁) ((k₁ 45 (by decide)).trans rc)
    ((k₁ 31 (by decide)).trans ra') ((k₁ 33 (by decide)).trans rl)
    ((k₁ 34 (by decide)).trans rr) ((k₁ 35 (by decide)).trans rd)
    ((k₁ 47 (by decide)).trans rk) hk dd space hc (by omega) (by unfold Apart; omega)
    (x:=y) (fun j hj => (f₁ (c+j) (by omega)).trans (vy j hj))
  refine ⟨t+l,?_,z,.seq r₁ r₂,fun i hi => (k₂ i hi).trans (k₁ i hi),
    fun i hi => (f₂ i (by omega)).trans (f₁ i (by omega)),o₁.move f₂ (.inl le_rfl),o₂⟩
  rw [show 140*(d+1)*(2*K)^d=70*(d+1)*(2*K)^d+70*(d+1)*(2*K)^d by ring]
  exact Nat.add_le_add ht hl

end XYSort.RAM.FM

namespace XYSort.RAM.FM
open XYSort.Fast MS

def body := Cmd.seq pads (.seq kernel runRepack)

theorem body_correct {n K d a u x y b c e : ℕ} (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data)
    (hk : 2≤K) (dd : 0<d) (space : 4*((2*K)^d)^3+2<radix P n)
    (room : scale K ^ d * ((2*K)^d)^2 < radix P n)
    (ha : a+3*(2*K)^d < radix P n) (hu : u+2*((2*K)*(2*K)) < radix P n)
    (hb : b+K^d < radix P n) (hc : c+K^d < radix P n) (he : e+2*K^d < radix P n)
    (base : Base n s) (ra : s.reg 30=a) (rd : s.reg 35=d) (ru : s.reg 36=u)
    (rb : s.reg 39=b) (rc : s.reg 45=c) (re : s.reg 46=e)
    (r31 : s.reg 31=a+(2*K)^d) (r32 : s.reg 32=a+2*(2*K)^d)
    (r33 : s.reg 33=(2*K)^d) (r34 : s.reg 34=2*K)
    (r37 : s.reg 37=u) (r38 : s.reg 38=u+(2*K)*(2*K))
    (r43 : s.reg 43=scale K^d) (r44 : s.reg 44=2*K^d) (r47 : s.reg 47=K)
    (tU : Table P n s u (fun i j => (forward K i j : ZMod (radix P n))))
    (tW : Table P n s (u+(2*K)*(2*K)) (fun i j => (back K i j : ZMod (radix P n))))
    (sep : DisjointMul K d a u b c e)
    (hx : x < 2^(K^d)) (hy : y < 2^(K^d))
    (vx : ∀ j<K^d, s.mem (b+j)=x/2^j%2) (vy : ∀ j<K^d, s.mem (c+j)=y/2^j%2) :
    ∃ t ≤ (60*K+450)*(d+1)*(2*K)^d, ∃ z,
      Exec P X Y tape body s t z ∧ Stable s z 29 ∧
      (∀ k, (k<a ∨ a+3*(2*K)^d≤k) → (k<e ∨ e+2*K^d≤k) → z.mem k=s.mem k) ∧
      ∀ i < 2*K^d, z.mem (e+i) = x*y/2^i%2 := by
  obtain ⟨au,ab,ac,ae,_⟩ := sep
  obtain ⟨t,ht,p,r₁,k₁,f₁,v₁,v₂⟩ := pads_correct P X Y tape s hk dd space ha hb hc
    base ra r31 r33 r34 rd rb rc r47 ab ac vx vy
  have U : Apart u ((2*K)*(2*K)) a (3*(2*K)^d) := by unfold Apart at *; omega
  have W : Apart (u+(2*K)*(2*K)) ((2*K)*(2*K)) a (3*(2*K)^d) := by unfold Apart at *; omega
  have af : u+(2*K)*(2*K) < radix P n := by omega
  have fit : d < radix P n := Nat.lt_of_succ_lt (axis_room hk space).2.1
  obtain ⟨l,hl,q,r₂,k₂,f₂,arr⟩ := kernel_correct P X Y (dropTape tape t) p
    (base_keep base k₁) ((k₁ 30 (by decide)).trans ra) ((k₁ 31 (by decide)).trans r31)
    ((k₁ 32 (by decide)).trans r32) ((k₁ 33 (by decide)).trans r33)
    ((k₁ 34 (by decide)).trans r34) ((k₁ 35 (by decide)).trans rd)
    ((k₁ 36 (by decide)).trans ru) ((k₁ 37 (by decide)).trans r37) ((k₁ 38 (by decide)).trans r38)
    (by omega) dd fit ha af af (by omega) U U W v₁ v₂ (tU.move f₁ U) (tU.move f₁ U) (tW.move f₁ W)
  have g : Stable s q 29 := fun i hi => (k₂ i hi).trans (k₁ i hi)
  have sf : scale K ^ d < radix P n := (Nat.le_mul_of_pos_right _ (by positivity)).trans_lt room
  obtain ⟨m,hm,z,r₃,k₃,f₃,out⟩ := runRepack_correct P X Y (dropTape (dropTape tape t) l) q
    hk dd space sf (base_keep base g) ((g 30 (by decide)).trans ra) ((g 46 (by decide)).trans re)
    ((g 33 (by decide)).trans r33) ((g 34 (by decide)).trans r34) ((g 47 (by decide)).trans r47)
    ((g 35 (by decide)).trans rd) ((g 43 (by decide)).trans r43) ((g 44 (by decide)).trans r44)
    (by omega) he (by unfold Apart at *; omega) hx hy arr (fun j => restore K x y j room)
  refine ⟨t+(l+m),?_,z,.seq r₁ (.seq r₂ r₃),fun i hi => (k₃ i hi).trans (g i hi),
    fun i ai ei => (f₃ i ei).trans ((f₂ i ai).trans (f₁ i ai)),out⟩
  exact (Nat.add_le_add ht (Nat.add_le_add hl hm)).trans_eq (by ring)

end XYSort.RAM.FM

namespace XYSort.RAM.FM
open XYSort.Fast MS

def initPowers (K : ℕ) : List Prim :=
  [.const 2 1,.const 3 (scale K),.const 4 1,.const 33 1,.const 34 (2*K),
   .const 43 1,.const 47 K]
def powerStep : List Prim := [.bin 4 .mul 4 47,.bin 33 .mul 33 34,.bin 43 .mul 43 3]
def initOffsets : List Prim :=
  [.bin 31 .add 30 33,.bin 32 .add 31 33,.bin 37 .add 36 9,
   .bin 38 .mul 34 34,.bin 38 .add 36 38,.bin 44 .add 4 4]
def initParams (K : ℕ) : Cmd := .seq (straight (initPowers K))
  (.seq (rangeLoop 2 35 1 (straight powerStep)) (straight initOffsets))

private def Fixed (i : ℕ) : Prop :=
  i<2 ∨ 4 < i ∧ i≠33 ∧ i≠34 ∧ i≠43 ∧ i≠47

set_option maxHeartbeats 1200000 in
theorem initialize_correct {n K d a u : ℕ} (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data)
    (hk : 2≤K) (dd : 0<d) (space : 4*((2*K)^d)^3+2<radix P n)
    (room : scale K ^ d * ((2*K)^d)^2 < radix P n)
    (ha : a+3*(2*K)^d < radix P n) (hu : u+2*((2*K)*(2*K)) < radix P n)
    (base : Base n s) (ra : s.reg 30=a) (rd : s.reg 35=d) (ru : s.reg 36=u) :
    ∃ t ≤ 100*(d+1), ∃ z, Exec P X Y tape (initParams K) s t z ∧ Stable s z 47 ∧
      (∀ i, 30 ≤ i → i≠31 → i≠32 → i≠33 → i≠34 → i≠37 → i≠38 → i≠43 → i≠44 → i≠47 →
        z.reg i=s.reg i) ∧ z.mem=s.mem ∧
      z.reg 31=a+(2*K)^d ∧ z.reg 32=a+2*(2*K)^d ∧ z.reg 33=(2*K)^d ∧ z.reg 34=2*K ∧
      z.reg 37=u ∧ z.reg 38=u+(2*K)*(2*K) ∧ z.reg 43=scale K^d ∧ z.reg 44=2*K^d ∧
      z.reg 47=K := by
  obtain ⟨size,hd,one⟩ := axis_room hk space
  have sfit : scale K ^ d < radix P n := (Nat.le_mul_of_pos_right _ (by positivity)).trans_lt room
  have rfit : 2*K < radix P n := (Nat.le_self_pow dd.ne' _).trans_lt (show (2*K)^d < _ by omega)
  have kfit : K < radix P n := by omega
  have scfit : scale K < radix P n := (Nat.le_self_pow dd.ne' _).trans_lt sfit
  let I := fun (j : ℕ) (w : Data) => w.mem=s.mem ∧ (∀ i, Fixed i → w.reg i=s.reg i) ∧
    w.reg 3=scale K ∧ w.reg 4=K^j ∧ w.reg 33=(2*K)^j ∧ w.reg 34=2*K ∧
    w.reg 43=scale K^j ∧ w.reg 47=K
  let y := calculate P X Y tape s (initPowers K)
  have ey : Exec P X Y tape (straight (initPowers K)) s 7 y := straight_exec P X Y _ _ _
  have sy (i : ℕ) (h : Fixed i) : y.reg i=s.reg i := by
    unfold Fixed at h
    simp only [y,initPowers,calculate,Prim.eval,Data.write,if_false,
      show i≠2 by omega,show i≠3 by omega,show i≠4 by omega,show i≠33 by omega,
      show i≠34 by omega,show i≠43 by omega,show i≠47 by omega]
  have start : I 0 y := by
    refine ⟨rfl,sy,?_⟩
    simp (config := {decide := true}) only [y,initPowers,calculate,Prim.eval,Data.write,
      if_false,if_true,pow_zero,Nat.mod_eq_of_lt one,Nat.mod_eq_of_lt rfit,
      Nat.mod_eq_of_lt kfit,Nat.mod_eq_of_lt scfit,and_self]
  have step (j : ℕ) (hj : j<d) (w : Data) (τ : ℕ → Fin (radix P n))
      (cur : w.reg 2=1+j) (stop : w.reg 35=1+d-1) (unit : w.reg 1=1) (inv : I j w) :
      ∃ v, Exec P X Y τ (straight powerStep) w 3 v ∧ v.reg 2=1+j ∧ v.reg 35=1+d-1 ∧
        v.reg 1=1 ∧ I (j+1) (v.write (radix P n) 2 (1+j+1)) := by
    obtain ⟨mw,sw,w3,w4,w33,w34,w43,w47⟩ := inv
    let v := calculate P X Y τ w powerStep
    have ev : Exec P X Y τ (straight powerStep) w 3 v := straight_exec P X Y powerStep τ w
    have sv (i : ℕ) (h : Fixed i) : v.reg i=w.reg i := by
      unfold Fixed at h
      simp only [v,powerStep,calculate,Prim.eval,Data.write,if_false,show i≠4 by omega,
        show i≠33 by omega,show i≠43 by omega]
    have bp : (2*K)^(j+1)<radix P n :=
      (Nat.pow_le_pow_right (by omega) hj).trans_lt (by omega)
    have kp : K^(j+1)<radix P n :=
      (Nat.pow_le_pow_left (show K≤2*K by omega) _).trans_lt bp
    have sp : scale K^(j+1)<radix P n :=
      (Nat.pow_le_pow_right (scale_pos K) hj).trans_lt sfit
    rw [pow_succ] at bp kp sp
    refine ⟨v,ev,cur,stop,unit,mw,?_,?_⟩
    · intro i hi
      exact (show (v.write (radix P n) 2 (1+j+1)).reg i=v.reg i from
        if_neg (by unfold Fixed at hi; omega)).trans ((sv _ hi).trans (sw _ hi))
    simp (config := {decide := true}) only [v,powerStep,calculate,Prim.eval,Data.write,Op.eval,
      if_false,if_true,w3,w4,w33,w34,w43,w47,Nat.mod_eq_of_lt bp,Nat.mod_eq_of_lt kp,
      Nat.mod_eq_of_lt sp,pow_succ,and_self]
  obtain ⟨v,ev,_,_,_,mv,sv,_,v4,v33,v34,v43,v47⟩ :=
    exec_range (base:=1) (m:=d) (cur:=2) (last:=35) (one:=1) P X Y
      (dropTape tape 7) y (straight powerStep) I 3 (by decide) (by decide)
      (by omega) (by omega) (Nat.mod_eq_of_lt one)
      ((sy _ (by unfold Fixed; omega)).trans (by omega))
      ((sy _ (by unfold Fixed; omega)).trans base.2.1) start step
  let τ := dropTape (dropTape tape 7) ((3+3)*d+2)
  let z := calculate P X Y τ v initOffsets
  have ez : Exec P X Y τ (straight initOffsets) v 6 z := straight_exec P X Y initOffsets τ v
  have sz (i : ℕ) (hi : Fixed i) (h31 : i≠31) (h32 : i≠32) (h37 : i≠37)
      (h38 : i≠38) (h44 : i≠44) : z.reg i=s.reg i := by
    simp only [z,initOffsets,calculate,Prim.eval,Data.write,if_false,h31,h32,h37,h38,h44,sv i hi]
  refine ⟨_,by omega,z,.seq ey (.seq ev ez),?_,?_,mv,?_⟩
  · intro i hi
    apply sz <;> first | (unfold Fixed; omega) | omega
  · intro i hi h31 h32 h33 h34 h37 h38 h43 h44 h47
    exact sz _ (by unfold Fixed; omega) h31 h32 h37 h38 h44
  have v30 := (sv 30 (by unfold Fixed; omega)).trans ra
  have v36 := (sv 36 (by unfold Fixed; omega)).trans ru
  have v9 := (sv 9 (by unfold Fixed; omega)).trans base.2.2
  have kp := Nat.pow_le_pow_left (show K≤2*K by omega) d
  simp (config := {decide := true}) only [z,initOffsets,calculate,Prim.eval,Data.write,Op.eval,
    if_false,if_true,v4,v33,v34,v43,v47,v30,v36,v9,Nat.add_zero,
    Nat.mod_eq_of_lt (show a+(2*K)^d<radix P n by omega),
    Nat.mod_eq_of_lt (show a+(2*K)^d+(2*K)^d<radix P n by omega),
    Nat.mod_eq_of_lt (show u<radix P n by omega),
    Nat.mod_eq_of_lt (show (2*K)*(2*K)<radix P n by omega),
    Nat.mod_eq_of_lt (show u+(2*K)*(2*K)<radix P n by omega),
    Nat.mod_eq_of_lt (show K^d+K^d<radix P n by omega),true_and,and_true]
  omega

end XYSort.RAM.FM

namespace XYSort.RAM.FM
open XYSort.Fast MS

noncomputable def multiply (K : ℕ) :=
  Cmd.seq (initParams K) (.seq (tables K) body)

theorem multiply_cost {K d i j l : ℕ} (hk : 2≤K) (hi : i ≤ 100*(d+1)) (hj : j ≤ 80*K*K+4)
    (hl : l ≤ (60*K+450)*(d+1)*(2*K)^d) :
    i+(j+l) ≤ (100*K*K+1000)*(d+1)*(2*K)^d := by
  have hp : 0<(2*K)^d := by positivity
  have ih := hi.trans (Nat.le_mul_of_pos_right _ hp)
  have jh := (hj.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos d))).trans
    (Nat.le_mul_of_pos_right _ hp)
  apply (Nat.add_le_add ih (Nat.add_le_add jh hl)).trans
  simp only [← Nat.add_mul]
  apply Nat.mul_le_mul_right
  apply Nat.mul_le_mul_right
  have h : 3*K ≤ K*K+2 := by
    obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le hk
    ring_nf
    omega
  simp only [Nat.mul_assoc]
  omega

theorem multiply_correct (K : ℕ) : MulSpec K (multiply K) := by
  intro n d a u x y b c e P X Y tape s hk dd space room ha hu hb hc he base ra rd ru rb rc re
    sep hx hy vx vy
  obtain ⟨i,hi,p,r₁,k₁,g,f₁,r31,r32,r33,r34,r37,r38,r43,r44,r47⟩ :=
    initialize_correct P X Y tape s hk dd space room ha hu base ra rd ru
  have ku := (g 36 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)).trans ru
  obtain ⟨j,hj,q,r₂,k₂,f₂,o₂,t₂⟩ :=
    tables_correct P X Y (dropTape tape i) p (base_keep base k₁) ku r38 hu
  have same (m : ℕ) (hm : m=30 ∨ m=35 ∨ m=36 ∨ m=39 ∨ m=45 ∨ m=46) : q.reg m=s.reg m :=
    (k₂ m (by omega)).trans (g m (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega))
  have stable : Stable s q 47 := fun m hm => (k₂ m (by omega)).trans (k₁ m hm)
  have ub := sep.2.2.2.2.1
  have uc := sep.2.2.2.2.2
  unfold Apart at ub uc
  obtain ⟨l,hl,z,r₃,k₃,f₃,out⟩ := body_correct P X Y (dropTape (dropTape tape i) j) q
    hk dd space room ha hu hb hc he (base_keep base stable)
    ((same 30 (by decide)).trans ra) ((same 35 (by decide)).trans rd)
    ((same 36 (by decide)).trans ru) ((same 39 (by decide)).trans rb)
    ((same 45 (by decide)).trans rc) ((same 46 (by decide)).trans re)
    ((k₂ 31 (by decide)).trans r31) ((k₂ 32 (by decide)).trans r32)
    ((k₂ 33 (by decide)).trans r33) ((k₂ 34 (by decide)).trans r34)
    ((k₂ 37 (by decide)).trans r37) ((k₂ 38 (by decide)).trans r38)
    ((k₂ 43 (by decide)).trans r43) ((k₂ 44 (by decide)).trans r44)
    ((k₂ 47 (by decide)).trans r47) o₂ t₂ sep hx hy
    (fun m hm => (f₂ (b+m) (by omega)).trans (by rw [f₁]; exact vx m hm))
    (fun m hm => (f₂ (c+m) (by omega)).trans (by rw [f₁]; exact vy m hm))
  exact ⟨_,multiply_cost hk hi hj hl,z,.seq r₁ (.seq r₂ r₃),
    fun m hm => (k₃ m (by omega)).trans (stable m hm),
    fun m ma mu me => (f₃ m ma me).trans ((f₂ m mu).trans (congrFun f₁ m)),out⟩

end XYSort.RAM.FM

namespace XYSort.Fast

def depth (K l : ℕ) := max 1 (Nat.clog K l)

theorem depth_bounds {K l : ℕ} (hk : 2≤K) (hl : 0<l) :
    0<depth K l ∧ l≤K^depth K l ∧ K^depth K l≤K*l := by
  unfold depth
  refine ⟨by omega,(Nat.le_pow_clog hk _).trans (Nat.pow_le_pow_right (by omega)
    (le_max_right _ _)),?_⟩
  by_cases h : 1<l
  · have pos := Nat.clog_pos hk h
    rw [max_eq_right pos,← Nat.succ_pred_eq_of_pos pos,pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_pred_clog_lt_self hk h).le
  · have e : Nat.clog K l≤0 := Nat.clog_le_of_le_pow (by simp; omega)
    rw [max_eq_left (by omega),pow_one]
    exact Nat.le_mul_of_pos_right _ hl

theorem power_ratio {A B p q : ℕ} (hq : 0<q) (h : A^q≤B^p) :
    (A:ℝ) ≤ (B:ℝ)^((p:ℝ)/q) := by
  have le : (A:ℝ)^q ≤ (B:ℝ)^p := by exact_mod_cast h
  rw [← Real.rpow_natCast (B:ℝ)] at le
  apply le_of_pow_le_pow_left₀ hq.ne' (by positivity : 0 ≤ (B:ℝ)^((p:ℝ)/q))
  conv_rhs => rw [← Real.rpow_natCast,← Real.rpow_mul (by positivity),div_mul_cancel₀ _ (by positivity)]
  exact le

theorem padded_rate {K l A p q : ℕ} (hk : 2≤K) (hl : 0<l)
    (hq : 0<q) (h : A^q≤K^p) :
    ((A^depth K l : ℕ):ℝ) ≤ (K:ℝ)^((p:ℝ)/q) * (l:ℝ)^((p:ℝ)/q) := by
  have h' : (A^depth K l)^q≤(K*l)^p := by
    rw [← pow_mul,Nat.mul_comm,pow_mul]
    apply (Nat.pow_le_pow_left h _).trans
    rw [← pow_mul,Nat.mul_comm,pow_mul]
    exact Nat.pow_le_pow_left (depth_bounds hk hl).2.2 p
  simpa only [Nat.cast_mul,Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)] using
    power_ratio hq h'

theorem precision_rate {K l q : ℕ} (hk : 4^q≤K) (hq : 0<q) (hl : 0<l) :
    (((depth K l+1)*(2*K)^depth K l : ℕ):ℝ) ≤
      (K:ℝ)^(((q+1:ℕ):ℝ)/q)*(l:ℝ)^(((q+1:ℕ):ℝ)/q) := by
  have k : 2≤K :=
    (show 2≤4 by decide).trans ((Nat.le_self_pow hq.ne' 4).trans hk)
  have h : (4*K)^q ≤ K^(q+1) := by
    rw [mul_pow,pow_succ']
    exact Nat.mul_le_mul_right _ hk
  refine le_trans ?_ (padded_rate k hl hq h)
  apply Nat.cast_le.mpr
  rw [show 4*K=2*(2*K) by omega,mul_pow 2 (2*K)]
  exact Nat.mul_le_mul_right _ Nat.lt_two_pow_self

def factor (K : ℕ) := Nat.clog 2 (max (6*(2*K)^3) (scale K*(2*K)^2))

end XYSort.Fast

namespace XYSort.RAM.MulRun
open Fast FM

def widthFactor (K p : ℕ) := (K+p)*factor K
def tableWords (K : ℕ) := 2*((2*K)*(2*K))

theorem room_all {P : Program} {K d p n : ℕ} (hk : 2≤K) (hd : 0<d)
    (bound : K^d ≤ K*(n+1)^p) (f : P.factor = widthFactor K p) :
    4*((2*K)^d)^3+2<radix P n ∧ scale K ^ d * ((2*K)^d)^2 < radix P n := by
  let B := 2^(Nat.log 2 (n+1)+1)
  have small : n+1 < B := Nat.lt_pow_of_log_lt (by decide) (Nat.lt_succ_self _)
  have hb : 2 ≤ B := by omega
  have large : K ≤ B^K := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hb K)
  have lim : (2^factor K)^d < radix P n := by
    have h : 2^d ≤ B^(K+p) := by
      rw [pow_add]
      exact (Nat.pow_le_pow_left hk d).trans (bound.trans
        (Nat.mul_le_mul large (Nat.pow_le_pow_left small.le p)))
    rw [← pow_mul,Nat.mul_comm,pow_mul]
    apply (Nat.pow_le_pow_left h _).trans_lt
    rw [←pow_mul,radix,Nat.mul_comm (P.factor+1),pow_mul 2]
    change B^widthFactor K p < B^(P.factor+1)
    exact Nat.pow_lt_pow_right (by omega) (by omega)
  have le := Nat.le_pow_clog (by decide : 1<2) (max (6*(2*K)^3) (scale K*(2*K)^2))
  obtain ⟨l,r⟩ := max_le_iff.mp le
  constructor
  · apply lt_of_le_of_lt _ ((Nat.pow_le_pow_left l d).trans_lt lim)
    rw [mul_pow 6,← pow_mul (2*K) 3,Nat.mul_comm 3 d,pow_mul (2*K) d]
    have h6 := Nat.le_self_pow hd.ne' 6
    have hv : 0 < ((2*K)^d)^3 := by positivity
    exact le_trans (by omega : 4*((2*K)^d)^3+2≤6*((2*K)^d)^3) (Nat.mul_le_mul_right _ h6)
  · apply lt_of_le_of_lt _ ((Nat.pow_le_pow_left r d).trans_lt lim)
    rw [mul_pow (scale K),← pow_mul (2*K) 2,Nat.mul_comm 2 d,pow_mul (2*K) d]

theorem room_addr {K d r : ℕ} (hk : 2≤K) (hd : 0<d)
    (space : 4*((2*K)^d)^3+2<r) :
    6*K^d+tableWords K+3*(2*K)^d < r := by
  let N := (2*K)^d
  have k : 2*K ≤ N := Nat.le_self_pow hd.ne' _
  have l : K^d ≤ N := Nat.pow_le_pow_left (by omega) _
  have tbl : tableWords K ≤ 2*N^2 := Nat.mul_le_mul_left _ ((Nat.mul_le_mul k k).trans_eq (pow_two _).symm)
  have n1 : 4*N ≤ N^2 := (Nat.mul_le_mul_right N (by omega : 4≤N)).trans_eq (pow_two _).symm
  have n2 : N^2 ≤ N^3 := Nat.pow_le_pow_right (by omega) (by decide)
  have n3 : 4*N^2 ≤ N^3 := (Nat.mul_le_mul_right (N^2) (by omega : 4≤N)).trans_eq (pow_succ' _ _).symm
  change 4*N^3+2<r at space
  change 6*K^d+tableWords K+3*N < r
  omega

theorem separate {K d l : ℕ} (hl : l≤K^d) :
    DisjointMul K d (6*K^d+tableWords K) (6*K^d) (4*K^d) (5*K^d) (2*l) := by
  unfold DisjointMul MS.Apart tableWords
  omega

end XYSort.RAM.MulRun

namespace XYSort.RAM.MulRun
open Fast FM MS

def beginOps (K : ℕ) : List Prim :=
  [.bin 6 .add 1 9,.const 1 1,.const 7 K,.const 35 1,.const 8 K,.bin 10 .sub 6 1]

def grow := Cmd.whileLE 8 10 (.seq (.bin 35 .add 35 1) (.bin 8 .mul 8 7))
def width (K : ℕ) := Cmd.seq (straight (beginOps K)) grow

variable {n l K d : ℕ} (P : Program) (X Y : Fin n → ℝ)

private theorem grow_correct (hk : 2≤K) (hl : 0<l) (dd : d=depth K l)
    (space : K^d < radix P n) (remaining i : ℕ) (eq : i + remaining = d) (pi : 0 < i)
    (tape : ℕ → Fin (radix P n)) (s : Data) (base : Base n s)
    (r6 : s.reg 6=l) (r7 : s.reg 7=K) (r8 : s.reg 8=K^i)
    (r10 : s.reg 10=l-1) (r35 : s.reg 35=i) :
    ∃ z, Exec P X Y tape grow s (4*remaining+2) z ∧ z.mem=s.mem ∧
      Base n z ∧ z.reg 6=l ∧ z.reg 8=K^d ∧ z.reg 35=d := by
  induction remaining generalizing i tape s with
  | zero =>
    rw [add_zero] at eq
    subst i
    have cmp : l ≤ K^d := dd.symm ▸ (depth_bounds hk hl).2.1
    exact ⟨s,.whileFalse (by omega),rfl,base,r6,r8,r35⟩
  | succ remaining ih =>
    have before : i < Nat.clog K l := by unfold depth at dd;omega
    have cmp : K^i < l := (Nat.lt_clog_iff_pow_lt hk).mp before
    have bound : K^(i+1) < radix P n :=
      (Nat.pow_le_pow_right (by omega) (by omega : i+1≤d)).trans_lt space
    have count : i+1 < radix P n :=
      (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hk (i+1))).trans bound
    let u := s.write (radix P n) 35 (s.reg 35+s.reg 1)
    let v := u.write (radix P n) 8 (s.reg 8*s.reg 7)
    have step : Exec P X Y (dropTape tape 1)
        (.seq (.bin 35 .add 35 1) (.bin 8 .mul 8 7)) s 2 v := .seq (.prim _) (.prim _)
    have v8 : v.reg 8=K^(i+1) := by
      change (s.reg 8*s.reg 7)%radix P n=_
      rw [r8,r7,←pow_succ,Nat.mod_eq_of_lt bound]
    have v35 : v.reg 35=i+1 := by
      change (s.reg 35+s.reg 1)%radix P n=_
      rw [r35,base.2.1,Nat.mod_eq_of_lt count]
    obtain ⟨z,run,hz⟩ := ih (i+1) (by omega) (by omega) (dropTape tape 4) v
      ⟨base.1,base.2.1,base.2.2⟩ r6 r7 v8 r10 v35
    rw [show 4*(remaining+1)+2=1+2+1+(4*remaining+2) by omega]
    exact ⟨z,.whileTrue (by omega) step run,hz⟩

theorem width_correct (tape : ℕ → Fin (radix P n)) (s : Data)
    (hk : 2≤K) (hl : 0<l) (dd : d=depth K l) (space : K^d < radix P n)
    (r0 : s.reg 0=n) (r1 : s.reg 1=l) (r9 : s.reg 9=0) :
    ∃ z, Exec P X Y tape (width K) s (6+(4*(d-1)+2)) z ∧ z.mem=s.mem ∧
      Base n z ∧ z.reg 6=l ∧ z.reg 8=K^d ∧ z.reg 35=d := by
  have hd : 0<d := dd.symm ▸ (depth_bounds hk hl).1
  have ll : l ≤ K^d := dd.symm ▸ (depth_bounds hk hl).2.1
  have kk := Nat.le_self_pow hd.ne' K
  let v := calculate P X Y tape s (beginOps K)
  have dec : (l+radix P n-1)%radix P n=l-1 := by
    rw [show l+radix P n-1=l-1+radix P n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  have regs : Base n v ∧ v.reg 6=l ∧ v.reg 7=K ∧ v.reg 8=K^1 ∧ v.reg 10=l-1 ∧ v.reg 35=1 := by
    simp (config := {decide:=true}) only [v,Base,beginOps,calculate,Prim.eval,Data.write,Op.eval,
      if_true,if_false,r0,r1,r9,add_zero,dec,pow_one,Nat.mod_eq_of_lt (show 1<radix P n by omega),
      Nat.mod_eq_of_lt (show l<radix P n by omega),Nat.mod_eq_of_lt (show K<radix P n by omega),and_self]
  obtain ⟨base,a,b,c,f,g⟩ := regs
  obtain ⟨z,run,out⟩ := grow_correct P X Y hk hl dd space (d-1) 1 (by omega) (by decide)
    (dropTape tape 6) v base a b c f g
  exact ⟨z,.seq (straight_exec P X Y (beginOps K) tape s) run,out⟩

end XYSort.RAM.MulRun

namespace XYSort.RAM.MulRun
open MS
variable {n i x y l L : ℕ} {s : Data}

def fetch := Cmd.ifLE 20 23
  (straight [.load 2 20,.bin 3 .add 22 20,.load 3 3])
  (straight [.const 2 0,.const 3 0])

def putOps : List Prim :=
  [.bin 4 .add 39 20,.bin 5 .add 45 20,.store 4 2,.store 5 3]

def copyStep := Cmd.seq fetch (straight putOps)
def copy := rangeLoop 20 21 1 copyStep

def Inputs (s : Data) (l x y : ℕ) :=
  ∀ i < l, s.mem i=x/2^i%2 ∧ s.mem (l+i)=y/2^i%2

variable (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n))

private theorem fetch_run (hx : x < 2^l) (hy : y < 2^l)
    (src : Inputs s l x y) (pos : 0<l) (space : 2*l < radix P n)
    (r20 : s.reg 20=i) (r22 : s.reg 22=l) (r23 : s.reg 23=l-1) :
    ∃ t ≤ 4, ∃ z, Exec P X Y tape fetch s t z ∧ z.mem=s.mem ∧ Stable s z 3 ∧
      z.reg 2=x/2^i%2 ∧ z.reg 3=y/2^i%2 := by
  by_cases hi : i<l
  · have u := src i hi
    have a := Nat.mod_lt (x/2^i) (show 0<2 by decide)
    have b := Nat.mod_lt (y/2^i) (show 0<2 by decide)
    refine ⟨4,by decide,_,.ifTrue (by omega) (straight_exec P X Y
      [.load 2 20,.bin 3 .add 22 20,.load 3 3] _ _),rfl,?_,?_⟩
    · intro j hj
      simp only [calculate,Prim.eval,Data.write,if_neg (show j≠2 by omega),if_neg (show j≠3 by omega)]
    simp (config:={decide:=true}) only [calculate,Prim.eval,Data.write,Op.eval,
      r20,r22,if_true,if_false,u.1,u.2,Nat.mod_eq_of_lt (show l+i<radix P n by omega),
      Nat.mod_eq_of_lt (show x/2^i%2<radix P n by omega),
      Nat.mod_eq_of_lt (show y/2^i%2<radix P n by omega),and_self]
  · have lim := Nat.pow_le_pow_right (by decide : 0<2) (show l ≤ i by omega)
    refine ⟨4,by decide,_,.ifFalse (by omega) (straight_exec P X Y [.const 2 0,.const 3 0] _ _),rfl,?_,?_⟩
    · intro j hj
      simp only [calculate,Prim.eval,Data.write,if_neg (show j≠2 by omega),if_neg (show j≠3 by omega)]
    simp [calculate,Prim.eval,Data.write,Nat.div_eq_of_lt (hx.trans_le lim),
      Nat.div_eq_of_lt (hy.trans_le lim)]

set_option maxHeartbeats 850000 in
theorem copy_run (hx : x < 2^l) (hy : y < 2^l) (src : Inputs s l x y)
    (pos : 0<l) (le : l≤L) (space : 6*L < radix P n)
    (base : Base n s) (r20 : s.reg 20=0) (r21 : s.reg 21=L-1)
    (r22 : s.reg 22=l) (r23 : s.reg 23=l-1) (r39 : s.reg 39=4*L) (r45 : s.reg 45=5*L) :
    ∃ t ≤ 11*L+2, ∃ z, Exec P X Y tape copy s t z ∧ Stable s z 21 ∧
      Inputs z l x y ∧ ∀ j<L, z.mem (4*L+j)=x/2^j%2 ∧ z.mem (5*L+j)=y/2^j%2 := by
  let I (i : ℕ) (w : Data) := Stable s w 21 ∧ Inputs w l x y ∧
    ∀ j < i, w.mem (4*L+j)=x/2^j%2 ∧ w.mem (5*L+j)=y/2^j%2
  have init : I 0 s := ⟨fun _ _ => rfl,src,fun j hj => (Nat.not_lt_zero j hj).elim⟩
  have body (i : ℕ) (hi : i<L) (w : Data) (τ : ℕ → Fin (radix P n))
      (cur : w.reg 20=0+i) (stop : w.reg 21=0+L-1) (one : w.reg 1=1) (inv : I i w) :
      ∃ t z, Exec P X Y τ copyStep w t z ∧ 0≤t ∧ t≤8 ∧ z.reg 20=0+i ∧
        z.reg 21=0+L-1 ∧ z.reg 1=1 ∧ I (i+1) (z.write (radix P n) 20 (0+i+1)) := by
    obtain ⟨sw,srcw,dst⟩ := inv
    obtain ⟨t,ht,v,ev,mv,sv,a,b⟩ := fetch_run P X Y τ hx hy srcw pos (by omega)
      (cur.trans (zero_add i)) ((sw _ (by decide)).trans r22) ((sw _ (by decide)).trans r23)
    have h20 := (sv 20 (by decide)).trans cur
    have h39 := (sv 39 (by decide)).trans ((sw 39 (by decide)).trans r39)
    have h45 := (sv 45 (by decide)).trans ((sw 45 (by decide)).trans r45)
    let z := calculate P X Y (dropTape τ t) v putOps
    have sz : Stable w z 5 := by
      intro j hj
      simp only [z,putOps,calculate,Prim.eval,Data.write,Data.store,if_neg (show j≠4 by omega),
        if_neg (show j≠5 by omega),sv j (by omega)]
    have wrote (j : ℕ) : z.mem j=if j=5*L+i then y/2^i%2 else
        if j=4*L+i then x/2^i%2 else w.mem j := by
      simp (config:={decide:=true}) only [z,putOps,calculate,Prim.eval,Data.write,Data.store,
        Op.eval,if_true,if_false,h20,h39,h45,zero_add,a,b,mv,
        Nat.mod_eq_of_lt (show 4*L+i<radix P n by omega),Nat.mod_eq_of_lt (show 5*L+i<radix P n by omega)]
    refine ⟨t+4,z,.seq ev (straight_exec P X Y putOps _ _),by omega,by omega,
      (sz _ (by decide)).trans cur,(sz _ (by decide)).trans stop,(sz _ (by decide)).trans one,?_,?_,?_⟩
    · intro j hj
      exact (show (z.write (radix P n) 20 (0+i+1)).reg j=z.reg j from if_neg (by omega)).trans
        ((sz j (by omega)).trans (sw j hj))
    · intro j hj
      change z.mem j=_ ∧ z.mem (l+j)=_
      rw [wrote,wrote,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)]
      exact srcw j hj
    · intro j hj
      change z.mem (4*L+j)=_ ∧ z.mem (5*L+j)=_
      by_cases h : j=i
      · subst j; rw [wrote,wrote,if_neg (by omega),if_pos rfl,if_pos rfl]; exact ⟨rfl,rfl⟩
      · rw [wrote,wrote,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)]
        exact dst _ (by omega)
  obtain ⟨t,z,ez,_,ht,_,_,_,inv⟩ := exec_range_bounds (base:=0) (m:=L)
    (cur:=20) (last:=21) (one:=1) P X Y tape s copyStep I (fun _ => 0) (fun _ => 8)
    (by decide) (by decide) (by omega) (by omega) r20 (by simpa using r21) base.2.1 init body
  rw [rangeCost_const] at ht
  exact ⟨t,ht,z,ez,inv⟩

end XYSort.RAM.MulRun

namespace XYSort.RAM.MulRun
open MS FM Fast

def initOps (K : ℕ) : List Prim :=
  [.const 20 0,.bin 21 .sub 8 1,.bin 22 .add 6 9,.bin 23 .sub 6 1,
   .const 4 4,.bin 39 .mul 4 8,.bin 45 .add 39 8,.bin 36 .add 45 8,
   .const 4 (tableWords K),.bin 30 .add 36 4,.bin 46 .add 6 6]

noncomputable def command (K : ℕ) : Cmd :=
  .seq (width K) (.seq (straight (initOps K)) (.seq copy (multiply K)))

variable {n K p x y l d : ℕ} {s : Data}
  (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n))

set_option maxHeartbeats 600000 in
private theorem init_run {L : ℕ} (hl : 0<l) (le : l≤L) (space : 6*L+tableWords K<radix P n)
    (base : Base n s) (r6 : s.reg 6=l) (r8 : s.reg 8=L) (r35 : s.reg 35=d) :
    ∃ z, Exec P X Y tape (straight (initOps K)) s 11 z ∧ z.mem=s.mem ∧ Base n z ∧
      z.reg 20=0 ∧ z.reg 21=L-1 ∧ z.reg 22=l ∧ z.reg 23=l-1 ∧
      z.reg 30=6*L+tableWords K ∧ z.reg 35=d ∧ z.reg 36=6*L ∧
      z.reg 39=4*L ∧ z.reg 45=5*L ∧ z.reg 46=2*l := by
  have sub (j : ℕ) (hj : 0<j) (hj' : j≤L) :
      (j+radix P n-1)%radix P n=j-1 := by
    rw [show j+radix P n-1=j-1+radix P n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  refine ⟨_,straight_exec P X Y (initOps K) tape s,rfl,base,?_⟩
  simp (config:={decide:=true}) only [initOps,calculate,Prim.eval,Data.write,Op.eval,if_true,if_false,
    r6,r8,r35,base.2.1,base.2.2,Nat.zero_mod,add_zero,sub l hl le,sub L (by omega) le_rfl,
    Nat.mod_eq_of_lt (show 4<radix P n by omega),Nat.mod_eq_of_lt (show l<radix P n by omega),
    Nat.mod_eq_of_lt (show 4*L<radix P n by omega),show 4*L+L=5*L by omega,
    Nat.mod_eq_of_lt (show 5*L<radix P n by omega),show 5*L+L=6*L by omega,
    Nat.mod_eq_of_lt (show 6*L<radix P n by omega),Nat.mod_eq_of_lt (show tableWords K<radix P n by omega),
    Nat.mod_eq_of_lt space,show l+l=2*l by omega,Nat.mod_eq_of_lt (show 2*l<radix P n by omega),and_self]

theorem total_cost {v r : ℕ} (hk : 2≤K) (hd : 0<d) (hv : v≤11*K^d+2)
    (hr : r≤(100*K*K+1000)*(d+1)*(2*K)^d) :
    6+(4*(d-1)+2)+(11+(v+r)) ≤ (100*K*K+1100)*((d+1)*(2*K)^d) := by
  have pos : 0 < (2*K)^d := by positivity
  have xd : d+1 ≤ (d+1)*(2*K)^d := Nat.le_mul_of_pos_right _ pos
  have xk : K^d ≤ (d+1)*(2*K)^d := (Nat.pow_le_pow_left
    (show K≤2*K by omega) d).trans (Nat.le_mul_of_pos_left _ (by omega))
  rw [Nat.mul_assoc] at hr
  rw [show 100*K*K+1100=(100*K*K+1000)+100 by omega,Nat.add_mul]
  omega

set_option maxHeartbeats 1000000 in
theorem run_command (hk : 2≤K) (hl : 0<l) (bound : l≤(n+1)^p)
    (factor : P.factor=widthFactor K p) (r0 : s.reg 0=n) (r1 : s.reg 1=l)
    (r9 : s.reg 9=0) (hx : x<2^l) (hy : y<2^l) (src : Inputs s l x y) :
    let D := depth K l
    ∃ t ≤ (100*K*K+1100)*((D+1)*(2*K)^D), ∃ z,
      Exec P X Y tape (command K) s t z ∧ Inputs z l x y ∧
      ∀ i<2*l, z.mem (2*l+i)=x*y/2^i%2 := by
  intro D
  obtain ⟨hd,le,up⟩ := depth_bounds hk hl
  change 0<D at hd
  change l≤K^D at le
  obtain ⟨wide,exact'⟩ := room_all hk hd (up.trans (Nat.mul_le_mul_left _ bound)) factor
  have room := room_addr hk hd wide
  obtain ⟨w,ew,mw,bw,r6,r8,r35⟩ := width_correct P X Y tape s hk hl (d:=D) rfl
    (by omega) r0 r1 r9
  let t₁ := 6+(4*(D-1)+2)
  obtain ⟨u,eu,mu,bu,u20,u21,u22,u23,u30,u35,u36,u39,u45,u46⟩ := init_run (K:=K)
    P X Y (dropTape tape t₁) hl le (by omega) bw r6 r8 r35
  have srcu : Inputs u l x y := by unfold Inputs; rw [mu,mw]; exact src
  let τ := dropTape (dropTape tape t₁) 11
  obtain ⟨v,hv,c,ec,sc,inputs,left⟩ := copy_run P X Y τ hx hy srcu hl le (by omega)
    bu u20 u21 u22 u23 u39 u45
  have word : 6*K^D+2*((2*K)*(2*K)) < radix P n := by unfold tableWords at room; omega
  obtain ⟨r,hr,z,ez,_,mz,out⟩ := multiply_correct K P X Y (dropTape τ v) c hk hd wide exact'
    room word (b:=4*K^D) (c:=5*K^D) (e:=2*l) (by omega) (by omega) (by omega)
    (base_keep bu sc) ((sc 30 (by decide)).trans u30) ((sc 35 (by decide)).trans u35)
    ((sc 36 (by decide)).trans u36) ((sc 39 (by decide)).trans u39)
    ((sc 45 (by decide)).trans u45) ((sc 46 (by decide)).trans u46)
    (separate le) (hx.trans_le (Nat.pow_le_pow_right (by decide) le))
    (hy.trans_le (Nat.pow_le_pow_right (by decide) le))
    (fun i hi => (left i hi).1) (fun i hi => (left i hi).2)
  refine ⟨_,total_cost hk hd hv hr,z,.seq ew (.seq eu (.seq ec ez)),?_,
    fun i hi => out i (by omega)⟩
  intro i hi
  have eq (j : ℕ) (hj : j<2*l) : z.mem j=c.mem j :=
    mz j (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl hj)
  rw [eq _ (by omega),eq _ (by omega)]
  exact inputs _ hi

end XYSort.RAM.MulRun

open XYSort XYSort.RAM XYSort.RAM.MulRun XYSort.Fast

theorem solution (p q : ℕ) (hq : 0<q) :
    ∃ (P : Program) (C : ℝ), 0<C ∧
      ∀ n l x y : ℕ, 0<l → l≤(n+1)^p → x<2^l → y<2^l →
        ∀ (r m : ℕ → ℕ), r 0=n → r 1=l → r 9=0 →
          (∀ i<l, m i=x/2^i%2 ∧ m (l+i)=y/2^i%2) →
          ∀ (X Y : Fin n → ℝ) (τ : ℕ → Fin (radix P n)),
            ∃ t : ℕ, (t:ℝ) ≤ C * (l:ℝ)^(((q+1:ℕ):ℝ)/q) ∧
              let s := Nat.rec (motive := fun _ => State) ⟨0,r,m⟩
                (fun i a => step P X Y a (τ i)) t
              halted P s = true ∧ (∀ i < 2*l, s.mem i=m i) ∧
                ∀ i < 2*l, s.mem (2*l+i)=x*y/2^i%2 := by
  let K := 4^q
  let P := (command K).program (widthFactor K p)
  have hk : 2≤K := (by decide : 2≤4).trans (Nat.le_self_pow hq.ne' _)
  have hp : 0<K := by omega
  let δ : ℝ := ((q+1:ℕ):ℝ)/q
  let C := ((100*K*K+1100 : ℕ):ℝ) * (K:ℝ)^δ
  refine ⟨P,C,by unfold C; positivity,?_⟩
  intro n l x y hl bound hx hy r m r0 r1 r9 src X Y τ
  let a : Data := ⟨r,m⟩
  obtain ⟨t,ht,z,ez,old,bits⟩ := run_command P X Y τ (s:=a) hk hl bound rfl r0 r1 r9 hx hy src
  have limit : (t:ℝ) ≤ C * (l:ℝ)^δ := by
    apply (Nat.cast_le (α:=ℝ)).mpr ht |>.trans
    unfold C
    rw [Nat.cast_mul,mul_assoc _ ((K:ℝ)^δ)]
    exact mul_le_mul_of_nonneg_left (precision_rate (K:=K) le_rfl hq hl) (Nat.cast_nonneg _)
  have run := ez.runFrom_eq (show Segment P 0 ((command K).code 0) from Segment.whole P)
  rw [zero_add] at run
  have eq (u : ℕ) : Nat.rec (motive := fun _ => State) ⟨0,r,m⟩
      (fun i b => step P X Y b (τ i)) u = runFrom P X Y (a.atPC 0) τ u := by
    induction u with
    | zero => rfl
    | succ u ih => rw [runFrom,←ih]
  refine ⟨t,limit,?_⟩
  dsimp only
  rw [eq,run]
  refine ⟨Cmd.halted_end _ _ _,?_,bits⟩
  intro i hi
  change z.mem i=_
  by_cases h : i<l
  · exact (old i h).1.trans (src i h).1.symm
  · have lt : i-l<l := by omega
    have v := (old _ lt).2.trans (src _ lt).2.symm
    rw [Nat.add_sub_of_le (by omega : l ≤ i)] at v
    exact v
