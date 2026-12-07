-- Prove2me | solution 1 for ConstOverheadCompile.Main.Supplement.parity_multiselection_size
-- status  : ACCEPTED   (prove)
-- author  : @Robin Kothari
-- created : 2026-12-07T08:30:55.101752+00:00
-- url     : https://prove2.me/submissions/a1e34584-9282-44df-93d9-a55c4411e1c6

import Mathlib
import Definitions.hex_d0.hex_b4.Def_ConstOverheadCompile_Main_Supplement_AppendixModels
import Theorems.hex_fb.hex_07.Thm_ConstOverheadCompile_Main_Supplement_sparse_parity_mask_size

open WitnessIsolation.AffineCollapse

namespace ParityCircuitProof

variable {n : Nat}

def values {m : Nat} (c : Circuit n m) (x : Bits n) : List Bool :=
  c.gates.foldl (fun a g => a ++ [g.value a]) (List.ofFn x)

theorem len_fold (gs : List Gate) (xs : List Bool) :
    (gs.foldl (fun a g => a ++ [g.value a]) xs).length = xs.length + gs.length := by
  induction gs generalizing xs with
  | nil => simp
  | cons g gs ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih]
    simp
    omega

theorem values_length {m : Nat} (c : Circuit n m) (x : Bits n) :
    (values c x).length = n + c.gates.length := by
  simp [values, len_fold]

def blank {m : Nat} (c : Circuit n m) : Circuit n 0 where
  gates := c.gates
  valid := c.valid
  outputs := Fin.elim0
  outputs_valid := by intro i; exact Fin.elim0 i

def push (c : Circuit n 0) (g : Gate)
    (hg : ∀ j ∈ g.refs, j < n + c.gates.length) : Circuit n 0 where
  gates := c.gates ++ [g]
  valid := by
    intro i z hz j hj
    by_cases hi : i < c.gates.length
    · rw [List.getElem?_append_left hi] at hz
      exact c.valid i z hz j hj
    · have hi' : i = c.gates.length := by
        obtain ⟨he, _⟩ := List.getElem?_eq_some_iff.mp hz
        simp at he
        omega
      subst i
      simp at hz
      subst z
      exact hg j hj
  outputs := Fin.elim0
  outputs_valid := by intro i; exact Fin.elim0 i

theorem values_push (c : Circuit n 0) (g : Gate)
    (hg : ∀ j ∈ g.refs, j < n + c.gates.length) (x : Bits n) :
    values (push c g hg) x = values c x ++ [g.value (values c x)] := by
  simp [values, push, List.foldl_append]

theorem push_old (c : Circuit n 0) (g : Gate)
    (hg : ∀ j ∈ g.refs, j < n + c.gates.length) (x : Bits n)
    (i : Nat) (hi : i < n + c.gates.length) :
    (values (push c g hg) x).getD i false = (values c x).getD i false := by
  rw [values_push]
  have h : i < (values c x).length := by rw [values_length]; exact hi
  simp [List.getD, List.getElem?_append_left h]

theorem push_new (c : Circuit n 0) (g : Gate)
    (hg : ∀ j ∈ g.refs, j < n + c.gates.length) (x : Bits n) :
    (values (push c g hg) x).getD (n + c.gates.length) false = g.value (values c x) := by
  rw [values_push, ← values_length c x]
  simp [List.getD]

theorem push_len (c : Circuit n 0) (g : Gate)
    (hg : ∀ j ∈ g.refs, j < n + c.gates.length) :
    (push c g hg).gates.length = c.gates.length + 1 := by
  simp [push]


theorem xor_gate_extension (c : Circuit n 0) (a b : Nat)
    (ha : a < n + c.gates.length) (hb : b < n + c.gates.length) :
    ∃ d : Circuit n 0, d.gates.length = c.gates.length + 4 ∧
      (∀ x : Bits n, ∀ j < n + c.gates.length,
        (values d x).getD j false = (values c x).getD j false) ∧
      ∀ x : Bits n,
        (values d x).getD (n + c.gates.length + 3) false =
          Bool.xor ((values c x).getD a false) ((values c x).getD b false) := by
  let c1 := push c (.disj a b) (by simp [Gate.refs]; omega)
  have l1 : c1.gates.length = c.gates.length + 1 := push_len _ _ _
  let c2 := push c1 (.conj a b) (by simp [Gate.refs]; omega)
  have l2 : c2.gates.length = c1.gates.length + 1 := push_len _ _ _
  let c3 := push c2 (.neg (n + c.gates.length + 1)) (by simp [Gate.refs]; omega)
  have l3 : c3.gates.length = c2.gates.length + 1 := push_len _ _ _
  let c4 := push c3 (.conj (n + c.gates.length) (n + c.gates.length + 2))
    (by simp [Gate.refs]; omega)
  have l4 : c4.gates.length = c3.gates.length + 1 := push_len _ _ _
  have old1 (x : Bits n) (j : Nat) (hj : j < n + c.gates.length) :
      (values c1 x).getD j false = (values c x).getD j false :=
    push_old _ _ _ x j hj
  have old2 (x : Bits n) (j : Nat) (hj : j < n + c1.gates.length) :
      (values c2 x).getD j false = (values c1 x).getD j false :=
    push_old _ _ _ x j hj
  have old3 (x : Bits n) (j : Nat) (hj : j < n + c2.gates.length) :
      (values c3 x).getD j false = (values c2 x).getD j false :=
    push_old _ _ _ x j hj
  have old4 (x : Bits n) (j : Nat) (hj : j < n + c3.gates.length) :
      (values c4 x).getD j false = (values c3 x).getD j false :=
    push_old _ _ _ x j hj
  refine ⟨c4, by omega, ?_, ?_⟩
  · intro x j hj
    rw [old4 x j (by omega), old3 x j (by omega), old2 x j (by omega), old1 x j hj]
  · intro x
    have h1 : (values c1 x).getD (n + c.gates.length) false =
        ((values c x).getD a false || (values c x).getD b false) :=
      push_new _ _ _ x
    have h2 : (values c2 x).getD (n + c1.gates.length) false =
        ((values c1 x).getD a false && (values c1 x).getD b false) :=
      push_new _ _ _ x
    have h3 : (values c3 x).getD (n + c2.gates.length) false =
        !(values c2 x).getD (n + c.gates.length + 1) false :=
      push_new _ _ _ x
    have h4 : (values c4 x).getD (n + c3.gates.length) false =
        ((values c3 x).getD (n + c.gates.length) false &&
         (values c3 x).getD (n + c.gates.length + 2) false) :=
      push_new _ _ _ x
    rw [show n + c.gates.length + 3 = n + c3.gates.length by omega, h4]
    rw [old3 x _ (by omega), old2 x _ (by omega), h1]
    rw [show n + c.gates.length + 2 = n + c2.gates.length by omega, h3,
        show n + c.gates.length + 1 = n + c1.gates.length by omega, h2,
        old1 x a ha, old1 x b hb]
    cases (values c x).getD a false <;> cases (values c x).getD b false <;> rfl

def outputOne (c : Circuit n 0) (out : Nat) (h : out < n + c.gates.length) : Circuit n 1 where
  gates := c.gates
  valid := c.valid
  outputs := fun _ => out
  outputs_valid := fun _ => h

theorem values_input {m : Nat} (c : Circuit n m) (x : Bits n) (i : Fin n) :
    (values c x).getD i.val false = x i := by
  have preserve (gs : List Gate) (xs : List Bool) (j : Nat) (hj : j < xs.length) :
      (gs.foldl (fun a g => a ++ [g.value a]) xs).getD j false = xs.getD j false := by
    induction gs generalizing xs with
    | nil => rfl
    | cons g gs ih =>
      simp only [List.foldl_cons]
      rw [ih (xs ++ [g.value xs]) (by simp; omega)]
      simp [List.getD, List.getElem?_append_left hj]
  unfold values
  rw [preserve _ _ _ (by simp)]
  simp [List.getD, i.isLt]

theorem fold_and_xor_extension (c : Circuit n 0) (ws : List (Nat × Nat)) (acc : Nat)
    (hw : ∀ j ∈ ws, j.1 < n + c.gates.length ∧ j.2 < n + c.gates.length)
    (ha : acc < n + c.gates.length) :
    ∃ (d : Circuit n 0) (out : Nat), out < n + d.gates.length ∧
      d.gates.length = c.gates.length + 5 * ws.length ∧
      ∀ x : Bits n, (values d x).getD out false =
        ws.foldl (fun z j => Bool.xor z
          ((values c x).getD j.1 false && (values c x).getD j.2 false))
          ((values c x).getD acc false) := by
  induction ws generalizing c acc with
  | nil => exact ⟨c, acc, ha, by simp, fun x => rfl⟩
  | cons p ps ih =>
    have hp := hw p (by simp)
    let c1 := push c (.conj p.1 p.2) (by simp [Gate.refs]; omega)
    have hc1 : c1.gates.length = c.gates.length + 1 := push_len _ _ _
    have h1 (x : Bits n) (j : Nat) (hj : j < n+c.gates.length) :
        (values c1 x).getD j false = (values c x).getD j false :=
      push_old _ _ _ x j hj
    have h2 (x : Bits n) : (values c1 x).getD (n+c.gates.length) false =
        ((values c x).getD p.1 false && (values c x).getD p.2 false) :=
      push_new _ _ _ x
    obtain ⟨c2,hc2,hold,hxor⟩ := xor_gate_extension c1 acc (n+c.gates.length)
      (by omega) (by omega)
    let acc2 := n+c1.gates.length+3
    obtain ⟨d,out,hout,hd,hv⟩ := ih c2 acc2
      (fun j hj => by have := hw j (by simp [hj]); omega)
      (by dsimp [acc2]; omega)
    refine ⟨d,out,hout,by simp only [List.length_cons]; omega,?_⟩
    intro x
    rw [hv,hxor,h1 x acc ha,h2]
    simp only [List.foldl_cons]
    have eqfold (ls : List (Nat × Nat)) (z : Bool)
        (hls : ∀ j ∈ ls, j.1 < n + c.gates.length ∧ j.2 < n+c.gates.length) :
        ls.foldl (fun v j => Bool.xor v
          ((values c2 x).getD j.1 false && (values c2 x).getD j.2 false)) z =
          ls.foldl (fun v j => Bool.xor v
          ((values c x).getD j.1 false && (values c x).getD j.2 false)) z := by
      induction ls generalizing z with
      | nil => rfl
      | cons j js ih2 =>
        have hj := hls j (by simp)
        simp only [List.foldl_cons]
        rw [hold x j.1 (by omega), hold x j.2 (by omega),
          h1 x _ hj.1,h1 x _ hj.2]
        exact ih2 _ (fun k hk => hls k (by simp [hk]))
    exact eqfold ps _ (fun j hj => hw j (by simp [hj]))

theorem dot_readout {m : Nat} (c : Circuit n m) (wire : Fin m → Fin n) :
    ∃ d : Circuit n 1, d.size ≤ c.size + 5*m+1 ∧
      ∀ x : Bits n, d.eval x 0 =
        (List.ofFn fun j => x (wire j) && c.eval x j).foldl Bool.xor false := by
  let c0 := blank c
  let c1 := push c0 (.const false) (by simp [Gate.refs])
  have lc0 : c0.gates.length = c.gates.length := rfl
  have lc1 : c1.gates.length = c0.gates.length + 1 := push_len _ _ _
  let ws := List.ofFn (fun j => ((wire j).val, c.outputs j))
  have hw (p : Nat × Nat) (hp : p ∈ ws) :
      p.1 < n+c1.gates.length ∧ p.2 < n+c1.gates.length := by
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hp
    have h1 := (wire j).isLt
    have h2 := c.outputs_valid j
    dsimp
    omega
  obtain ⟨d,out,ho,hd,hv⟩ := fold_and_xor_extension c1 ws (n+c.gates.length) hw (by omega)
  refine ⟨outputOne d out ho,?_,?_⟩
  · change d.gates.length ≤ c.gates.length + 5*m+1
    have : ws.length = m := List.length_ofFn
    omega
  · intro x
    change (values d x).getD out false = _
    rw [hv]
    have hzero : (values c1 x).getD (n+c.gates.length) false = false := push_new _ _ _ x
    rw [hzero]
    have fold_map (ls : List (Nat × Nat)) (z : Bool) :
        ls.foldl (fun z j => Bool.xor z
          ((values c1 x).getD j.1 false && (values c1 x).getD j.2 false)) z =
        (ls.map (fun j => (values c1 x).getD j.1 false &&
          (values c1 x).getD j.2 false)).foldl Bool.xor z := by
      induction ls generalizing z with
      | nil => rfl
      | cons a l ih =>
        simp only [List.foldl_cons,List.map_cons]
        exact ih _
    rw [fold_map]
    congr 1
    dsimp [ws]
    rw [List.map_ofFn]
    congr 1
    funext j
    change ((values c1 x).getD (wire j).val false && (values c1 x).getD (c.outputs j) false) = (x (wire j) && (values c x).getD (c.outputs j) false)
    rw [values_input c1 x (wire j)]
    congr 1
    exact push_old c0 (.const false) (by simp [Gate.refs]) x _ (c.outputs_valid j)

end ParityCircuitProof


open scoped BigOperators
namespace ParityCircuitProof

def bit (b : Bool) : ZMod 2 := if b then 1 else 0

theorem bit_injective : Function.Injective bit := by
  intro a b h
  cases a <;> cases b <;> simp_all [bit]

theorem bit_and (a b : Bool) : bit (a && b) = bit a * bit b := by
  cases a <;> cases b <;> simp [bit]

theorem bit_xor (a b : Bool) : bit (Bool.xor a b) = bit a + bit b := by
  cases a <;> cases b <;> norm_num [bit, Bool.xor]
  decide

theorem bit_fold (xs : List Bool) (b : Bool) :
    bit (xs.foldl Bool.xor b) = bit b + (xs.map bit).sum := by
  induction xs generalizing b with
  | nil => simp
  | cons a xs ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih, bit_xor, add_assoc]

theorem bit_fold_fin {n : ℕ} (f : Fin n → Bool) :
    bit ((List.ofFn f).foldl Bool.xor false) = ∑ i, bit (f i) := by
  rw [bit_fold, List.map_ofFn, List.sum_ofFn]
  simp [bit]

theorem mask_dot_identity {n q : ℕ} (x mask : Fin n → Bool) (i : Fin q → Fin n)
    (hm : ∀ j, bit (mask j) = ∑ k : Fin q, if i k = j then (1 : ZMod 2) else 0) :
    (List.ofFn (fun j => x j && mask j)).foldl Bool.xor false =
      (List.ofFn (fun k => x (i k))).foldl Bool.xor false := by
  apply bit_injective
  rw [bit_fold_fin, bit_fold_fin]
  simp only [bit_and, hm, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  simp [mul_ite, Finset.sum_ite_eq]

end ParityCircuitProof

open QAlgorithms ConstOverheadCompile.Main ConstOverheadCompile.Main.Supplement
open ConstOverheadCompile.Main.Supplement.AppendixModels

theorem selectInput_data {n q : ℕ} (x : Qubits n) (i : Fin q → Fin n) (j : Fin n) :
    selectInput x i (Fin.castAdd (q * Nat.clog 2 n) j) = x j := by
  unfold selectInput
  simp only [Fin.val_castAdd]
  have hj : j.val < (List.ofFn x).length := by simp
  simp [List.getD, List.getElem?_append_left hj, j.isLt]

theorem solution :
    ∃ C d : ℕ, 0 < C ∧ 1 ≤ d ∧ ∀ h q : ℕ, 1 ≤ h →
      ∃ c : BoolCircuit (2 ^ h + q * Nat.clog 2 (2 ^ h)) 1,
        c.size ≤ C * (2 ^ h + q * h ^ d) ∧
        ∀ (x : Qubits (2 ^ h)) (i : Fin q → Fin (2 ^ h)),
          c.eval (selectInput x i) 0 =
            (List.ofFn (fun j : Fin q => x (i j))).foldl Bool.xor false := by
  obtain ⟨C,d,hC,hd,hmasks⟩ := sparse_parity_mask_size
  refine ⟨C+6,d,by omega,hd,?_⟩
  intro h q hh
  obtain ⟨c,hsize,hmask⟩ := hmasks h q hh
  obtain ⟨b,hb,heval⟩ := ParityCircuitProof.dot_readout c
    (fun j : Fin (2^h) => Fin.castAdd (q*Nat.clog 2 (2^h)) j)
  refine ⟨b,?_,?_⟩
  · have hn : 1 ≤ (2:ℕ)^h := Nat.one_le_pow h 2 (by decide)
    calc
      b.size ≤ C * (2^h + q*h^d) + 5*2^h+1 := by omega
      _ ≤ (C+6)*(2^h+q*h^d) := by
        rw [Nat.add_mul]
        omega
  · intro x i
    rw [heval]
    simp only [selectInput_data]
    exact ParityCircuitProof.mask_dot_identity x (c.eval (selectInput x i)) i
      (fun j => hmask x i j)

