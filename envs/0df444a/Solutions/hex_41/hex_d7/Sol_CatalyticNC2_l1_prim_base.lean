-- Prove2me | solution 1 for CatalyticNC2.l1_prim_base
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T09:42:43.882283+00:00
-- url     : https://prove2.me/submissions/f4301d5b-4b0c-4032-b9f6-bb139135a7db

import Mathlib
import Definitions.hex_13.hex_1d.Def_CatalyticNC2_Circuit
import Definitions.hex_f4.hex_44.Def_CatalyticNC2_Rounds
import Definitions.hex_81.hex_5f.Def_CatalyticNC2_Slab
import Definitions.hex_8b.hex_ee.Def_CatalyticNC2_Intervals
import Definitions.hex_a8.hex_85.Def_CatalyticNC2_Tables
import Definitions.hex_f8.hex_6c.Def_CatalyticNC2_Schedule
import Definitions.hex_ac.hex_72.Def_CatalyticNC2_Translator
import Definitions.hex_11.hex_83.Def_CatalyticNC2_SlabRecursion
import Definitions.hex_ca.hex_02.Def_CatalyticNC2_Algorithm
import Definitions.hex_b5.hex_5d.Def_CatalyticNC2_Trace
import Definitions.hex_55.hex_a5.Def_CatalyticNC2_Layout
import Definitions.hex_66.hex_3f.Def_CMatch_IF
import Definitions.hex_d9.hex_f3.Def_CatalyticNC2_PrimSpec
import Definitions.hex_28.hex_f3.Def_CMatch_LKR

open CatalyticNC2 CatalyticMatching.General CatalyticMatching.Impl

namespace CatalyticNC2.SolPrimBase

variable {x : List Bool} {w : ℕ}

/-! ### Pure layer: positions inside the input -/

/-- The list `u` occurs in `x` at offset `a`. -/
def At (x : List Bool) (a : ℕ) (u : List Bool) : Prop := ∀ j, j < u.length → x[a + j]? = u[j]?

theorem At.lt {x u : List Bool} {a j : ℕ} (h : At x a u) (hj : j < u.length) :
    a + j < x.length := by
  by_contra hge
  have h1 := h j hj
  rw [List.getElem?_eq_none (by omega), List.getElem?_eq_getElem hj] at h1
  exact absurd h1 (by simp)

theorem At.bit {x u : List Bool} {a j : ℕ} (h : At x a u) (hj : j < u.length) :
    inBit x (a + j + 1) = u.getD j false := by
  unfold inBit
  rw [if_neg (by omega), Nat.add_sub_cancel, List.getD_eq_getElem?_getD,
    List.getD_eq_getElem?_getD, h j hj]

theorem At.left {x u v : List Bool} {a : ℕ} (h : At x a (u ++ v)) : At x a u := fun j hj => by
  rw [h j (by rw [List.length_append]; omega), List.getElem?_append_left hj]

theorem At.right {x u v : List Bool} {a : ℕ} (h : At x a (u ++ v)) :
    At x (a + u.length) v := fun j hj => by
  have h1 := h (u.length + j) (by rw [List.length_append]; omega)
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left] at h1
  rw [Nat.add_assoc]; exact h1

theorem At.trans {x u v : List Bool} {a b : ℕ} (h1 : At x a u) (h2 : At u b v) :
    At x (a + b) v := fun j hj => by
  have hb := h2.lt hj
  rw [Nat.add_assoc, h1 (b + j) hb, h2 j hj]

theorem At.cast {x u : List Bool} {a a' : ℕ} (h : At x a u) (e : a = a') : At x a' u := e ▸ h

theorem at_self_append (l u : List Bool) : At (l ++ u) l.length u := fun j _ => by
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]

theorem unary_length (k : ℕ) : (unary k).length = k + 1 := by simp [unary]

theorem unary_getD_lt {j k : ℕ} (h : j < k) : (unary k).getD j false = true := by
  unfold unary
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using h)]
  simp [h]

theorem unary_getD_self (k : ℕ) : (unary k).getD k false = false := by
  unfold unary
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp)]
  simp

theorem At.one {x : List Bool} {a k j : ℕ} (h : At x a (unary k)) (hj : j < k) :
    inBit x (a + j + 1) = true := by
  rw [h.bit (by rw [unary_length]; omega), unary_getD_lt hj]

theorem At.zero {x : List Bool} {a k : ℕ} (h : At x a (unary k)) :
    inBit x (a + k + 1) = false := by
  rw [h.bit (by rw [unary_length]; omega), unary_getD_self]

theorem At.ulen {x : List Bool} {a k : ℕ} (h : At x a (unary k)) : a + k < x.length :=
  h.lt (by rw [unary_length]; omega)

theorem at_input {x : List Bool} {a i : ℕ} (h : At x a (Gate.input i).encode) :
    inBit x (a + 1) = false ∧ inBit x (a + 2) = false ∧ At x (a + 2) (unary i) := by
  have h' : At x a ([false, false] ++ unary i) := h
  exact ⟨h'.left.bit (j := 0) (by simp), h'.left.bit (j := 1) (by simp), h'.right⟩

theorem at_input_le {x : List Bool} {a i : ℕ} (h : At x a (Gate.input i).encode) :
    a + i + 3 ≤ x.length := by
  have := (at_input h).2.2.ulen
  omega

theorem at_const {x : List Bool} {a : ℕ} {b : Bool} (h : At x a (Gate.const b).encode) :
    inBit x (a + 1) = false ∧ inBit x (a + 2) = true ∧ inBit x (a + 3) = b ∧
      a + 2 < x.length := by
  have h' : At x a [false, true, b] := h
  exact ⟨h'.bit (j := 0) (by simp), h'.bit (j := 1) (by simp), h'.bit (j := 2) (by simp),
    h'.lt (j := 2) (by simp)⟩

theorem at_op {x : List Bool} {a l r : ℕ} {f : Bool → Bool → Bool}
    (h : At x a (Gate.op f l r).encode) :
    inBit x (a + 1) = true ∧ At x (a + 5) (unary l) ∧ At x (a + 5 + (l + 1)) (unary r) := by
  have h' : At x a (([true, f false false, f false true, f true false, f true true] ++ unary l) ++
      unary r) := h
  refine ⟨h'.left.left.bit (j := 0) (by simp), h'.left.right, ?_⟩
  exact h'.right.cast (by
    rw [List.length_append, unary_length]
    simp only [List.length_cons, List.length_nil]; omega)

theorem enc_len_input (i : ℕ) : (Gate.input i).encode.length = i + 3 := by
  simp [Gate.encode, unary]

theorem enc_len_const (b : Bool) : (Gate.const b).encode.length = 3 := by
  simp [Gate.encode]

theorem enc_len_op (f : Bool → Bool → Bool) (l r : ℕ) :
    (Gate.op f l r).encode.length = l + r + 7 := by
  simp [Gate.encode, unary]; omega

/-- Offset of the record of gate `g` inside the concatenated gate records. -/
def gpos (C : List Gate) (g : ℕ) : ℕ := ((C.take g).flatMap Gate.encode).length

theorem gpos_zero (C : List Gate) : gpos C 0 = 0 := by simp [gpos]

theorem gpos_len (C : List Gate) : gpos C C.length = (C.flatMap Gate.encode).length := by
  simp [gpos]

theorem gpos_succ (C : List Gate) (g : ℕ) (hg : g < C.length) :
    gpos C (g + 1) = gpos C g + (C[g].encode).length := by
  unfold gpos
  rw [List.take_succ_eq_append_getElem hg, List.flatMap_append, List.length_append]
  simp

theorem at_gate (C : List Gate) (g : ℕ) (hg : g < C.length) :
    At (C.flatMap Gate.encode) (gpos C g) (C[g].encode) := by
  have h2 : C.flatMap Gate.encode = (C.take g).flatMap Gate.encode ++
      (C[g].encode ++ (C.drop (g + 1)).flatMap Gate.encode) := by
    rw [← List.flatMap_cons, ← List.drop_eq_getElem_cons hg, ← List.flatMap_append,
      List.take_append_drop]
  rw [h2]
  exact (at_self_append _ _).left

/-- Offset in `pre ++ I.encode` of the first gate record. -/
def pg (pre : List Bool) (I : Instance) : ℕ := pre.length + I.depthBound + I.gates.length + 2

/-- Offset in `pre ++ I.encode` of the first input bit. -/
def pin (pre : List Bool) (I : Instance) : ℕ :=
  pg pre I + (I.gates.flatMap Gate.encode).length + I.input.length + 1

theorem shape (pre : List Bool) (I : Instance) :
    At (pre ++ I.encode) pre.length (unary I.depthBound) ∧
    At (pre ++ I.encode) (pre.length + I.depthBound + 1) (unary I.gates.length) ∧
    At (pre ++ I.encode) (pg pre I) (I.gates.flatMap Gate.encode) ∧
    At (pre ++ I.encode) (pg pre I + (I.gates.flatMap Gate.encode).length)
      (unary I.input.length) ∧
    At (pre ++ I.encode) (pin pre I) I.input ∧
    At (pre ++ I.encode) (pin pre I + I.input.length) (unary I.output) := by
  have h0 : At (pre ++ I.encode) pre.length
      (unary I.depthBound ++ unary I.gates.length ++ I.gates.flatMap Gate.encode ++
        unary I.input.length ++ I.input ++ unary I.output) := at_self_append _ _
  refine ⟨h0.left.left.left.left.left, ?_, ?_, ?_, ?_, ?_⟩
  · exact h0.left.left.left.left.right.cast (by rw [unary_length]; omega)
  · exact h0.left.left.left.right.cast (by
      simp only [List.length_append, unary_length, pg]; omega)
  · exact h0.left.left.right.cast (by
      simp only [List.length_append, unary_length, pg]; omega)
  · exact h0.left.right.cast (by
      simp only [List.length_append, unary_length, pg, pin]; omega)
  · exact h0.right.cast (by
      simp only [List.length_append, unary_length, pg, pin]; omega)

/-- The round-0 bit of a gate, read off its record, with `q` the head position of input bit 0. -/
def gbit (x : List Bool) (q : ℕ) : Gate → Bool
  | .input i => inBit x (q + i)
  | .const b => b
  | .op _ _ _ => false

theorem valid_input (I : Instance) (hV : I.Valid) (g : ℕ) (hg : g < I.gates.length) (i : ℕ)
    (hi : I.gates[g] = .input i) : i < I.input.length := by
  have hv := hV.2 g hg
  cases hd : I.depthBound with
  | zero =>
    rw [hd] at hv
    simpa [Circuit.valueWithin, List.getElem?_eq_getElem hg, hi] using hv
  | succ d =>
    rw [hd] at hv
    simpa [Circuit.valueWithin, List.getElem?_eq_getElem hg, hi] using hv

theorem round_gbit (pre : List Bool) (I : Instance) (hV : I.Valid) (g : ℕ)
    (hg : g < I.gates.length) :
    gbit (pre ++ I.encode) (pin pre I + 1) I.gates[g] = Circuit.round I.gates I.input 0 g := by
  have hin := (shape pre I).2.2.2.2.1
  have hvi := valid_input I hV g hg
  cases hgt : I.gates[g] with
  | input i =>
    have hi := hvi i hgt
    have hr : Circuit.round I.gates I.input 0 g = I.input.getD i false := by
      simp [Circuit.round, List.getElem?_eq_getElem hg, hgt]
    rw [hr]
    show inBit _ (pin pre I + 1 + i) = _
    rw [show pin pre I + 1 + i = pin pre I + i + 1 by omega]
    exact hin.bit hi
  | const b => simp [Circuit.round, List.getElem?_eq_getElem hg, hgt, gbit]
  | op f l r => simp [Circuit.round, List.getElem?_eq_getElem hg, hgt, gbit]

/-! ### Tape layer -/

theorem cat_step (c0 c : List Bool) (β : ℕ → Bool) (k : ℕ) (hk : k < c.length)
    (h : ∀ a, c.getD a false = if a < k then xor (c0.getD a false) (β a) else c0.getD a false) :
    ∀ a, (c.set k (xor (c.getD k false) (β k))).getD a false =
      if a < k + 1 then xor (c0.getD a false) (β a) else c0.getD a false := by
  intro a
  rw [List.getD_eq_getElem?_getD]
  by_cases hak : a = k
  · subst hak
    rw [List.getElem?_set_self hk, Option.getD_some, h a, if_neg (by omega), if_pos (by omega)]
  · rw [List.getElem?_set_ne (fun e => hak e.symm), ← List.getD_eq_getElem?_getD, h a]
    by_cases h1 : a < k
    · rw [if_pos h1, if_pos (by omega)]
    · rw [if_neg h1, if_neg (by omega)]

theorem ite_bool_congr {P : Bool → Prop} {u v : Bool} {inst1 : Decidable (P u)}
    {inst2 : Decidable (P v)} (h : u = v) :
    (if P u then (1 : ZMod 2) else 0) = if P v then 1 else 0 := by
  subst h; congr

theorem tape_post (I : Instance) (b L : ℕ)
    (ord : Finset (Fin (2 ^ (b + 1) - 1)) → ℕ → Fin (2 ^ (b + 1) - 1)) (c c' : List Bool)
    (h : ∀ a, c'.getD a false = if a < I.gates.length then
      xor (c.getD a false) (Circuit.round I.gates I.input 0 a) else c.getD a false) :
    (memOf (Layout.mk I.gates.length b L) c').buf =
      (applyPrim (b + 1) (fun _ => algOp I.gates I.input b ord)
        (roundVec I.gates I.input 0, 0) .base (memOf (Layout.mk I.gates.length b L) c)).buf ∧
    (memOf (Layout.mk I.gates.length b L) c').bank =
      (applyPrim (b + 1) (fun _ => algOp I.gates I.input b ord)
        (roundVec I.gates I.input 0, 0) .base (memOf (Layout.mk I.gates.length b L) c)).bank ∧
    (∀ a, ¬ (Layout.mk I.gates.length b L).Used a → c'.getD a false = c.getD a false) := by
  have hge : ∀ a, I.gates.length ≤ a → c'.getD a false = c.getD a false := fun a ha => by
    rw [h a, if_neg (by omega)]
  refine ⟨?_, ?_, ?_⟩
  · show (memOf (Layout.mk I.gates.length b L) c').buf =
      Function.update (memOf (Layout.mk I.gates.length b L) c).buf 1
        ((memOf (Layout.mk I.gates.length b L) c).buf 1 +
          ((roundVec I.gates I.input 0, 0) : Cell I.gates.length b))
    funext s
    by_cases hs : s = 1
    · subst hs
      rw [Function.update_self]
      refine Prod.ext ?_ ?_
      · funext g
        have hg' : c'.getD g.val false =
            xor (c.getD g.val false) (Circuit.round I.gates I.input 0 g.val) := by
          rw [h g.val, if_pos g.isLt]
        have hL : 1 ≤ L + 1 := Nat.le_add_left 1 L
        have h11 : (1 : ZMod 2) + 1 = 0 := by decide
        simp only [memOf, Layout.bufAddr, roundVec, Prod.fst_add, Pi.add_apply, Nat.sub_self,
          Nat.zero_mul, Nat.zero_add, hg']
        cases c.getD g.val false <;> cases Circuit.round I.gates I.input 0 g.val <;>
          simp [hL, h11]
      · simp [memOf]
    · rw [Function.update_of_ne hs]
      refine Prod.ext ?_ rfl
      funext g
      by_cases h1 : 1 ≤ s
      · have hle : I.gates.length ≤ (s - 1) * I.gates.length + g.val := by
          have h2 : 1 ≤ s - 1 := by omega
          calc I.gates.length = 1 * I.gates.length := (Nat.one_mul _).symm
            _ ≤ (s - 1) * I.gates.length := Nat.mul_le_mul_right _ h2
            _ ≤ _ := Nat.le_add_right _ _
        exact ite_bool_congr (P := fun t => 1 ≤ s ∧ s ≤ L + 1 ∧ t = true) (hge _ hle)
      · simp only [memOf, h1, false_and, if_false]
  · show (memOf (Layout.mk I.gates.length b L) c').bank =
      (memOf (Layout.mk I.gates.length b L) c).bank
    funext s j
    refine Prod.ext rfl ?_
    funext g X σ
    have hb : I.gates.length ≤ (Layout.mk I.gates.length b L).bankAddr s j g.val X σ := by
      have h2 : I.gates.length ≤ (L + 1) * I.gates.length :=
        Nat.le_mul_of_pos_left _ (Nat.succ_pos L)
      unfold Layout.bankAddr
      exact le_trans h2 (le_trans (Nat.le_add_right _ _)
        (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
    exact ite_bool_congr (P := fun t => 1 ≤ s ∧ s ≤ L ∧ 1 ≤ j ∧ j ≤ b ∧ InLevel j X ∧ t = true)
      (hge _ hb)
  · intro a ha
    apply hge
    by_contra hlt
    exact ha (Or.inl ⟨1, a, le_rfl, Nat.le_add_left 1 L, Nat.lt_of_not_le hlt, by
      simp [Layout.bufAddr]⟩)

/-! ### Time arithmetic -/

/-- Bound for counting one unary field. -/
def cU (N : ℕ) : ℕ := N * (6 * N + 3)

/-- Bound for processing one gate record. -/
def gB (N : ℕ) : ℕ := 2 * cU N + 18 * N + 10

theorem cnt_time (N j : ℕ) : (6 * N + 1) + (j + 1) * (6 * N + 2 + 1) ≤ (j + 2) * (6 * N + 3) := by
  nlinarith [Nat.zero_le (N * j)]

theorem time_poly (N : ℕ) (hN : 2 ≤ N) :
    3 * cU N + N * (gB N + 2) + 12 + N * (gB N + 4 + 2) ≤ 100 * N ^ 3 := by
  unfold gB cU
  have h2 : 2 * N ≤ N * N := Nat.mul_le_mul_right N hN
  have h3 : 2 * (N * N) ≤ N * (N * N) := Nat.mul_le_mul_right (N * N) hN
  have h4 : 4 ≤ N * N := by nlinarith
  nlinarith

theorem size_le (G b L n : ℕ) (hn : 2 ≤ n) (hG : G ≤ n) :
    (Layout.mk G b L).size ≤ (L + 1) * n ^ 300 * 2 ^ (300 * b) := by
  simp only [Layout.size, Layout.block, Layout.E, Layout.W]
  have hb : b ≤ 2 ^ b := Nat.lt_two_pow_self.le
  have h1 : (2 ^ (b + 1)) ^ 128 * (2 ^ b) ^ 128 = 2 ^ 128 * 2 ^ (256 * b) := by ring
  have h2 : (2 : ℕ) ^ 128 ≤ n ^ 128 := Nat.pow_le_pow_left hn 128
  have h3 : 2 ^ (300 * b) = 2 ^ b * 2 ^ (256 * b) * 2 ^ (43 * b) := by ring
  have h4 : n ^ 300 = n * n ^ 128 * n ^ 170 * n := by ring
  have hA : 1 ≤ 2 ^ b := Nat.one_le_two_pow
  have hC : 1 ≤ 2 ^ (256 * b) := Nat.one_le_two_pow
  have hD : 1 ≤ 2 ^ (43 * b) := Nat.one_le_two_pow
  have hP : 1 ≤ n ^ 128 := Nat.one_le_pow _ _ (by omega)
  have hQ : 1 ≤ n ^ 170 := Nat.one_le_pow _ _ (by omega)
  rw [h1, h3, h4]
  generalize 2 ^ b = A at *
  generalize 2 ^ (256 * b) = C at *
  generalize 2 ^ (43 * b) = D at *
  generalize n ^ 128 = P at *
  generalize n ^ 170 = Q at *
  generalize (2 : ℕ) ^ 128 = T at *
  have hX : 1 ≤ A * P * C := Nat.mul_pos (Nat.mul_pos hA hP) hC
  have hQD : 2 ≤ Q * D * n := by
    calc 2 ≤ n := hn
      _ = 1 * n := (Nat.one_mul n).symm
      _ ≤ Q * D * n := Nat.mul_le_mul (Nat.mul_pos hQ hD) le_rfl
  calc (L + 1) * G + L * b * G * (T * C)
      ≤ (L + 1) * n + (L + 1) * A * n * (P * C) :=
        Nat.add_le_add (Nat.mul_le_mul le_rfl hG)
          (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_succ L) hb) hG)
            (Nat.mul_le_mul h2 le_rfl))
    _ = (L + 1) * n * 1 + (L + 1) * n * (A * P * C) := by ring
    _ ≤ (L + 1) * n * (A * P * C) + (L + 1) * n * (A * P * C) :=
        Nat.add_le_add (Nat.mul_le_mul le_rfl hX) le_rfl
    _ = (L + 1) * n * (A * P * C) * 2 := by ring
    _ ≤ (L + 1) * n * (A * P * C) * (Q * D * n) := Nat.mul_le_mul le_rfl hQD
    _ = (L + 1) * (n * P * Q * n) * (A * C * D) := by ring

theorem final_bound (L b n G ch T : ℕ) (hn : 2 ≤ n) (hG : G ≤ n)
    (hch : ch ≤ (Layout.mk G b L).size) (hT : T ≤ 2 * ch + 100 * (n + 2) ^ 3) :
    T ≤ ((L + 1) * n * 2 ^ b) ^ 302 := by
  have hsz := size_le G b L n hn hG
  have hnA : n ≤ (L + 1) * n * 2 ^ b := by
    calc n = 1 * n * 1 := by ring
      _ ≤ (L + 1) * n * 2 ^ b :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.succ_pos L) le_rfl) Nat.one_le_two_pow
  have h1 : (L + 1) * n ^ 300 * 2 ^ (300 * b) ≤ ((L + 1) * n * 2 ^ b) ^ 300 := by
    rw [mul_pow, mul_pow, ← pow_mul]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_self_pow (by norm_num) _) le_rfl)
      (le_of_eq (by rw [Nat.mul_comm]))
  have h2 : 100 * (n + 2) ^ 3 ≤ n ^ 13 := by
    have h8 : (n + 2) ^ 3 ≤ (2 * n) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have h10 : 2 ^ 10 ≤ n ^ 10 := Nat.pow_le_pow_left hn 10
    calc 100 * (n + 2) ^ 3 ≤ 100 * (2 * n) ^ 3 := Nat.mul_le_mul_left _ h8
      _ = 800 * n ^ 3 := by ring
      _ ≤ 2 ^ 10 * n ^ 3 := Nat.mul_le_mul_right _ (by norm_num)
      _ ≤ n ^ 10 * n ^ 3 := Nat.mul_le_mul_right _ h10
      _ = n ^ 13 := by ring
  generalize (L + 1) * n * 2 ^ b = A at *
  have hA2 : 2 ≤ A := le_trans hn hnA
  have h3 : n ^ 13 ≤ A ^ 300 :=
    le_trans (Nat.pow_le_pow_left hnA 13) (Nat.pow_le_pow_right (by omega) (by norm_num))
  have h4 : 3 ≤ A ^ 2 := by nlinarith
  calc T ≤ 2 * ch + 100 * (n + 2) ^ 3 := hT
    _ ≤ 2 * A ^ 300 + A ^ 300 := by omega
    _ = 3 * A ^ 300 := by ring
    _ ≤ A ^ 2 * A ^ 300 := Nat.mul_le_mul_right _ h4
    _ = A ^ 302 := by ring

/-! ### Registers and frames -/

def rH : Reg := rg 64
def rD : Reg := rg 72
def rZ : Reg := rg 73
def rT : Reg := rg 74
def rP : Reg := rg 75
def rQ : Reg := rg 76
def rG : Reg := rg 77
def rI : Reg := rg 78
def rS : Reg := rg 79

instance scrDec (tb k : ℕ) (q : Reg) : Decidable (Scr tb k q) :=
  inferInstanceAs (Decidable (tb ≤ q.val ∧ q.val < tb + k))

/-- Registers, catalytic tape, output and catalytic head are untouched outside `S`. -/
def Fr (S : Reg → Prop) (s s' : St NR) : Prop :=
  (∀ q, ¬ S q → s'.reg q = s.reg q) ∧ s'.cat = s.cat ∧ s'.out = s.out ∧ s'.ch = s.ch

theorem Fr.refl (S : Reg → Prop) (s : St NR) : Fr S s s := ⟨fun _ _ => rfl, rfl, rfl, rfl⟩

theorem Fr.trans {S : Reg → Prop} {s₁ s₂ s₃ : St NR} (h₁ : Fr S s₁ s₂) (h₂ : Fr S s₂ s₃) :
    Fr S s₁ s₃ :=
  ⟨fun q hq => (h₂.1 q hq).trans (h₁.1 q hq), h₂.2.1.trans h₁.2.1, h₂.2.2.1.trans h₁.2.2.1,
    h₂.2.2.2.trans h₁.2.2.2⟩

theorem Fr.mono {S S' : Reg → Prop} {s s' : St NR} (h : Fr S s s') (hS : ∀ q, S q → S' q) :
    Fr S' s s' :=
  ⟨fun q hq => h.1 q (fun h' => hq (hS q h')), h.2⟩

theorem Fr.set {S : Reg → Prop} {s₀ s : St NR} (h : Fr S s₀ s) {r : Reg} (hr : S r) (v : ℕ) :
    Fr S s₀ (setReg s r v) :=
  ⟨fun q hq => by
    rw [setReg_reg_ne _ _ (fun (e : q = r) => hq (e ▸ hr))]; exact h.1 q hq, h.2.1, h.2.2.1,
    h.2.2.2⟩

theorem Fr.ih {S : Reg → Prop} {s₀ s : St NR} (h : Fr S s₀ s) (v : ℕ) :
    Fr S s₀ { s with ih := v } := ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩

abbrev FR (q : Reg) : Prop := q = rD ∨ q = rH
abbrev FS (q : Reg) : Prop := q = rP ∨ q = rD ∨ q = rH

theorem FR_FS : ∀ q, FR q → FS q :=
  fun _ h => h.elim (fun h => Or.inr (Or.inl h)) (fun h => Or.inr (Or.inr h))

theorem FS_12 : ∀ q, FS q → Scr 64 12 q := by
  rintro q (rfl | rfl | rfl) <;> decide

theorem FR_12 : ∀ q, FR q → Scr 64 12 q := fun q h => FS_12 q (FR_FS q h)

theorem FSc_12 {c : Reg} (hc : Scr 64 12 c) : ∀ q, (FS q ∨ q = c) → Scr 64 12 q := by
  rintro q (h | rfl)
  · exact FS_12 q h
  · exact hc

theorem sem_inc_self (s : St NR) (r : Reg) :
    (Op.sem x w (.inc r) s).reg r = (s.reg r + 1) % 2 ^ w := by simp [Op.sem, setReg]

theorem sem_inc_ne (s : St NR) (r q : Reg) (h : q ≠ r) :
    (Op.sem x w (.inc r) s).reg q = s.reg q := by simp [Op.sem, setReg, h]

theorem sem_inc_val (s : St NR) (r : Reg) (v : ℕ) (h : s.reg r = v) (hv : v + 1 < 2 ^ w) :
    (Op.sem x w (.inc r) s).reg r = v + 1 := by
  rw [sem_inc_self, h, Nat.mod_eq_of_lt hv]

theorem sem_clr_self (s : St NR) (r : Reg) : (Op.sem x w (.clr r) s).reg r = 0 := by
  simp [Op.sem, setReg]

theorem sem_clr_ne (s : St NR) (r q : Reg) (h : q ≠ r) :
    (Op.sem x w (.clr r) s).reg q = s.reg q := by simp [Op.sem, setReg, h]

theorem sem_mov_self (s : St NR) (r t : Reg) : (Op.sem x w (.mov r t) s).reg r = s.reg t := by
  simp [Op.sem, setReg]

theorem sem_mov_ne (s : St NR) (r t q : Reg) (h : q ≠ r) :
    (Op.sem x w (.mov r t) s).reg q = s.reg q := by simp [Op.sem, setReg, h]

/-! ### Program fragments -/

theorem inSym_true (s : St NR) : Cond.eval x (.inSym (some true)) s = inBit x s.ih := by
  simp only [Cond.eval, inSymAt, inBit]
  by_cases h : s.ih = 0
  · simp [h]
  · rw [if_neg h, if_neg h, List.getD_eq_getElem?_getD]
    cases x[s.ih - 1]? with
    | none => rfl
    | some b => cases b <;> rfl

/-- `rD := ` the input bit at head position `reg p` (`0` at position `0` or beyond the end). -/
def rdAt (p : Reg) : Prog NR :=
  .seq inHome (.seq (.op (.mov rH p)) (.seq (inFwd rH)
    (.ite (.inSym (some true)) (.seq (.op (.clr rD)) (.op (.inc rD))) (.op (.clr rD)))))

theorem rdAt_spec (p : Reg) (hw : 1 < 2 ^ w) (s : St NR)
    (hok : RegOK w s) (hih : s.ih ≤ x.length + 1) (hp : s.reg p ≤ x.length + 1) :
    ∃ s' t, Exec x w (rdAt p) s s' t ∧ s'.reg rD = (if inBit x (s.reg p) then 1 else 0) ∧
      Fr FR s s' ∧ RegOK w s' ∧ s'.ih ≤ x.length + 1 ∧ t ≤ 6 * (x.length + 2) := by
  have h1 := exec_inHome (x := x) (w := w) s.ih s rfl
  obtain ⟨s1, hs1⟩ : ∃ s1 : St NR, s1 = { s with ih := 0 } := ⟨_, rfl⟩
  rw [← hs1] at h1
  have ok1 : RegOK w s1 := by rw [hs1]; exact hok
  have f1 : Fr FR s s1 := by rw [hs1]; exact (Fr.refl _ s).ih 0
  have p1 : s1.reg p = s.reg p := by rw [hs1]
  have i1 : s1.ih = 0 := by rw [hs1]
  obtain ⟨s2, hs2⟩ : ∃ s2 : St NR, s2 = setReg s1 rH (s1.reg p) := ⟨_, rfl⟩
  have h2 : Exec x w (.op (.mov rH p)) s1 s2 1 := by rw [hs2]; exact .op _ _
  have ok2 : RegOK w s2 := by rw [hs2]; exact ok1.setReg (ok1 p)
  have f2 : Fr FR s s2 := by rw [hs2]; exact f1.set (Or.inr rfl) _
  have H2 : s2.reg rH = s.reg p := by rw [hs2, setReg_reg_self, p1]
  have i2 : s2.ih = 0 := by rw [hs2]; exact i1
  have h3 := exec_inFwd (x := x) (w := w) rH (s.reg p) s2 H2 (by rw [i2]; omega)
  obtain ⟨s3, hs3⟩ : ∃ s3 : St NR, s3 = { setReg s2 rH 0 with ih := s2.ih + s.reg p } :=
    ⟨_, rfl⟩
  rw [← hs3] at h3
  have ok3 : RegOK w s3 := by rw [hs3]; exact ok2.setReg (by omega)
  have f3 : Fr FR s s3 := by rw [hs3]; exact (f2.set (Or.inr rfl) 0).ih _
  have i3 : s3.ih = s.reg p := by
    rw [hs3]; show s2.ih + s.reg p = _; rw [i2, Nat.zero_add]
  have c3 : Cond.eval x (.inSym (some true)) s3 = inBit x (s.reg p) := by rw [inSym_true, i3]
  cases hb : inBit x (s.reg p) with
  | true =>
    rw [hb] at c3
    refine ⟨_, _, .seq h1 (.seq h2 (.seq h3 (.iteT c3 (.seq (.op (.clr rD) _) (.op (.inc rD) _))))),
      ?_, ?_, (ok3.sem _).sem _, ?_, ?_⟩
    · rw [sem_inc_self, sem_clr_self, if_pos rfl]; exact Nat.mod_eq_of_lt hw
    · exact (f3.set (Or.inl rfl) _).set (Or.inl rfl) _
    · show s3.ih ≤ x.length + 1
      rw [i3]; exact hp
    · omega
  | false =>
    rw [hb] at c3
    refine ⟨_, _, .seq h1 (.seq h2 (.seq h3 (.iteF c3 (.op (.clr rD) _)))),
      ?_, ?_, ok3.sem _, ?_, ?_⟩
    · rw [sem_clr_self]; rfl
    · exact f3.set (Or.inl rfl) _
    · show s3.ih ≤ x.length + 1
      rw [i3]; exact hp
    · omega

/-- Read the bit at head position `rP` into `rD` and advance `rP`. -/
def nx : Prog NR := .seq (rdAt rP) (.op (.inc rP))

theorem nx_spec (hn : x.length + 2 < 2 ^ w) (s : St NR) (p : ℕ) (hok : RegOK w s)
    (hih : s.ih ≤ x.length + 1) (hP : s.reg rP = p) (hp : p ≤ x.length) :
    ∃ s' t, Exec x w nx s s' t ∧ s'.reg rP = p + 1 ∧
      s'.reg rD = (if inBit x p then 1 else 0) ∧ Fr FS s s' ∧ RegOK w s' ∧
      s'.ih ≤ x.length + 1 ∧ t ≤ 6 * (x.length + 2) + 1 := by
  obtain ⟨s1, t1, he1, hD1, hF1, hok1, hih1, ht1⟩ :=
    rdAt_spec rP (by omega) s hok hih (by omega)
  have hP1 : s1.reg rP = p := (hF1.1 rP (by decide)).trans hP
  refine ⟨_, _, .seq he1 (.op (.inc rP) _), ?_, ?_, ?_, hok1.sem _, hih1, by omega⟩
  · rw [sem_inc_self, hP1]; exact Nat.mod_eq_of_lt (by omega)
  · rw [sem_inc_ne _ _ _ (by decide), hD1, hP]
  · exact (hF1.mono FR_FS).set (Or.inl rfl) _

/-- With `rP` at the start of a unary field `1^k 0`: add `k` to `c` and move `rP` past the field. -/
def cntU (c : Reg) : Prog NR := .seq nx (.loop (.neg (.zero rD)) (.seq (.op (.inc c)) nx))

theorem cntU_spec (c : Reg) (hc : ¬ FS c) (hn : x.length + 2 < 2 ^ w) (s : St NR) (a k v : ℕ)
    (hok : RegOK w s) (hih : s.ih ≤ x.length + 1) (hP : s.reg rP = a + 1)
    (hat : At x a (unary k)) (hv : s.reg c = v) (hvk : v + k < 2 ^ w) :
    ∃ s' t, Exec x w (cntU c) s s' t ∧ s'.reg rP = a + k + 2 ∧ s'.reg c = v + k ∧
      Fr (fun q => FS q ∨ q = c) s s' ∧ RegOK w s' ∧ s'.ih ≤ x.length + 1 ∧
      t ≤ cU (x.length + 2) := by
  have hlen := hat.ulen
  have hPc : rP ≠ c := fun e => hc (Or.inl e.symm)
  obtain ⟨s1, t1, he1, hP1, hD1, hF1, hok1, hih1, ht1⟩ :=
    nx_spec hn s (a + 1) hok hih hP (by omega)
  have hc1 : s1.reg c = v := (hF1.1 c hc).trans hv
  have hloop := Terminates.loop (x := x) (w := w) (c := .neg (.zero rD))
    (p := .seq (.op (.inc c)) nx)
    (fun s' => ∃ j, j ≤ k ∧ s'.reg rP = a + j + 2 ∧ s'.reg c = v + j ∧
      s'.reg rD = (if inBit x (a + j + 1) then 1 else 0) ∧
      Fr (fun q => FS q ∨ q = c) s s' ∧ RegOK w s' ∧ s'.ih ≤ x.length + 1)
    (fun s' => a + k + 2 - s'.reg rP) (6 * (x.length + 2) + 2)
    (by
      rintro s' ⟨j, hj, hPj, hcj, hDj, hFj, hokj, hihj⟩ hcond
      have hbit : inBit x (a + j + 1) = true := by
        by_contra hb
        rw [Bool.not_eq_true] at hb
        rw [hb] at hDj
        simp [Cond.eval, hDj] at hcond
      have hjk : j < k := by
        rcases Nat.lt_or_ge j k with h | h
        · exact h
        · have hjk' : j = k := le_antisymm hj h
          subst hjk'
          rw [hat.zero] at hbit
          exact absurd hbit (by simp)
      obtain ⟨s2, hs2⟩ : ∃ s2 : St NR, s2 = Op.sem x w (.inc c) s' := ⟨_, rfl⟩
      have he2 : Exec x w (.op (.inc c)) s' s2 1 := by rw [hs2]; exact .op _ _
      have hc2 : s2.reg c = v + j + 1 := by
        rw [hs2]; exact sem_inc_val _ _ _ hcj (by omega)
      have hP2 : s2.reg rP = a + j + 2 := by rw [hs2, sem_inc_ne _ _ _ hPc, hPj]
      have hok2 : RegOK w s2 := by rw [hs2]; exact hokj.sem _
      have hih2 : s2.ih ≤ x.length + 1 := by rw [hs2]; exact hihj
      have hF2 : Fr (fun q => FS q ∨ q = c) s s2 := by
        rw [hs2]; exact hFj.set (Or.inr rfl) _
      obtain ⟨s3, t3, he3, hP3, hD3, hF3, hok3, hih3, ht3⟩ :=
        nx_spec hn s2 (a + j + 2) hok2 hih2 hP2 (by omega)
      refine ⟨s3, 1 + t3, .seq he2 he3,
        ⟨⟨j + 1, hjk, ?_, ?_, ?_, ?_, hok3, hih3⟩, ?_⟩, by omega⟩
      · rw [hP3]; omega
      · rw [hF3.1 c hc, hc2]; omega
      · rw [hD3, show a + (j + 1) + 1 = a + j + 2 by omega]
      · exact hF2.trans (hF3.mono (fun q h => Or.inl h))
      · show a + k + 2 - s3.reg rP < a + k + 2 - s'.reg rP
        rw [hP3, hPj]; omega)
  obtain ⟨s4, t4, he4, ⟨⟨j, hj, hPj, hcj, hDj, hFj, hokj, hihj⟩, hcond⟩, ht4⟩ := hloop s1
    ⟨0, Nat.zero_le _, hP1, hc1, hD1, hF1.mono (fun q h => Or.inl h), hok1, hih1⟩
  have hD0 : s4.reg rD = 0 := by simpa [Cond.eval] using hcond
  have hjk : j = k := by
    rcases Nat.lt_or_ge j k with h | h
    · rw [hat.one h, if_pos rfl] at hDj
      rw [hDj] at hD0
      exact absurd hD0 (by norm_num)
    · exact le_antisymm hj h
  subst hjk
  refine ⟨s4, t1 + t4, .seq he1 he4, hPj, hcj, hFj, hokj, hihj, ?_⟩
  rw [hP1] at ht4
  have e : a + j + 2 - (a + 1 + 1) + 1 = j + 1 := by omega
  rw [e] at ht4
  unfold cU
  calc t1 + t4 ≤ (6 * (x.length + 2) + 1) + (j + 1) * (6 * (x.length + 2) + 2 + 1) :=
        Nat.add_le_add ht1 ht4
    _ ≤ (j + 2) * (6 * (x.length + 2) + 3) := cnt_time _ _
    _ ≤ (x.length + 2) * (6 * (x.length + 2) + 3) := Nat.mul_le_mul_right _ (by omega)

/-- `c := k` for the unary field `1^k 0` at `rP`, and move `rP` past it. -/
def clrCnt (c : Reg) : Prog NR := .seq (.op (.clr c)) (cntU c)

theorem clrCnt_spec (c : Reg) (hc : ¬ FS c) (hn : x.length + 2 < 2 ^ w) (s : St NR) (a k : ℕ)
    (hok : RegOK w s) (hih : s.ih ≤ x.length + 1) (hP : s.reg rP = a + 1)
    (hat : At x a (unary k)) :
    ∃ s' t, Exec x w (clrCnt c) s s' t ∧ s'.reg rP = a + k + 2 ∧ s'.reg c = k ∧
      Fr (fun q => FS q ∨ q = c) s s' ∧ RegOK w s' ∧ s'.ih ≤ x.length + 1 ∧
      t ≤ cU (x.length + 2) + 1 := by
  have hlen := hat.ulen
  have hPc : rP ≠ c := fun e => hc (Or.inl e.symm)
  obtain ⟨s1, hs1⟩ : ∃ s1 : St NR, s1 = Op.sem x w (.clr c) s := ⟨_, rfl⟩
  have he1 : Exec x w (.op (.clr c)) s s1 1 := by rw [hs1]; exact .op _ _
  have hc1 : s1.reg c = 0 := by rw [hs1, sem_clr_self]
  have hP1 : s1.reg rP = a + 1 := by rw [hs1, sem_clr_ne _ _ _ hPc, hP]
  have hok1 : RegOK w s1 := by rw [hs1]; exact hok.sem _
  have hih1 : s1.ih ≤ x.length + 1 := by rw [hs1]; exact hih
  have hF1 : Fr (fun q => FS q ∨ q = c) s s1 := by
    rw [hs1]; exact (Fr.refl _ s).set (Or.inr rfl) _
  obtain ⟨s2, t2, he2, hP2, hc2, hF2, hok2, hih2, ht2⟩ :=
    cntU_spec c hc hn s1 a k 0 hok1 hih1 hP1 hat hc1 (by omega)
  exact ⟨s2, _, .seq he1 he2, hP2, by rw [hc2, Nat.zero_add], hF1.trans hF2, hok2, hih2,
    by omega⟩

def adv4 : Prog NR :=
  .seq (.op (.inc rP)) (.seq (.op (.inc rP)) (.seq (.op (.inc rP)) (.op (.inc rP))))

/-- With `rP` at the start of a gate record and `rQ = q`: `rD :=` the gate's round-0 bit (reading
input bit `i` at head position `q + i`), and move `rP` past the record. -/
def gateBit : Prog NR :=
  .seq nx (.ite (.zero rD)
    (.seq nx (.ite (.zero rD)
      (.seq (.op (.mov rT rQ)) (.seq (cntU rT) (rdAt rT)))
      nx))
    (.seq adv4 (.seq (clrCnt rZ) (.seq (clrCnt rZ) (.op (.clr rD))))))

theorem gateBit_spec (hn : x.length + 2 < 2 ^ w) (s : St NR) (a q : ℕ) (gt : Gate)
    (hok : RegOK w s) (hih : s.ih ≤ x.length + 1) (hP : s.reg rP = a + 1)
    (hat : At x a gt.encode) (hQ : s.reg rQ = q)
    (hq : ∀ i, gt = .input i → q + i ≤ x.length + 1) :
    ∃ s' t, Exec x w gateBit s s' t ∧ s'.reg rP = a + gt.encode.length + 1 ∧
      s'.reg rD = (if gbit x q gt then 1 else 0) ∧ Fr (Scr 64 12) s s' ∧ RegOK w s' ∧
      s'.ih ≤ x.length + 1 ∧ t ≤ gB (x.length + 2) := by
  cases gt with
  | input i =>
    obtain ⟨hb1, hb2, hu⟩ := at_input hat
    have hlen := hu.ulen
    have hqi := hq i rfl
    obtain ⟨s1, t1, he1, hP1, hD1, hF1, hok1, hih1, ht1⟩ :=
      nx_spec hn s (a + 1) hok hih hP (by omega)
    rw [hb1] at hD1
    have c1 : Cond.eval x (.zero rD) s1 = true := by simp [Cond.eval, hD1]
    obtain ⟨s2, t2, he2, hP2, hD2, hF2, hok2, hih2, ht2⟩ :=
      nx_spec hn s1 (a + 2) hok1 hih1 hP1 (by omega)
    rw [hb2] at hD2
    have c2 : Cond.eval x (.zero rD) s2 = true := by simp [Cond.eval, hD2]
    have hQ2 : s2.reg rQ = q := by rw [hF2.1 rQ (by decide), hF1.1 rQ (by decide), hQ]
    obtain ⟨s3, hs3⟩ : ∃ s3 : St NR, s3 = Op.sem x w (.mov rT rQ) s2 := ⟨_, rfl⟩
    have he3 : Exec x w (.op (.mov rT rQ)) s2 s3 1 := by rw [hs3]; exact .op _ _
    have hT3 : s3.reg rT = q := by rw [hs3, sem_mov_self, hQ2]
    have hP3 : s3.reg rP = a + 2 + 1 := by rw [hs3, sem_mov_ne _ _ _ _ (by decide), hP2]
    have hok3 : RegOK w s3 := by rw [hs3]; exact hok2.sem _
    have hih3 : s3.ih ≤ x.length + 1 := by rw [hs3]; exact hih2
    have hF3 : Fr (Scr 64 12) s2 s3 := by
      rw [hs3]; exact (Fr.refl _ s2).set (by decide) _
    obtain ⟨s4, t4, he4, hP4, hT4, hF4, hok4, hih4, ht4⟩ :=
      cntU_spec rT (by decide) hn s3 (a + 2) i q hok3 hih3 hP3 hu hT3 (by omega)
    obtain ⟨s5, t5, he5, hD5, hF5, hok5, hih5, ht5⟩ :=
      rdAt_spec rT (by omega) s4 hok4 hih4 (by rw [hT4]; exact hqi)
    refine ⟨s5, _, .seq he1 (.iteT c1 (.seq he2 (.iteT c2 (.seq he3 (.seq he4 he5))))),
      ?_, ?_, ?_, hok5, hih5, ?_⟩
    · rw [hF5.1 rP (by decide), hP4, enc_len_input]; omega
    · rw [hD5, hT4]; rfl
    · exact (((hF1.mono FS_12).trans (hF2.mono FS_12)).trans hF3).trans
        ((hF4.mono (FSc_12 (by decide))).trans (hF5.mono FR_12))
    · unfold gB; omega
  | const b =>
    obtain ⟨hb1, hb2, hb3, hlen⟩ := at_const hat
    obtain ⟨s1, t1, he1, hP1, hD1, hF1, hok1, hih1, ht1⟩ :=
      nx_spec hn s (a + 1) hok hih hP (by omega)
    rw [hb1] at hD1
    have c1 : Cond.eval x (.zero rD) s1 = true := by simp [Cond.eval, hD1]
    obtain ⟨s2, t2, he2, hP2, hD2, hF2, hok2, hih2, ht2⟩ :=
      nx_spec hn s1 (a + 2) hok1 hih1 hP1 (by omega)
    rw [hb2] at hD2
    have c2 : Cond.eval x (.zero rD) s2 = false := by simp [Cond.eval, hD2]
    obtain ⟨s3, t3, he3, hP3, hD3, hF3, hok3, hih3, ht3⟩ :=
      nx_spec hn s2 (a + 3) hok2 hih2 hP2 (by omega)
    rw [hb3] at hD3
    refine ⟨s3, _, .seq he1 (.iteT c1 (.seq he2 (.iteF c2 he3))), ?_, hD3, ?_, hok3, hih3, ?_⟩
    · rw [hP3, enc_len_const]
    · exact ((hF1.mono FS_12).trans (hF2.mono FS_12)).trans (hF3.mono FS_12)
    · unfold gB; omega
  | op f l r =>
    obtain ⟨hb1, hl, hr⟩ := at_op hat
    have hl' := hl.ulen
    have hr' := hr.ulen
    obtain ⟨s1, t1, he1, hP1, hD1, hF1, hok1, hih1, ht1⟩ :=
      nx_spec hn s (a + 1) hok hih hP (by omega)
    rw [hb1] at hD1
    have c1 : Cond.eval x (.zero rD) s1 = false := by simp [Cond.eval, hD1]
    obtain ⟨s2, hs2⟩ : ∃ s2 : St NR, s2 = Op.sem x w (.inc rP) (Op.sem x w (.inc rP)
      (Op.sem x w (.inc rP) (Op.sem x w (.inc rP) s1))) := ⟨_, rfl⟩
    have he2 : Exec x w adv4 s1 s2 (1 + (1 + (1 + 1))) := by
      rw [hs2]; exact .seq (.op _ _) (.seq (.op _ _) (.seq (.op _ _) (.op _ _)))
    have e1 := sem_inc_val (x := x) (w := w) s1 rP (a + 2) hP1 (by omega)
    have e2 := sem_inc_val (x := x) (w := w) _ rP (a + 3) e1 (by omega)
    have e3 := sem_inc_val (x := x) (w := w) _ rP (a + 4) e2 (by omega)
    have e4 := sem_inc_val (x := x) (w := w) _ rP (a + 5) e3 (by omega)
    have hP2 : s2.reg rP = a + 5 + 1 := by rw [hs2]; exact e4
    have hok2 : RegOK w s2 := by rw [hs2]; exact (((hok1.sem _).sem _).sem _).sem _
    have hih2 : s2.ih ≤ x.length + 1 := by rw [hs2]; exact hih1
    have hF2 : Fr (Scr 64 12) s1 s2 := by
      rw [hs2]
      exact ((((Fr.refl _ s1).set (by decide) _).set (by decide) _).set (by decide) _).set
        (by decide) _
    obtain ⟨s3, t3, he3, hP3, -, hF3, hok3, hih3, ht3⟩ :=
      clrCnt_spec rZ (by decide) hn s2 (a + 5) l hok2 hih2 hP2 hl
    obtain ⟨s4, t4, he4, hP4, -, hF4, hok4, hih4, ht4⟩ :=
      clrCnt_spec rZ (by decide) hn s3 (a + 5 + (l + 1)) r hok3 hih3 (hP3.trans (by omega)) hr
    refine ⟨_, _, .seq he1 (.iteF c1 (.seq he2 (.seq he3 (.seq he4 (.op (.clr rD) s4))))),
      ?_, ?_, ?_, hok4.sem _, hih4, ?_⟩
    · rw [sem_clr_ne _ _ _ (by decide), hP4, enc_len_op]; omega
    · rw [sem_clr_self]; rfl
    · exact (((hF1.mono FS_12).trans hF2).trans ((hF3.mono (FSc_12 (by decide))).trans
        (hF4.mono (FSc_12 (by decide))))).set (by decide) _
    · unfold gB; omega

/-- Flip the catalytic cell under the head if `rD ≠ 0`. -/
def flip : Prog NR :=
  .ite (.zero rD) .skip (.ite (.catSym (some true)) (.op (.catW false)) (.op (.catW true)))

theorem flip_spec (s : St NR) (k : ℕ) (β : Bool) (hch : s.ch = k) (hk : k < s.cat.length)
    (hD : s.reg rD = if β then 1 else 0) :
    ∃ s' t, Exec x w (.seq flip (.op .catR)) s s' t ∧ t ≤ 4 ∧ s'.reg = s.reg ∧ s'.ih = s.ih ∧
      s'.out = s.out ∧ s'.ch = k + 1 ∧ s'.cat = s.cat.set k (xor (s.cat.getD k false) β) := by
  have hget : s.cat.getD k false = s.cat[k] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
  cases β with
  | false =>
    have c1 : Cond.eval x (.zero rD) s = true := by simp [Cond.eval, hD]
    refine ⟨_, _, .seq (.iteT c1 (.skip s)) (.op .catR s), by omega, rfl, rfl, rfl, ?_, ?_⟩
    · show (if s.ch < s.cat.length then s.ch + 1 else s.ch) = k + 1
      rw [if_pos (by omega), hch]
    · show s.cat = _
      rw [Bool.xor_false, hget, List.set_getElem_self]
  | true =>
    have c1 : Cond.eval x (.zero rD) s = false := by simp [Cond.eval, hD]
    rcases Bool.eq_false_or_eq_true (s.cat[k]) with hv | hv
    · have c2 : Cond.eval x (.catSym (some true)) s = true := by
        simp [Cond.eval, hch, List.getElem?_eq_getElem hk, hv]
      refine ⟨_, _, .seq (.iteF c1 (.iteT c2 (.op (.catW false) s))) (.op .catR _), by omega,
        rfl, rfl, rfl, ?_, ?_⟩
      · show (if s.ch < (s.cat.set s.ch false).length then s.ch + 1 else s.ch) = k + 1
        rw [List.length_set, if_pos (by omega), hch]
      · show s.cat.set s.ch false = _
        rw [hch, hget, hv]; rfl
    · have c2 : Cond.eval x (.catSym (some true)) s = false := by
        simp [Cond.eval, hch, List.getElem?_eq_getElem hk, hv]
      refine ⟨_, _, .seq (.iteF c1 (.iteF c2 (.op (.catW true) s))) (.op .catR _), by omega,
        rfl, rfl, rfl, ?_, ?_⟩
      · show (if s.ch < (s.cat.set s.ch true).length then s.ch + 1 else s.ch) = k + 1
        rw [List.length_set, if_pos (by omega), hch]
      · show s.cat.set s.ch true = _
        rw [hch, hget, hv]; rfl

/-! ### The two passes -/

/-- First pass over the gate records (bits are discarded): only moves `rP` to the end. -/
theorem pass1_spec (pre : List Bool) (I : Instance) (x : List Bool) (hx : x = pre ++ I.encode)
    (hn : x.length + 2 < 2 ^ w) (s : St NR) (hok : RegOK w s) (hih : s.ih ≤ x.length + 1)
    (hP : s.reg rP = pg pre I + 1) (hQ : s.reg rQ = 0) (hI : s.reg rI = 0)
    (hG : s.reg rG = I.gates.length) :
    ∃ s' t, Exec x w (forUp rI rG gateBit) s s' t ∧
      s'.reg rP = pg pre I + (I.gates.flatMap Gate.encode).length + 1 ∧
      Fr (fun q => Scr 64 12 q ∨ q = rI) s s' ∧ RegOK w s' ∧ s'.ih ≤ x.length + 1 ∧
      t ≤ (x.length + 2) * (gB (x.length + 2) + 2) := by
  have hsh := shape pre I
  rw [← hx] at hsh
  obtain ⟨-, hGa, hfl, -, -, -⟩ := hsh
  have hGn := hGa.ulen
  have hloop := Terminates.forUp (x := x) (w := w) (i := rI) (n := rG) (body := gateBit)
    (fun k s' => (∀ q, q ≠ rI → s'.reg q < 2 ^ w) ∧ s'.ih ≤ x.length + 1 ∧
      s'.reg rP = pg pre I + gpos I.gates k + 1 ∧ s'.reg rQ = 0 ∧
      Fr (fun q => Scr 64 12 q ∨ q = rI) s s')
    I.gates.length (gB (x.length + 2)) (by omega)
    (by
      rintro k s' v ⟨h1, h2, h3, h4, h5⟩
      refine ⟨fun q hq => ?_, h2, ?_, ?_, h5.set (Or.inr rfl) v⟩
      · rw [setReg_reg_ne _ _ hq]; exact h1 q hq
      · rw [setReg_reg_ne _ _ (by decide)]; exact h3
      · rw [setReg_reg_ne _ _ (by decide)]; exact h4)
    (by
      rintro k s' hk ⟨h1, h2, h3, h4, h5⟩ hik hnk
      have hok' : RegOK w s' := by
        intro q
        by_cases hq : q = rI
        · rw [hq, hik]; omega
        · exact h1 q hq
      have hat : At x (pg pre I + gpos I.gates k) (I.gates[k].encode) :=
        hfl.trans (at_gate I.gates k hk)
      obtain ⟨s'', t, he, hP', -, hF', hok'', hih'', ht⟩ :=
        gateBit_spec hn s' (pg pre I + gpos I.gates k) 0 I.gates[k] hok' h2 h3 hat h4
          (fun i hi => by
            have h := hat
            rw [hi] at h
            have := at_input_le h
            omega)
      refine ⟨s'', t, he, ⟨⟨fun q _ => hok'' q, hih'', ?_, ?_, ?_⟩, ?_, ?_⟩, ht⟩
      · rw [hP', gpos_succ _ _ hk]; omega
      · rw [hF'.1 rQ (by decide), h4]
      · exact h5.trans (hF'.mono (fun q h => Or.inl h))
      · rw [hF'.1 rI (by decide), hik]
      · rw [hF'.1 rG (by decide), hnk])
    0 s (Nat.zero_le _)
    ⟨fun q _ => hok q, hih, by rw [hP, gpos_zero], hQ, Fr.refl _ s⟩ hI hG
  obtain ⟨s', t, he, ⟨⟨h1, h2, h3, -, h5⟩, hi', -⟩, ht⟩ := hloop
  refine ⟨s', t, he, by rw [h3, gpos_len], h5, ?_, h2, ?_⟩
  · intro q
    by_cases hq : q = rI
    · rw [hq, hi']; omega
    · exact h1 q hq
  · refine le_trans ht (Nat.mul_le_mul_right _ (by omega))

def body2 : Prog NR := .seq gateBit (.seq flip (.op .catR))

/-- Second pass: xor the round-0 bit of gate `g` into catalytic cell `g`, for every gate. -/
theorem pass2_spec (pre : List Bool) (I : Instance) (x : List Bool) (hx : x = pre ++ I.encode)
    (hV : I.Valid) (hn : x.length + 2 < 2 ^ w) (s : St NR) (hok : RegOK w s)
    (hih : s.ih ≤ x.length + 1) (hP : s.reg rP = pg pre I + 1)
    (hQ : s.reg rQ = pin pre I + 1) (hI : s.reg rI = 0) (hG : s.reg rG = I.gates.length)
    (hch : s.ch = 0) (hlen : I.gates.length ≤ s.cat.length) :
    ∃ s' t, Exec x w (forUp rI rG body2) s s' t ∧ RegOK w s' ∧ s'.ih ≤ x.length + 1 ∧
      (∀ q, ¬ Scr 64 16 q → s'.reg q = s.reg q) ∧ s'.out = s.out ∧
      s'.ch = I.gates.length ∧ s'.cat.length = s.cat.length ∧
      (∀ a, s'.cat.getD a false = if a < I.gates.length then
        xor (s.cat.getD a false) (Circuit.round I.gates I.input 0 a) else s.cat.getD a false) ∧
      t ≤ (x.length + 2) * (gB (x.length + 2) + 4 + 2) := by
  have hsh := shape pre I
  rw [← hx] at hsh
  obtain ⟨-, hGa, hfl, -, -, ho⟩ := hsh
  have hGn := hGa.ulen
  have hon := ho.ulen
  have hloop := Terminates.forUp (x := x) (w := w) (i := rI) (n := rG) (body := body2)
    (fun k s' => (∀ q, q ≠ rI → s'.reg q < 2 ^ w) ∧ s'.ih ≤ x.length + 1 ∧
      s'.reg rP = pg pre I + gpos I.gates k + 1 ∧ s'.reg rQ = pin pre I + 1 ∧
      (∀ q, ¬ Scr 64 16 q → s'.reg q = s.reg q) ∧ s'.out = s.out ∧ s'.ch = k ∧
      s'.cat.length = s.cat.length ∧
      (∀ a, s'.cat.getD a false = if a < k then
        xor (s.cat.getD a false) (Circuit.round I.gates I.input 0 a) else s.cat.getD a false))
    I.gates.length (gB (x.length + 2) + 4) (by omega)
    (by
      rintro k s' v ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
      refine ⟨fun q hq => ?_, h2, ?_, ?_, fun q hq => ?_, h6, h7, h8, h9⟩
      · rw [setReg_reg_ne _ _ hq]; exact h1 q hq
      · rw [setReg_reg_ne _ _ (by decide)]; exact h3
      · rw [setReg_reg_ne _ _ (by decide)]; exact h4
      · rw [setReg_reg_ne _ _ (fun e => hq (by rw [e]; decide))]; exact h5 q hq)
    (by
      rintro k s' hk ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ hik hnk
      have hok' : RegOK w s' := by
        intro q
        by_cases hq : q = rI
        · rw [hq, hik]; omega
        · exact h1 q hq
      have hat : At x (pg pre I + gpos I.gates k) (I.gates[k].encode) :=
        hfl.trans (at_gate I.gates k hk)
      obtain ⟨s1, t1, he1, hP1, hD1, hF1, hok1, hih1, ht1⟩ :=
        gateBit_spec hn s' (pg pre I + gpos I.gates k) (pin pre I + 1) I.gates[k] hok' h2 h3
          hat h4
          (fun i hi => by
            have := valid_input I hV k hk i hi
            omega)
      have hrb := round_gbit pre I hV k hk
      rw [← hx] at hrb
      rw [hrb] at hD1
      obtain ⟨s2, t2, he2, ht2, hreg, hih2, hout2, hch2, hcat2⟩ :=
        flip_spec (x := x) (w := w) s1 k (Circuit.round I.gates I.input 0 k)
          (hF1.2.2.2.trans h7) (by rw [hF1.2.1, h8]; omega) hD1
      refine ⟨s2, t1 + t2, .seq he1 he2,
        ⟨⟨fun q _ => ?_, ?_, ?_, ?_, fun q hq => ?_, ?_, hch2, ?_, ?_⟩, ?_, ?_⟩, by omega⟩
      · rw [hreg]; exact hok1 q
      · rw [hih2]; exact hih1
      · rw [hreg, hP1, gpos_succ _ _ hk]; omega
      · rw [hreg, hF1.1 rQ (by decide), h4]
      · rw [hreg, hF1.1 q (fun h => hq (scr_mono h (by norm_num))), h5 q hq]
      · rw [hout2, hF1.2.2.1, h6]
      · rw [hcat2, List.length_set, hF1.2.1, h8]
      · rw [hcat2, hF1.2.1]
        exact cat_step s.cat s'.cat _ k (by rw [h8]; omega) h9
      · rw [hreg, hF1.1 rI (by decide), hik]
      · rw [hreg, hF1.1 rG (by decide), hnk])
    0 s (Nat.zero_le _)
    ⟨fun q _ => hok q, hih, by rw [hP, gpos_zero], hQ, fun _ _ => rfl, rfl, hch, rfl,
      fun a => by rw [if_neg (Nat.not_lt_zero a)]⟩ hI hG
  obtain ⟨s', t, he, ⟨⟨h1, h2, -, -, h5, h6, h7, h8, h9⟩, hi', -⟩, ht⟩ := hloop
  refine ⟨s', t, he, ?_, h2, h5, h6, h7, h8, h9, ?_⟩
  · intro q
    by_cases hq : q = rI
    · rw [hq, hi']; omega
    · exact h1 q hq
  · refine le_trans ht (Nat.mul_le_mul_right _ (by omega))

/-! ### Setup: home the catalytic head, locate the gate records and the input bits -/

def setup : Prog NR :=
  .seq catHome (.seq (.op (.mov rP (rg 3))) (.seq (.op (.inc rP))
  (.seq (clrCnt rZ) (.seq (clrCnt rG)
  (.seq (.op (.mov rS rP)) (.seq (.op (.clr rQ)) (.seq (.op (.clr rI))
  (.seq (forUp rI rG gateBit) (.seq (clrCnt rZ)
  (.seq (.op (.mov rQ rP)) (.seq (.op (.mov rP rS)) (.op (.clr rI)))))))))))))

theorem setup_spec (pre : List Bool) (I : Instance) (x : List Bool) (hx : x = pre ++ I.encode)
    (hn : x.length + 2 < 2 ^ w) (s : St NR) (hok : RegOK w s) (hih : s.ih ≤ x.length + 1)
    (h3 : s.reg (rg 3) = pre.length) :
    ∃ s' t, Exec x w setup s s' t ∧ RegOK w s' ∧ s'.ih ≤ x.length + 1 ∧ s'.ch = 0 ∧
      (∀ q, ¬ Scr 64 16 q → s'.reg q = s.reg q) ∧ s'.cat = s.cat ∧ s'.out = s.out ∧
      s'.reg rP = pg pre I + 1 ∧ s'.reg rQ = pin pre I + 1 ∧ s'.reg rG = I.gates.length ∧
      s'.reg rI = 0 ∧
      t ≤ 2 * s.ch + (3 * cU (x.length + 2) + (x.length + 2) * (gB (x.length + 2) + 2) + 12) := by
  have hsh := shape pre I
  rw [← hx] at hsh
  obtain ⟨hDa, hGa, -, hma, -, ho⟩ := hsh
  have hDn := hDa.ulen
  have hGn := hGa.ulen
  have hmn := hma.ulen
  -- home the catalytic head
  have he0 := exec_catHome (x := x) (w := w) s.ch s rfl
  obtain ⟨s0, hs0⟩ : ∃ s0 : St NR, s0 = { s with ch := 0 } := ⟨_, rfl⟩
  rw [← hs0] at he0
  have hok0 : RegOK w s0 := by rw [hs0]; exact hok
  have hih0 : s0.ih ≤ x.length + 1 := by rw [hs0]; exact hih
  have hch0 : s0.ch = 0 := by rw [hs0]
  have hreg0 : s0.reg = s.reg := by rw [hs0]
  have hcat0 : s0.cat = s.cat := by rw [hs0]
  have hout0 : s0.out = s.out := by rw [hs0]
  -- rP := |pre| + 1
  obtain ⟨sA, hsA⟩ : ∃ sA : St NR,
    sA = Op.sem x w (.inc rP) (Op.sem x w (.mov rP (rg 3)) s0) := ⟨_, rfl⟩
  have heA : Exec x w (.seq (.op (.mov rP (rg 3))) (.op (.inc rP))) s0 sA (1 + 1) := by
    rw [hsA]; exact .seq (.op _ _) (.op _ _)
  have hPA : sA.reg rP = pre.length + 1 := by
    rw [hsA]
    exact sem_inc_val _ _ _ (by rw [sem_mov_self, hreg0, h3]) (by omega)
  have hokA : RegOK w sA := by rw [hsA]; exact (hok0.sem _).sem _
  have hihA : sA.ih ≤ x.length + 1 := by rw [hsA]; exact hih0
  have hFA : Fr (Scr 64 16) s0 sA := by
    rw [hsA]; exact ((Fr.refl _ s0).set (by decide) _).set (by decide) _
  -- skip the depth bound
  obtain ⟨sB, tB, heB, hPB, -, hFB, hokB, hihB, htB⟩ :=
    clrCnt_spec rZ (by decide) hn sA pre.length I.depthBound hokA hihA hPA hDa
  -- read the number of gates
  obtain ⟨sC, tC, heC, hPC, hGC, hFC, hokC, hihC, htC⟩ :=
    clrCnt_spec rG (by decide) hn sB (pre.length + I.depthBound + 1) I.gates.length hokB hihB
      (hPB.trans (by omega)) hGa
  -- save the start of the gate records, prepare the first pass
  obtain ⟨sD, hsD⟩ : ∃ sD : St NR, sD = Op.sem x w (.clr rI) (Op.sem x w (.clr rQ)
    (Op.sem x w (.mov rS rP) sC)) := ⟨_, rfl⟩
  have heD : Exec x w (.seq (.op (.mov rS rP)) (.seq (.op (.clr rQ)) (.op (.clr rI)))) sC sD
      (1 + (1 + 1)) := by
    rw [hsD]; exact .seq (.op _ _) (.seq (.op _ _) (.op _ _))
  have hPC' : sC.reg rP = pg pre I + 1 := hPC.trans (by unfold pg; omega)
  have hPD : sD.reg rP = pg pre I + 1 := by
    rw [hsD, sem_clr_ne _ _ _ (by decide), sem_clr_ne _ _ _ (by decide),
      sem_mov_ne _ _ _ _ (by decide), hPC']
  have hSD : sD.reg rS = pg pre I + 1 := by
    rw [hsD, sem_clr_ne _ _ _ (by decide), sem_clr_ne _ _ _ (by decide), sem_mov_self, hPC']
  have hGD : sD.reg rG = I.gates.length := by
    rw [hsD, sem_clr_ne _ _ _ (by decide), sem_clr_ne _ _ _ (by decide),
      sem_mov_ne _ _ _ _ (by decide), hGC]
  have hQD : sD.reg rQ = 0 := by
    rw [hsD, sem_clr_ne _ _ _ (by decide), sem_clr_self]
  have hID : sD.reg rI = 0 := by rw [hsD, sem_clr_self]
  have hokD : RegOK w sD := by rw [hsD]; exact ((hokC.sem _).sem _).sem _
  have hihD : sD.ih ≤ x.length + 1 := by rw [hsD]; exact hihC
  have hFD : Fr (Scr 64 16) sC sD := by
    rw [hsD]
    exact (((Fr.refl _ sC).set (by decide) _).set (by decide) _).set (by decide) _
  -- first pass over the gate records
  obtain ⟨sE, tE, heE, hPE, hFE, hokE, hihE, htE⟩ :=
    pass1_spec pre I x hx hn sD hokD hihD hPD hQD hID hGD
  -- skip the number of input bits
  obtain ⟨sF, tF, heF, hPF, -, hFF, hokF, hihF, htF⟩ :=
    clrCnt_spec rZ (by decide) hn sE (pg pre I + (I.gates.flatMap Gate.encode).length)
      I.input.length hokE hihE hPE hma
  have hPF' : sF.reg rP = pin pre I + 1 := hPF.trans (by unfold pin; omega)
  have hSF : sF.reg rS = pg pre I + 1 := by
    rw [hFF.1 rS (by decide), hFE.1 rS (by decide), hSD]
  have hGF : sF.reg rG = I.gates.length := by
    rw [hFF.1 rG (by decide), hFE.1 rG (by decide), hGD]
  -- rQ := position of input bit 0, rP := start of the gate records
  obtain ⟨sG, hsG⟩ : ∃ sG : St NR, sG = Op.sem x w (.clr rI) (Op.sem x w (.mov rP rS)
    (Op.sem x w (.mov rQ rP) sF)) := ⟨_, rfl⟩
  have heG : Exec x w (.seq (.op (.mov rQ rP)) (.seq (.op (.mov rP rS)) (.op (.clr rI)))) sF sG
      (1 + (1 + 1)) := by
    rw [hsG]; exact .seq (.op _ _) (.seq (.op _ _) (.op _ _))
  have hPG : sG.reg rP = pg pre I + 1 := by
    rw [hsG, sem_clr_ne _ _ _ (by decide), sem_mov_self, sem_mov_ne _ _ _ _ (by decide), hSF]
  have hQG : sG.reg rQ = pin pre I + 1 := by
    rw [hsG, sem_clr_ne _ _ _ (by decide), sem_mov_ne _ _ _ _ (by decide), sem_mov_self, hPF']
  have hGG : sG.reg rG = I.gates.length := by
    rw [hsG, sem_clr_ne _ _ _ (by decide), sem_mov_ne _ _ _ _ (by decide),
      sem_mov_ne _ _ _ _ (by decide), hGF]
  have hIG : sG.reg rI = 0 := by rw [hsG, sem_clr_self]
  have hokG : RegOK w sG := by rw [hsG]; exact ((hokF.sem _).sem _).sem _
  have hihG : sG.ih ≤ x.length + 1 := by rw [hsG]; exact hihF
  have hFG : Fr (Scr 64 16) sF sG := by
    rw [hsG]
    exact (((Fr.refl _ sF).set (by decide) _).set (by decide) _).set (by decide) _
  have h16 : ∀ c : Reg, Scr 64 16 c → ∀ q, (FS q ∨ q = c) → Scr 64 16 q := by
    rintro c hc q (h | rfl)
    · exact scr_mono (FS_12 q h) (by norm_num)
    · exact hc
  have hFall : Fr (Scr 64 16) s0 sG :=
    ((((((hFA.trans (hFB.mono (h16 rZ (by decide)))).trans
      (hFC.mono (h16 rG (by decide)))).trans hFD).trans
      (hFE.mono (by
        rintro q (h | rfl)
        · exact scr_mono h (by norm_num)
        · decide))).trans (hFF.mono (h16 rZ (by decide)))).trans hFG)
  subst hsG hsD hsA hs0
  refine ⟨_, _, .seq he0 (.seq (.op _ _) (.seq (.op _ _) (.seq heB (.seq heC
    (.seq (.op _ _) (.seq (.op _ _) (.seq (.op _ _) (.seq heE (.seq heF
    (.seq (.op _ _) (.seq (.op _ _) (.op _ _)))))))))))),
    hokG, hihG, hFall.2.2.2.trans hch0, fun q hq => ?_, hFall.2.1.trans hcat0,
    hFall.2.2.1.trans hout0, hPG, hQG, hGG, hIG, ?_⟩
  · rw [hFall.1 q hq, hreg0]
  · omega

/-! ### The program -/

def prog : Prog NR := .seq setup (forUp rI rG body2)

/-- The base scan, for every width constant `c` (the width clause of `CoreState` is not used). -/
theorem main (c : ℕ) (pre : List Bool) (I : Instance) (hV : I.Valid) (b L w : ℕ)
    (ord : Finset (Fin (2 ^ (b + 1) - 1)) → ℕ → Fin (2 ^ (b + 1) - 1)) (s : St NR)
    (hcs : CoreState pre I b L w c s) :
    Terminates (pre ++ I.encode) w prog s
      (fun s' => PrimPost I b L ord .base s s' ∧ CoreState pre I b L w c s')
      (((L + 1) * (pre ++ I.encode).length * 2 ^ b) ^ 302) := by
  obtain ⟨hok, h0, hb, hL, h3, hih, hch, hsz, hwc⟩ := hcs
  have hn : (pre ++ I.encode).length + 2 < 2 ^ w := by
    have h := hok (rg 0)
    rw [h0] at h
    exact h
  have hGa := (shape pre I).2.1.ulen
  have hGsz : I.gates.length ≤ (Layout.mk I.gates.length b L).size := by
    have h2 : I.gates.length ≤ (L + 1) * I.gates.length :=
      Nat.le_mul_of_pos_left _ (Nat.succ_pos L)
    unfold Layout.size
    exact le_trans h2 (Nat.le_add_right _ _)
  obtain ⟨s1, t1, he1, hok1, hih1, hch1, hfr1, hcat1, hout1, hP1, hQ1, hG1, hI1, ht1⟩ :=
    setup_spec pre I _ rfl hn s hok hih h3
  obtain ⟨s2, t2, he2, hok2, hih2, hfr2, hout2, hch2, hlen2, hcat2, ht2⟩ :=
    pass2_spec pre I _ rfl hV hn s1 hok1 hih1 hP1 hQ1 hI1 hG1 hch1 (by rw [hcat1]; omega)
  have hreg : ∀ q : Reg, q.val < 64 → s2.reg q = s.reg q := fun q hq => by
    have hns : ¬ Scr 64 16 q := fun h => by unfold Scr at h; omega
    rw [hfr2 q hns, hfr1 q hns]
  have htape := tape_post I b L ord s.cat s2.cat (by intro a; rw [hcat2 a, hcat1])
  refine ⟨s2, t1 + t2, .seq he1 he2, ⟨?_, ?_⟩, ?_⟩
  · unfold PrimPost
    exact ⟨htape.1, htape.2.1, htape.2.2, by rw [hlen2, hcat1], by rw [hout2, hout1], hreg⟩
  · unfold CoreState
    exact ⟨hok2, by rw [hreg _ (by decide), h0], by rw [hreg _ (by decide), hb],
      by rw [hreg _ (by decide), hL], by rw [hreg _ (by decide), h3], hih2,
      by rw [hch2]; exact hGsz, by rw [hlen2, hcat1]; exact hsz, hwc⟩
  · refine final_bound L b _ I.gates.length s.ch _ (by omega) (by omega) hch ?_
    have h := time_poly ((pre ++ I.encode).length + 2) (by omega)
    omega

end CatalyticNC2.SolPrimBase

theorem solution :
    ∃ (P : CatalyticMatching.Impl.Prog CatalyticMatching.Impl.NR) (c k : ℕ),
      ∀ (pre : List Bool) (I : Instance), I.Valid →
        ∀ (b L w : ℕ), 1 ≤ b →
          ∀ (ord : Finset (Fin (2 ^ (b + 1) - 1)) → ℕ → Fin (2 ^ (b + 1) - 1))
            (s : CatalyticMatching.Impl.St CatalyticMatching.Impl.NR),
            CoreState pre I b L w c s →
            CatalyticMatching.Impl.Terminates (pre ++ I.encode) w P s
              (fun s' => PrimPost I b L ord .base s s' ∧ CoreState pre I b L w c s')
              (((L + 1) * (pre ++ I.encode).length * 2 ^ b) ^ k) := by
  exact ⟨CatalyticNC2.SolPrimBase.prog, 1, 302, fun pre I hV b L w _ ord s hcs =>
    CatalyticNC2.SolPrimBase.main 1 pre I hV b L w ord s hcs⟩
