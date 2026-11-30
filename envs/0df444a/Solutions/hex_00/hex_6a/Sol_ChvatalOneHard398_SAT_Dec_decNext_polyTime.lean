-- Prove2me | solution 1 for ChvatalOneHard398.SAT.Dec.decNext_polyTime
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T13:22:37.851022+00:00
-- url     : https://prove2.me/submissions/c387e670-3f8f-4e7f-bc59-371cfbcd82b2

import Mathlib
import Definitions.hex_ce.hex_f1.Def_ChvatalOneHard398_SAT_Codec
import Definitions.hex_66.hex_ed.Def_ChvatalOneHard398_SAT_DecAlg
import Definitions.hex_31.hex_b4.Def_ChvatalOneHard398_SAT_PolyBridge
import Theorems.hex_e3.hex_de.Thm_ChvatalOneHard398_SAT_Bridge_polyTime_of_poly
import Theorems.hex_8a.hex_82.Thm_ChvatalOneHard398_SAT_Bridge_poly_of_polyTime
import Theorems.hex_5d.hex_aa.Thm_ChvatalOneHard398_SAT_latticeFormula_polyTime
import Theorems.hex_a2.hex_2c.Thm_FptBridge_poly_foldl
import Theorems.hex_83.hex_c1.Thm_FptBridge_poly_foldl_grow
import Theorems.hex_9b.hex_55.Thm_InfoLossLAR_WorstCase_RegevSketch_native_integer_determinant
namespace ChvatalOneHard398.SAT.Dec.P
open OnlineCRS.Combine OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
theorem poly_of_enc {α β : Type} [Coding α] [Coding β] (f : α → β)
    (h : ∀ a, enc (f a) = enc a) : Poly f :=
  ⟨(PolyProgram.identity enc).recode id (fun _ => rfl) (fun a => (h a).symm)⟩
theorem foldl_inv {α β γ : Type} [Coding α] [Coding β] [Coding γ]
    {op : α → γ → β → γ} {xs : α → List β} {g0 : α → γ}
    (hop : Poly (fun p : α × (γ × β) => op p.1 p.2.1 p.2.2))
    (hxs : Poly xs) (hg : Poly g0)
    (I : α → ℕ → γ → Prop) (h0 : ∀ a, I a 0 (g0 a))
    (hstep : ∀ a k g b, I a k g → b ∈ xs a → I a (k + 1) (op a g b))
    (B : Polynomial ℕ)
    (hB : ∀ a k g, I a k g → k ≤ (xs a).length → (enc g).length ≤ B.eval (enc a).length) :
    Poly (fun a => (xs a).foldl (op a) (g0 a)) := by
  apply FptBridge.poly_foldl hop hxs hg B
  intro a pre suf hps
  have key : ∀ (l : List β) (g : γ) (k : ℕ), (∀ b ∈ l, b ∈ xs a) → I a k g →
      I a (k + l.length) (l.foldl (op a) g) := by
    intro l
    induction l with
    | nil => intro g k _ h; simpa using h
    | cons b l ih =>
      intro g k hl h
      simp only [List.foldl_cons, List.length_cons]
      have := ih (op a g b) (k + 1) (fun b' hb' => hl b' (by simp [hb']))
        (hstep a k g b h (hl b (by simp)))
      rwa [show k + 1 + l.length = k + (l.length + 1) by omega] at this
  apply hB a pre.length
  · simpa using key pre (g0 a) 0 (fun b hb => by rw [hps]; exact List.mem_append_left _ hb) (h0 a)
  · rw [hps]; simp
theorem enc_nat (x : ℕ) : (enc x).length = x.size := Nat.size_eq_bits_len x
theorem enc_pair {β γ : Type} [Coding β] [Coding γ] (x : β × γ) :
    (enc x).length = 2 * (enc x.1).length + 1 + (enc x.2).length :=
  encodePair_length _ _ x
theorem enc_list_le {β : Type} [Coding β] (l : List β) (S : ℕ)
    (h : ∀ v ∈ l, (enc v).length ≤ S) : (enc l).length ≤ l.length * (2 * S + 1) :=
  EncodedList.length_bound enc l S h
theorem enc_list_length {β : Type} [Coding β] (l : List β) : l.length ≤ (enc l).length :=
  EncodedList.length_le enc l
theorem enc_list_mem {β : Type} [Coding β] (l : List β) (v : β) (h : v ∈ l) :
    (enc v).length ≤ (enc l).length :=
  EncodedList.member_length enc l v h
theorem size_add (a b : ℕ) : (a + b).size ≤ a.size + b.size + 1 := by
  rw [Nat.size_le]
  have ha := Nat.lt_size_self a
  have hb := Nat.lt_size_self b
  rw [pow_succ, pow_add]
  have h1 : 1 ≤ 2 ^ a.size := Nat.one_le_two_pow
  have h2 : 1 ≤ 2 ^ b.size := Nat.one_le_two_pow
  nlinarith
theorem div_base : Poly (fun x : ℕ × ℕ => x.1 / x.2) := Poly.of_program PolyProgram.natDiv
theorem mod_base : Poly (fun x : ℕ × ℕ => x.1 % x.2) := Poly.of_program PolyProgram.natMod
variable {α : Type} [Coding α]
@[fun_prop] theorem poly_nat_div {a b : α → ℕ} (ha : Poly a) (hb : Poly b) :
    Poly (fun x => a x / b x) := Poly.comp div_base (Poly.pair ha hb)
@[fun_prop] theorem poly_nat_mod {a b : α → ℕ} (ha : Poly a) (hb : Poly b) :
    Poly (fun x => a x % b x) := Poly.comp mod_base (Poly.pair ha hb)
theorem sum_base : Poly (fun l : List ℕ => l.sum) := by
  have := FptBridge.poly_foldl_grow (α := List ℕ) (β := ℕ) (γ := ℕ) (op := fun _ g b => g + b)
    (xs := fun l => l) (g0 := fun _ => 0) (by fun_prop) (by fun_prop) (by fun_prop) 1 0
    (by intro a g b; simp only [enc_nat, Polynomial.eval_zero]; have := size_add g b; omega)
  simpa [List.sum_eq_foldl_nat] using this
@[fun_prop] theorem poly_list_sum {l : α → List ℕ} (h : Poly l) : Poly (fun x => (l x).sum) :=
  Poly.comp sum_base h
theorem bits_base : Poly (Nat.bits : ℕ → List Bool) := Poly.of_program PolyProgram.natAsList
theorem size_base : Poly Nat.size := Poly.of_program PolyProgram.natSize
@[fun_prop] theorem poly_bits {n : α → ℕ} (h : Poly n) : Poly (fun x => (n x).bits) :=
  Poly.comp bits_base h
@[fun_prop] theorem poly_size {n : α → ℕ} (h : Poly n) : Poly (fun x => (n x).size) :=
  Poly.comp size_base h
theorem testBit_eq_bits_getD (n i : ℕ) : n.testBit i = n.bits.getD i false := by
  induction n using Nat.binaryRec' generalizing i with
  | zero => simp
  | bit b n h ih =>
    rw [Nat.bits_append_bit _ _ h]
    cases i with
    | zero => simp
    | succ i => simp [Nat.testBit_bit_succ, ih]
@[fun_prop] theorem poly_testBit {n i : α → ℕ} (hn : Poly n) (hi : Poly i) :
    Poly (fun x => (n x).testBit (i x)) := by
  have : (fun x => (n x).testBit (i x)) = fun x => ((n x).bits)[i x]?.getD false := by
    funext x; rw [testBit_eq_bits_getD, List.getD_eq_getElem?_getD]
  rw [this]; fun_prop
theorem bitValue_pow (n : ℕ) : QMCNumericRuntime.bitValue (List.replicate n false ++ [true]) = 2 ^ n := by
  induction n with
  | zero => simp [QMCNumericRuntime.bitValue]
  | succ n ih => simp [List.replicate_succ, QMCNumericRuntime.bitValue, ih, pow_succ]; ring
@[fun_prop] theorem poly_pow_length {β : Type} [Coding β] [Inhabited β] {l : α → List β} (h : Poly l) :
    Poly (fun x => 2 ^ (l x).length) := by
  have : (fun x => 2 ^ (l x).length) =
      fun x => QMCNumericRuntime.bitValue ((l x).map (fun _ => false) ++ [true]) := by
    funext x; rw [← bitValue_pow]; simp
  rw [this]
  have hb := QMCNumericRuntime.bitValue_poly
  fun_prop
theorem int_add_base : Poly (fun x : ℤ × ℤ => x.1 + x.2) := Poly.of_program PolyProgram.intAdd
theorem int_sub_base : Poly (fun x : ℤ × ℤ => x.1 - x.2) := Poly.of_program PolyProgram.intSub
theorem int_mul_base : Poly (fun x : ℤ × ℤ => x.1 * x.2) := Poly.of_program PolyProgram.intMul
theorem int_neg_base : Poly (fun x : ℤ => -x) := Poly.of_program PolyProgram.intNeg
theorem int_ofNat_base : Poly (fun x : ℕ => (x : ℤ)) := Poly.of_program PolyProgram.intOfNat
theorem int_abs_base : Poly (fun x : ℤ => x.natAbs) := Poly.of_program PolyProgram.intAbs
theorem int_lt_base : Poly (fun x : ℤ × ℤ => decide (x.1 < x.2)) := Poly.of_program PolyProgram.intLT
theorem int_eq_base : Poly (fun x : ℤ × ℤ => decide (x.1 = x.2)) := Poly.of_program PolyProgram.intEQ
@[fun_prop] theorem poly_int_add {a b : α → ℤ} (ha : Poly a) (hb : Poly b) :
    Poly (fun x => a x + b x) := Poly.comp int_add_base (Poly.pair ha hb)
@[fun_prop] theorem poly_int_sub {a b : α → ℤ} (ha : Poly a) (hb : Poly b) :
    Poly (fun x => a x - b x) := Poly.comp int_sub_base (Poly.pair ha hb)
@[fun_prop] theorem poly_int_mul {a b : α → ℤ} (ha : Poly a) (hb : Poly b) :
    Poly (fun x => a x * b x) := Poly.comp int_mul_base (Poly.pair ha hb)
@[fun_prop] theorem poly_int_neg {a : α → ℤ} (ha : Poly a) : Poly (fun x => -a x) :=
  Poly.comp int_neg_base ha
@[fun_prop] theorem poly_int_ofNat {a : α → ℕ} (ha : Poly a) : Poly (fun x => (a x : ℤ)) :=
  Poly.comp int_ofNat_base ha
@[fun_prop] theorem poly_int_natAbs {a : α → ℤ} (ha : Poly a) : Poly (fun x => (a x).natAbs) :=
  Poly.comp int_abs_base ha
@[fun_prop] theorem poly_int_lt {a b : α → ℤ} (ha : Poly a) (hb : Poly b) :
    Poly (fun x => decide (a x < b x)) := Poly.comp int_lt_base (Poly.pair ha hb)
@[fun_prop] theorem poly_int_eq {a b : α → ℤ} (ha : Poly a) (hb : Poly b) :
    Poly (fun x => decide (a x = b x)) := Poly.comp int_eq_base (Poly.pair ha hb)
theorem int_emod_nat (z : ℤ) (D : ℕ) (hD : 0 < D) : z % (D:ℤ) = if 0 ≤ z then ((z.natAbs % D : ℕ) : ℤ)
    else (if z.natAbs % D = 0 then 0 else ((D - z.natAbs % D : ℕ) : ℤ)) := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg z
  · simp
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    have hneg : ¬ (0 ≤ -(n:ℤ)) := by omega
    rw [if_neg hneg]
    simp only [Int.natAbs_neg, Int.natAbs_natCast]
    have hn' : (n:ℤ) = D * (n / D : ℕ) + (n % D : ℕ) := by exact_mod_cast (Nat.div_add_mod n D).symm
    have hs : n % D < D := Nat.mod_lt _ hD
    split_ifs with h0
    · rw [h0] at hn'
      have : -(n:ℤ) = D * (-((n / D : ℕ) : ℤ)) := by rw [hn']; ring
      rw [this, Int.mul_emod_right]
    · have : -(n:ℤ) = ((D - n % D : ℕ) : ℤ) + D * (-((n / D : ℕ) : ℤ) - 1) := by
        rw [Nat.cast_sub hs.le]; rw [hn']; ring
      rw [this, Int.add_mul_emod_self_left]
      apply Int.emod_eq_of_lt <;> omega
theorem int_emod_nat' (z : ℤ) (D : ℕ) : z % (D:ℤ) = if D = 0 then z else if 0 ≤ z then ((z.natAbs % D : ℕ) : ℤ)
    else (if z.natAbs % D = 0 then 0 else ((D - z.natAbs % D : ℕ) : ℤ)) := by
  by_cases h : D = 0
  · subst h; simp
  · rw [if_neg h]; exact int_emod_nat z D (Nat.pos_of_ne_zero h)
@[fun_prop] theorem poly_int_emod {z : α → ℤ} {D : α → ℕ} (hz : Poly z) (hD : Poly D) :
    Poly (fun x => z x % (D x : ℤ)) := by
  have : (fun x => z x % (D x : ℤ)) = fun x => if D x = 0 then z x else if 0 ≤ z x then
      (((z x).natAbs % D x : ℕ) : ℤ) else (if (z x).natAbs % D x = 0 then 0 else ((D x - (z x).natAbs % D x : ℕ) : ℤ)) := by
    funext x; exact int_emod_nat' _ _
  rw [this]
  have h0 : Poly (fun x => decide (0 ≤ z x)) := by
    have : (fun x => decide (0 ≤ z x)) = fun x => !decide (z x < 0) := by
      funext x; by_cases hx : z x < 0 <;> simp [hx] <;> omega
    rw [this]; fun_prop
  fun_prop
@[fun_prop] theorem poly_int_toNat {z : α → ℤ} (hz : Poly z) : Poly (fun x => (z x).toNat) := by
  have : (fun x => (z x).toNat) = fun x => if decide (z x < 0) then 0 else (z x).natAbs := by
    funext x; split_ifs with h
    · simp at h; omega
    · simp at h; omega
  rw [this]; fun_prop
open ChvatalOneHard398.SAT
theorem poly_bit_base : Poly (fun b : Bool => bit b) := by
  have : (fun b : Bool => bit b) = fun b => if b then (bit true) else (bit false) := by
    funext b; cases b <;> rfl
  rw [this]; fun_prop
@[fun_prop] theorem poly_encNat {n : α → ℕ} (h : Poly n) : Poly (fun x => encNat (n x)) := by
  have hb := poly_bit_base
  have : (fun x => encNat (n x)) = fun x => (n x).bits.map (fun b => bit b) := by
    funext x; unfold encNat; rw [QMCNumericRuntime.encodeNat_eq_bits]
  rw [this]; fun_prop
@[fun_prop] theorem poly_frame {w : α → List Sym} (h : Poly w) : Poly (fun x => frame (w x)) := by
  unfold frame; fun_prop
@[fun_prop] theorem poly_encList {β : Type} [Coding β] [Inhabited β] {e : β → List Sym} (he : Poly e)
    {xs : α → List β} (h : Poly xs) : Poly (fun x => encList e (xs x)) := by
  unfold encList
  have : Poly (fun p : α × β => frame (e p.2)) := by fun_prop
  fun_prop
@[fun_prop] theorem poly_range_length {β : Type} [Coding β] [Inhabited β] {l : α → List β}
    (h : Poly l) : Poly (fun x => List.range (l x).length) :=
  Poly.comp (f := fun xs : List β => List.range xs.length) (g := l) Poly.list_indices h
@[fun_prop] theorem poly_ratNum {q : α → ℚ} (hq : Poly q) : Poly (fun y => (q y).num) :=
  Poly.comp (f := fun q : ℚ => q.num) (g := q) (Poly.of_program PolyProgram.ratNum) hq
theorem int_sum_base : Poly (fun l : List ℤ => l.sum) := by
  have : (fun l : List ℤ => l.sum) = fun l => ((l.map (fun z : ℤ => (z : ℚ))).sum).num := by
    funext l
    have : ((l.map (fun z : ℤ => (z : ℚ))).sum) = ((l.sum : ℤ) : ℚ) := by push_cast; rfl
    rw [this, Rat.num_intCast]
  rw [this]
  have hn : Poly (fun q : ℚ => q.num) := Poly.of_program PolyProgram.ratNum
  fun_prop
@[fun_prop] theorem poly_int_list_sum {l : α → List ℤ} (h : Poly l) : Poly (fun x => (l x).sum) :=
  Poly.comp (f := fun l : List ℤ => l.sum) (g := l) int_sum_base h
theorem nat_prod_base : Poly (fun l : List ℕ => l.prod) := by
  have : (fun l : List ℕ => l.prod) = fun l => (((l.map (fun z : ℕ => (z : ℚ))).prod).num).toNat := by
    funext l
    have : ((l.map (fun z : ℕ => (z : ℚ))).prod) = (((l.prod : ℕ) : ℤ) : ℚ) := by
      rw [Int.cast_natCast, Nat.cast_list_prod]
    rw [this, Rat.num_intCast, Int.toNat_natCast]
  rw [this]
  have hn : Poly (fun q : ℚ => q.num) := Poly.of_program PolyProgram.ratNum
  have hp : Poly (fun l : List ℚ => l.prod) := Poly.of_program PolyProgram.ratProd
  fun_prop
@[fun_prop] theorem poly_nat_list_prod {l : α → List ℕ} (h : Poly l) : Poly (fun x => (l x).prod) :=
  Poly.comp (f := fun l : List ℕ => l.prod) (g := l) nat_prod_base h
@[fun_prop] theorem poly_rat_list_sum {l : α → List ℚ} (h : Poly l) : Poly (fun x => (l x).sum) :=
  Poly.comp (f := fun l : List ℚ => l.sum) (g := l) QMCNumericRuntime.rationalSum_poly h
theorem log_add_one_eq_size (n : ℕ) (hn : n ≠ 0) : Nat.log 2 n + 1 = n.size := by
  apply le_antisymm
  · exact Nat.lt_size.mpr (Nat.pow_log_le_self 2 hn)
  · exact Nat.size_le.mpr (Nat.lt_pow_succ_log_self (by norm_num) n)
theorem log_eq_size_sub (n : ℕ) : Nat.log 2 n = n.size - 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have := log_add_one_eq_size n hn.ne'; omega
@[fun_prop] theorem poly_log2 {n : α → ℕ} (h : Poly n) : Poly (fun x => Nat.log 2 (n x)) := by
  have : (fun x => Nat.log 2 (n x)) = fun x => (n x).size - 1 := by funext x; exact log_eq_size_sub _
  rw [this]; fun_prop
@[fun_prop] theorem poly_sym_const_map {β : Type} [Coding β] [Inhabited β] {l : α → List β} (s : Sym)
    (h : Poly l) : Poly (fun x => (l x).map (fun _ => s)) := by fun_prop
@[fun_prop] theorem poly_nat_add' {a b : α → ℕ} (ha : Poly a) (hb : Poly b) :
    Poly (fun x => a x + b x) := Poly.comp Poly.nat_add (Poly.pair ha hb)
@[fun_prop] theorem poly_nat_sub' {a b : α → ℕ} (ha : Poly a) (hb : Poly b) :
    Poly (fun x => a x - b x) := Poly.comp Poly.nat_sub (Poly.pair ha hb)
@[fun_prop] theorem poly_nat_mul' {a b : α → ℕ} (ha : Poly a) (hb : Poly b) :
    Poly (fun x => a x * b x) := Poly.comp Poly.nat_mul (Poly.pair ha hb)
@[fun_prop] theorem poly_rat_add' {a b : α → ℚ} (ha : Poly a) (hb : Poly b) :
    Poly (fun x => a x + b x) := Poly.comp Poly.rat_add (Poly.pair ha hb)
@[fun_prop] theorem poly_rat_sub' {a b : α → ℚ} (ha : Poly a) (hb : Poly b) :
    Poly (fun x => a x - b x) := Poly.comp Poly.rat_sub (Poly.pair ha hb)
@[fun_prop] theorem poly_rat_mul' {a b : α → ℚ} (ha : Poly a) (hb : Poly b) :
    Poly (fun x => a x * b x) := Poly.comp Poly.rat_mul (Poly.pair ha hb)
@[fun_prop] theorem poly_rat_div' {a b : α → ℚ} (ha : Poly a) (hb : Poly b) :
    Poly (fun x => a x / b x) := Poly.comp Poly.rat_div (Poly.pair ha hb)
@[fun_prop] theorem poly_rat_neg' {a : α → ℚ} (ha : Poly a) :
    Poly (fun x => -a x) := Poly.comp Poly.rat_neg ha
@[fun_prop] theorem poly_rat_ofInt' {a : α → ℤ} (ha : Poly a) :
    Poly (fun x => ((a x : ℤ) : ℚ)) := Poly.comp Poly.rat_ofInt ha
@[fun_prop] theorem poly_rat_ofNat' {a : α → ℕ} (ha : Poly a) :
    Poly (fun x => ((a x : ℕ) : ℚ)) := Poly.comp Poly.rat_ofNat ha
@[fun_prop] theorem poly_list_length' {β : Type} [Coding β] [Inhabited β] {l : α → List β} (h : Poly l) :
    Poly (fun x => (l x).length) := Poly.comp Poly.list_length h
@[fun_prop] theorem poly_list_append' {β : Type} [Coding β] [Inhabited β] {l m : α → List β}
    (hl : Poly l) (hm : Poly m) : Poly (fun x => l x ++ m x) := Poly.comp Poly.list_append (Poly.pair hl hm)
@[fun_prop] theorem poly_list_cons' {β : Type} [Coding β] {a : α → β} {m : α → List β}
    (ha : Poly a) (hm : Poly m) : Poly (fun x => a x :: m x) := Poly.comp Poly.list_cons (Poly.pair ha hm)
@[fun_prop] theorem poly_list_take' {β : Type} [Coding β] [Inhabited β] {l : α → List β} {i : α → ℕ}
    (hl : Poly l) (hi : Poly i) : Poly (fun x => (l x).take (i x)) := Codec.take_poly hl hi
@[fun_prop] theorem poly_list_drop' {β : Type} [Coding β] [Inhabited β] {l : α → List β} {i : α → ℕ}
    (hl : Poly l) (hi : Poly i) : Poly (fun x => (l x).drop (i x)) := Codec.drop_poly hl hi
@[fun_prop] theorem poly_list_tail' {β : Type} [Coding β] [Inhabited β] {l : α → List β} (h : Poly l) :
    Poly (fun x => (l x).tail) := Poly.comp Poly.list_tail h
end ChvatalOneHard398.SAT.Dec.P
namespace ChvatalOneHard398.SAT.Dec.P
open ChvatalOneHard398.SAT OnlineCRS.Combine ChvatalOneHard398.SAT.Codec
open scoped BigOperators
theorem range_map_eq_ofFn {α : Type} {n : ℕ} (h : ℕ → α) (g : Fin n → α)
    (hg : ∀ i : Fin n, h i = g i) : (List.range n).map h = List.ofFn g := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    exact hg ⟨i, by simpa using h1⟩
theorem ofFn_getD {α : Type} {n : ℕ} (g : Fin n → α) (d : α) (i : ℕ) :
    (List.ofFn g)[i]?.getD d = if h : i < n then g ⟨i, h⟩ else d := by
  split_ifs with h
  · simp [h]
  · simp [h]
theorem ofFn_eraseIdx {α : Type} {k : ℕ} (g : Fin (k+1) → α) (j : Fin (k+1)) :
    (List.ofFn g).eraseIdx j = List.ofFn (fun a => g (j.succAbove a)) := by
  apply List.ext_getElem
  · simp [List.length_eraseIdx]; have := j.2; omega
  · intro i h1 h2
    rw [List.getElem_eraseIdx]
    simp only [List.getElem_ofFn, Fin.succAbove]
    have hi : i < k := by simpa using h2
    split_ifs with ha hb hb
    · rfl
    · exfalso; apply hb; simp [Fin.lt_def]; exact ha
    · exfalso; apply ha; simpa [Fin.lt_def] using hb
    · rfl
theorem sum_range_list (g : ℕ → ℤ) (len : ℕ) :
    ((List.range len).map g).sum = ∑ l ∈ Finset.range len, g l := by
  induction len with
  | zero => simp
  | succ k ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp
noncomputable def detL : List (List ℤ) → ℤ :=
  Classical.choose InfoLossLAR.WorstCase.RegevSketch.native_integer_determinant
def intRows {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) : List (List ℤ) :=
  List.ofFn (fun a => List.ofFn (M a))
theorem detL_eq {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) : detL (intRows M) = M.det :=
  (Classical.choose_spec InfoLossLAR.WorstCase.RegevSketch.native_integer_determinant).2 n M
noncomputable def adjL (M : List (List ℤ)) (r j : ℕ) : ℤ :=
  if (j + r) % 2 = 0 then detL ((M.eraseIdx j).map (fun row => row.eraseIdx r))
  else -detL ((M.eraseIdx j).map (fun row => row.eraseIdx r))
theorem adjL_eq {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (r j : Fin n) :
    adjL (intRows M) r j = M.adjugate r j := by
  cases n with
  | zero => exact r.elim0
  | succ k =>
    rw [Matrix.adjugate_fin_succ_eq_det_submatrix]
    have hm : ((intRows M).eraseIdx j).map (fun row => row.eraseIdx r) =
        intRows (M.submatrix j.succAbove r.succAbove) := by
      unfold intRows
      rw [ofFn_eraseIdx, List.map_ofFn]
      congr 1; funext a
      simp only [Function.comp_apply]
      rw [ofFn_eraseIdx]; rfl
    unfold adjL
    rw [hm, detL_eq]
    have hp : ((-1 : ℤ) ^ ((j : ℕ) + (r : ℕ))) = if ((j:ℕ) + r) % 2 = 0 then 1 else -1 := by
      rcases Nat.even_or_odd ((j:ℕ) + r) with h | h
      · rw [h.neg_one_pow, if_pos (Nat.even_iff.1 h)]
      · rw [h.neg_one_pow, if_neg (by have := Nat.odd_iff.1 h; omega)]
    rw [hp]; split_ifs <;> ring
def rsz2 (I : List ℕ) (A : List (List ℚ)) : List (List ℚ) :=
  I.map (fun i => I.map (fun j => (A[i]?.getD [])[j]?.getD 0))
def rsz1 (I : List ℕ) (v : List ℚ) : List ℚ := I.map (fun i => v[i]?.getD 0)
theorem rsz2_eq {m : ℕ} (n : ℕ) (A : Matrix (Fin m) (Fin m) ℚ) :
    rsz2 (List.range n) (rowsL A) = rowsL (rszM n A) := by
  unfold rsz2 rowsL
  apply range_map_eq_ofFn
  intro i
  apply range_map_eq_ofFn
  intro j
  simp only [ofFn_getD, rszM]
  by_cases hi : (i:ℕ) < m
  · by_cases hj : (j:ℕ) < m
    · simp [hi, hj]
    · simp [hi, hj]
  · simp [hi]
theorem rsz1_eq {m : ℕ} (n : ℕ) (v : Fin m → ℚ) :
    rsz1 (List.range n) (List.ofFn v) = List.ofFn (rszV n v) := by
  unfold rsz1
  apply range_map_eq_ofFn
  intro i
  by_cases hi : (i:ℕ) < m <;> simp [ofFn_getD, rszV, hi]
theorem rsz2_int {m : ℕ} (n : ℕ) (A : Matrix (Fin m) (Fin m) ℤ) :
    (rsz2 (List.range n) (rowsL (fun i j => (A i j : ℚ)))).map (List.map Rat.num) =
      intRows (rszM n A) := by
  have h := rsz2_eq n (fun i j => (A i j : ℚ))
  rw [h]
  unfold rowsL intRows
  rw [List.map_ofFn]
  congr 1; funext i
  simp only [Function.comp_apply, List.map_ofFn]
  congr 1; funext j
  simp only [Function.comp_apply, rszM]
  split_ifs <;> simp
theorem rsz1_int {m : ℕ} (n : ℕ) (v : Fin m → ℤ) :
    (rsz1 (List.range n) (List.ofFn (fun i => (v i : ℚ)))).map Rat.num =
      List.ofFn (rszV n v) := by
  rw [rsz1_eq, List.map_ofFn]
  congr 1; funext i
  simp only [Function.comp_apply, rszV]
  split_ifs <;> simp
def outVecL (I : List ℕ) (BL : List (List ℚ)) (vL : List ℚ) (yL : List ℤ) : List ℚ :=
  I.map (fun r => vL[r]?.getD 0 +
    (I.map (fun j => (BL[r]?.getD [])[j]?.getD 0 * ((yL[j]?.getD 0 : ℤ) : ℚ))).sum)
theorem outVecL_eq {n : ℕ} (B' : Matrix (Fin n) (Fin n) ℚ) (v0 : Fin n → ℚ) (y : Fin n → ℤ) :
    outVecL (List.range n) (rowsL B') (List.ofFn v0) (List.ofFn y) = outVec B' v0 y := by
  unfold outVecL outVec rowsL
  apply range_map_eq_ofFn
  intro r
  simp only [ofFn_getD, r.2, dite_true]
  congr 1
  rw [range_map_eq_ofFn _ (fun j => B' r j * (y j : ℚ)), List.sum_ofFn]
  intro j
  simp [j.2]
end ChvatalOneHard398.SAT.Dec.P
namespace ChvatalOneHard398.SAT.Dec.P
open ChvatalOneHard398.SAT OnlineCRS.Combine ChvatalOneHard398.SAT.Codec
open scoped BigOperators
def encParamsL (u1 u2 : List Sym) (ps : List (List Sym)) (u4 : List Sym) (D : ℕ)
    (HL : List (List ℚ)) (tL : List ℚ) : List Sym :=
  frame u1 ++ frame u2 ++ frame (encList id ps) ++ frame u4 ++ frame (encNat D) ++
    frame (matL HL) ++ vecL tL
theorem encList_map {A : Type} (e : A → List Sym) (xs : List A) :
    encList e xs = encList id (xs.map e) := by
  unfold encList; simp [List.flatMap_map]
theorem encParams_eq (a : Params) : encParams a =
    encParamsL (List.replicate a.m 1) (List.replicate a.r 1) (a.p.map (fun q => List.replicate q 1))
      (List.replicate a.h 1) a.D (rowsL (fun i j => (a.H i j : ℚ))) (List.ofFn (fun i => (a.t i : ℚ))) := by
  unfold encParams encParamsL
  have h1 := encMat_eq (fun i j => (a.H i j : ℚ))
  rw [h1, encVec_eq, encList_map]
def bitQueryN {n : ℕ} (M0 : Matrix (Fin n) (Fin n) ℤ) (t' : Fin n → ℤ) (h : ℕ) (i : ℕ)
    (k : ℕ) (s : ℤ) : Params :=
  ⟨n, n, moduli n, h, 2 ^ k * M0.det.natAbs,
    fun r j => ((if r.1 = i then 1 else 2 ^ k) * M0.adjugate r j) %
      ((2 ^ k * M0.det.natAbs : ℕ) : ℤ),
    fun r => t' r - s * (if hi : i < n then M0 r ⟨i, hi⟩ else 0)⟩
theorem bitQuery_eq {n : ℕ} (M0 : Matrix (Fin n) (Fin n) ℤ) (t' : Fin n → ℤ) (h : ℕ) (i : Fin n)
    (k : ℕ) (s : ℤ) : bitQuery M0 t' h i k s = bitQueryN M0 t' h i.1 k s := by
  unfold bitQuery bitQueryN
  congr
  · funext r j; simp [Fin.ext_iff]
  · funext r; simp [i.2]
noncomputable def HLbase (I : List ℕ) (ML : List (List ℤ)) (D : ℕ) : List (List ℚ) :=
  I.map (fun r => I.map (fun j => ((adjL ML r j % (D:ℤ) : ℤ) : ℚ)))
noncomputable def HLbit (I : List ℕ) (ML : List (List ℤ)) (i P Dm : ℕ) : List (List ℚ) :=
  I.map (fun r => I.map (fun j =>
    ((((if r = i then 1 else (P:ℤ)) * adjL ML r j) % (Dm:ℤ) : ℤ) : ℚ)))
def tLq (I : List ℕ) (tL : List ℤ) : List ℚ := I.map (fun r => ((tL[r]?.getD 0 : ℤ) : ℚ))
def tLbit (I : List ℕ) (ML : List (List ℤ)) (tL : List ℤ) (i : ℕ) (s : ℤ) : List ℚ :=
  I.map (fun r => (((tL[r]?.getD 0) - s * ((ML[r]?.getD [])[i]?.getD 0) : ℤ) : ℚ))
theorem HLbase_eq {n : ℕ} (M0 : Matrix (Fin n) (Fin n) ℤ) (D : ℕ) :
    HLbase (List.range n) (intRows M0) D =
      rowsL (fun r j => ((M0.adjugate r j % (D:ℤ) : ℤ) : ℚ)) := by
  unfold HLbase rowsL
  apply range_map_eq_ofFn; intro r
  apply range_map_eq_ofFn; intro j
  rw [adjL_eq]
theorem HLbit_eq {n : ℕ} (M0 : Matrix (Fin n) (Fin n) ℤ) (i k D : ℕ) :
    HLbit (List.range n) (intRows M0) i (2 ^ k) (2 ^ k * D) =
      rowsL (fun r j => ((((if r.1 = i then 1 else 2 ^ k) * M0.adjugate r j) %
        ((2 ^ k * D : ℕ) : ℤ) : ℤ) : ℚ)) := by
  unfold HLbit rowsL
  apply range_map_eq_ofFn; intro r
  apply range_map_eq_ofFn; intro j
  rw [adjL_eq]; push_cast; rfl
theorem tLq_eq {n : ℕ} (t' : Fin n → ℤ) :
    tLq (List.range n) (List.ofFn t') = List.ofFn (fun i => (t' i : ℚ)) := by
  unfold tLq
  apply range_map_eq_ofFn; intro r
  simp [r.2]
theorem tLbit_eq {n : ℕ} (M0 : Matrix (Fin n) (Fin n) ℤ) (t' : Fin n → ℤ) (i : ℕ) (s : ℤ) :
    tLbit (List.range n) (intRows M0) (List.ofFn t') i s =
      List.ofFn (fun r => ((t' r - s * (if hi : i < n then M0 r ⟨i, hi⟩ else 0) : ℤ) : ℚ)) := by
  unfold tLbit intRows
  apply range_map_eq_ofFn; intro r
  simp only [ofFn_getD, r.2, dite_true]
theorem encParams_base {n : ℕ} (M0 : Matrix (Fin n) (Fin n) ℤ) (t' : Fin n → ℤ) (h : ℕ) :
    encParams (baseQuery M0 t' h) =
      encParamsL (List.replicate n 1) (List.replicate n 1) ((moduli n).map (fun q => List.replicate q 1))
        (List.replicate h 1) M0.det.natAbs (HLbase (List.range n) (intRows M0) M0.det.natAbs)
        (tLq (List.range n) (List.ofFn t')) := by
  rw [encParams_eq, HLbase_eq, tLq_eq]; rfl
theorem encParams_bit {n : ℕ} (M0 : Matrix (Fin n) (Fin n) ℤ) (t' : Fin n → ℤ) (h i k : ℕ) (s : ℤ) :
    encParams (bitQueryN M0 t' h i k s) =
      encParamsL (List.replicate n 1) (List.replicate n 1) ((moduli n).map (fun q => List.replicate q 1))
        (List.replicate h 1) (2 ^ k * M0.det.natAbs)
        (HLbit (List.range n) (intRows M0) i (2 ^ k) (2 ^ k * M0.det.natAbs))
        (tLbit (List.range n) (intRows M0) (List.ofFn t') i s) := by
  rw [encParams_eq, HLbit_eq, tLbit_eq]; rfl
end ChvatalOneHard398.SAT.Dec.P
namespace ChvatalOneHard398.SAT.Dec
open scoped BigOperators
theorem mem_moduli {n q : ℕ} (hq : q ∈ moduli n) :
    ∃ p, Nat.Prime p ∧ p ≤ PP n ∧ q = p ^ Nat.log p (PP n) := by
  unfold moduli at hq
  simp only [List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq] at hq
  obtain ⟨p, ⟨hp1, hp2⟩, rfl⟩ := hq
  exact ⟨p, hp2, by omega, rfl⟩
theorem moduli_ge_two {n q : ℕ} (hq : q ∈ moduli n) : 2 ≤ q := by
  obtain ⟨p, hp, hle, rfl⟩ := mem_moduli hq
  have hl : 0 < Nat.log p (PP n) := Nat.log_pos hp.one_lt hle
  calc 2 ≤ p := hp.two_le
    _ = p ^ 1 := (pow_one p).symm
    _ ≤ p ^ Nat.log p (PP n) := Nat.pow_le_pow_right hp.pos hl
theorem moduli_le {n q : ℕ} (hq : q ∈ moduli n) : q ≤ PP n := by
  obtain ⟨p, hp, hle, rfl⟩ := mem_moduli hq
  have : PP n ≠ 0 := by have := hp.two_le; omega
  exact Nat.pow_log_le_self p this
theorem moduli_pairwise (n : ℕ) : (moduli n).Pairwise Nat.Coprime := by
  unfold moduli
  rw [List.pairwise_map]
  have hlt : ((List.range (PP n + 1)).filter (fun q => decide (Nat.Prime q))).Pairwise (· < ·) :=
    (List.pairwise_lt_range).filter _
  refine hlt.imp_of_mem ?_
  intro a b ha hb hab
  simp only [List.mem_filter, decide_eq_true_eq] at ha hb
  apply Nat.Coprime.pow
  exact (Nat.coprime_primes ha.2 hb.2).2 (ne_of_lt hab)
theorem moduli_prod_pos (n : ℕ) : 0 < (moduli n).prod := by
  apply List.prod_pos
  intro q hq; have := moduli_ge_two hq; omega
theorem pow_hmax_le (n : ℕ) {h : ℕ} (hh : h ≤ hmax n) : 2 ^ h ≤ (moduli n).prod := by
  calc 2 ^ h ≤ 2 ^ hmax n := Nat.pow_le_pow_right (by norm_num) hh
    _ ≤ _ := Nat.pow_log_le_self 2 (moduli_prod_pos n).ne'
theorem le_foldl_max' (l : List ℕ) (b : ℕ) : b ≤ l.foldl max b ∧ ∀ q ∈ l, q ≤ l.foldl max b := by
  induction l generalizing b with
  | nil => simp
  | cons x l ih =>
    simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp]
    obtain ⟨h1, h2⟩ := ih (max b x)
    exact ⟨le_trans (le_max_left _ _) h1, le_trans (le_max_right _ _) h1, h2⟩
theorem foldl_max_le (l : List ℕ) (b c : ℕ) (hb : b ≤ c) (hl : ∀ q ∈ l, q ≤ c) :
    l.foldl max b ≤ c := by
  induction l generalizing b with
  | nil => simpa using hb
  | cons x l ih =>
    simp only [List.foldl_cons]
    exact ih _ (max_le hb (hl x (by simp))) (fun q hq => hl q (by simp [hq]))
theorem pmax_le (n : ℕ) : (moduli n).foldl max 0 ≤ PP n :=
  foldl_max_le _ _ _ (Nat.zero_le _) (fun q hq => moduli_le hq)
theorem moduli_prod_eq (n : ℕ) :
    (moduli n).prod = ∏ p ∈ (Finset.range (PP n + 1)).filter Nat.Prime, p ^ Nat.log p (PP n) := by
  rw [Finset.prod_eq_multiset_prod]
  unfold moduli
  simp [Finset.filter_val, Finset.range_val, Multiset.range, Multiset.filter_coe, Multiset.map_coe]
theorem choose_le_prod (n : ℕ) :
    (PP n).choose (PP n / 2) ≤ (moduli n).prod := by
  set P := PP n
  set C := P.choose (P / 2)
  have hC : C ≠ 0 := (Nat.choose_pos (Nat.div_le_self _ _)).ne'
  rw [moduli_prod_eq]
  conv_lhs => rw [← Nat.factorization_prod_pow_eq_self hC]
  rw [Finsupp.prod]
  calc ∏ p ∈ C.factorization.support, p ^ C.factorization p
      ≤ ∏ p ∈ C.factorization.support, p ^ Nat.log p P := by
        apply Finset.prod_le_prod' 
        intro p hp
        have hp' : Nat.Prime p := Nat.prime_of_mem_primeFactors (by simpa using hp)
        exact Nat.pow_le_pow_right hp'.pos Nat.factorization_choose_le_log
    _ ≤ ∏ p ∈ (Finset.range (P + 1)).filter Nat.Prime, p ^ Nat.log p P := by
        apply Finset.prod_le_prod_of_subset_of_one_le'
        · intro p hp
          have hp' : Nat.Prime p := Nat.prime_of_mem_primeFactors (by simpa using hp)
          simp only [Finset.mem_filter, Finset.mem_range]
          refine ⟨?_, hp'⟩
          by_contra hlt
          have : C.factorization p = 0 := Nat.factorization_choose_eq_zero_of_lt (by omega)
          exact (Finsupp.mem_support_iff.mp hp) this
        · intro p hp _
          simp only [Finset.mem_filter] at hp
          exact Nat.one_le_pow _ _ hp.2.pos
theorem four_pow_le_prod (n : ℕ) :
    4 ^ (n - n / 16) ≤ (2 * (n - n / 16) + 1) * (moduli n).prod := by
  have h := Nat.four_pow_le_two_mul_add_one_mul_central_binom (n - n / 16)
  have h2 := choose_le_prod n
  have hP : PP n = 2 * (n - n / 16) := rfl
  rw [hP, show 2 * (n - n / 16) / 2 = n - n / 16 by omega] at h2
  calc _ ≤ _ := h
    _ ≤ _ := Nat.mul_le_mul_left _ h2
theorem prod_le_pow (n : ℕ) : (moduli n).prod ≤ 2 ^ (PP n * (PP n + 1)) := by
  have hlen : (moduli n).length ≤ PP n + 1 := by
    unfold moduli; simp only [List.length_map]
    exact (List.length_filter_le _ _).trans (by simp)
  calc (moduli n).prod ≤ (PP n) ^ (moduli n).length :=
        List.prod_le_pow_card _ _ (fun q hq => moduli_le hq)
    _ ≤ (2 ^ PP n) ^ (moduli n).length := Nat.pow_le_pow_left (Nat.lt_two_pow_self).le _
    _ ≤ (2 ^ PP n) ^ (PP n + 1) := Nat.pow_le_pow_right (Nat.one_le_two_pow) hlen
    _ = 2 ^ (PP n * (PP n + 1)) := by rw [← pow_mul]
theorem hmax_le (n : ℕ) : hmax n ≤ PP n * (PP n + 1) := by
  have h1 := Nat.pow_log_le_self 2 (moduli_prod_pos n).ne'
  have h2 := prod_le_pow n
  have := le_trans h1 h2
  exact (Nat.pow_le_pow_iff_right (by norm_num)).1 this
theorem PP_le (n : ℕ) : PP n ≤ 2 * n := by unfold PP; omega
end ChvatalOneHard398.SAT.Dec
namespace ChvatalOneHard398.SAT.Dec.P
open ChvatalOneHard398.SAT OnlineCRS.Combine ChvatalOneHard398.SAT.Codec
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
variable {α : Type} [Coding α]
@[fun_prop] theorem poly_band {a b : α → Bool} (ha : Poly a) (hb : Poly b) :
    Poly (fun x => a x && b x) := Poly.comp Poly.bool_and (Poly.pair ha hb)
@[fun_prop] theorem poly_bor {a b : α → Bool} (ha : Poly a) (hb : Poly b) :
    Poly (fun x => a x || b x) := Poly.comp Poly.bool_or (Poly.pair ha hb)
@[fun_prop] theorem poly_bnot {a : α → Bool} (ha : Poly a) :
    Poly (fun x => !a x) := Poly.comp Poly.bool_not ha
theorem size_mul_le (a b : ℕ) : (a * b).size ≤ a.size + b.size := by
  rw [Nat.size_le, pow_add]
  have ha := Nat.lt_size_self a
  have hb := Nat.lt_size_self b
  calc a * b ≤ a * 2 ^ b.size := Nat.mul_le_mul_left _ hb.le
    _ < 2 ^ a.size * 2 ^ b.size := by
        rcases Nat.eq_zero_or_pos (2 ^ b.size) with h | h
        · exact absurd h (by positivity)
        · exact Nat.mul_lt_mul_of_pos_right ha h
def primeTest (R : List ℕ) (q : ℕ) : Bool :=
  decide (2 ≤ q) && ((R.take q).filter (fun d => decide (2 ≤ d) && decide (q % d = 0))).isEmpty
theorem primeTest_eq (P q : ℕ) (hq : q ≤ P) :
    primeTest (List.range (P + 1)) q = decide (Nat.Prime q) := by
  unfold primeTest
  rw [List.take_range, show min q (P + 1) = q by omega]
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff, List.filter_eq_nil_iff,
    List.mem_range, Bool.and_eq_true, decide_eq_true_eq, not_and]
  rw [Nat.prime_def_lt']
  constructor
  · rintro ⟨h2, h⟩
    refine ⟨h2, fun m hm hmq hdvd => h m hmq hm (Nat.mod_eq_zero_of_dvd hdvd)⟩
  · rintro ⟨h2, h⟩
    exact ⟨h2, fun m hmq hm hmod => h m hm hmq (Nat.dvd_of_mod_eq_zero hmod)⟩
def powStep (P q v : ℕ) : ℕ := if v * q ≤ P then v * q else v
def powMax (R : List ℕ) (P q : ℕ) : ℕ := R.foldl (fun v _ => powStep P q v) 1
theorem powMax_aux (P q : ℕ) (hq : 2 ≤ q) (hP : 1 ≤ P) (l : List ℕ) (t : ℕ)
    (ht : t ≤ Nat.log q P) :
    l.foldl (fun v _ => powStep P q v) (q ^ t) = q ^ (min (t + l.length) (Nat.log q P)) := by
  induction l generalizing t with
  | nil => simp [min_eq_left ht]
  | cons a l ih =>
    simp only [List.foldl_cons, List.length_cons]
    rcases Nat.lt_or_ge t (Nat.log q P) with hlt | hge
    · have hle : q ^ t * q ≤ P := by
        rw [← pow_succ]
        exact (Nat.pow_le_pow_right (by omega) hlt).trans (Nat.pow_log_le_self q (by omega))
      have : powStep P q (q ^ t) = q ^ (t + 1) := by unfold powStep; rw [if_pos hle, pow_succ]
      rw [this, ih (t + 1) hlt]
      congr 2; omega
    · have ht' : t = Nat.log q P := le_antisymm ht hge
      have hgt : ¬ q ^ t * q ≤ P := by
        rw [← pow_succ, ht']
        exact not_le.2 (Nat.lt_pow_succ_log_self (by omega) P)
      have : powStep P q (q ^ t) = q ^ t := by unfold powStep; rw [if_neg hgt]
      rw [this, ih t ht]
      congr 1; omega
theorem powMax_eq (P q : ℕ) (hq : 2 ≤ q) (hP : 1 ≤ P) :
    powMax (List.range (P + 1)) P q = q ^ Nat.log q P := by
  unfold powMax
  have h := powMax_aux P q hq hP (List.range (P + 1)) 0 (Nat.zero_le _)
  rw [pow_zero] at h
  rw [h]
  congr 1
  have hL : Nat.log q P < q ^ Nat.log q P := Nat.lt_pow_self (by omega)
  have hL2 := Nat.pow_log_le_self q (show P ≠ 0 by omega)
  simp only [List.length_range]; omega
def moduliL (R : List ℕ) (P : ℕ) : List ℕ := (R.filter (primeTest R)).map (powMax R P)
theorem moduliL_eq (n : ℕ) : moduliL (List.range (PP n + 1)) (PP n) = moduli n := by
  unfold moduliL moduli
  have h1 : (List.range (PP n + 1)).filter (primeTest (List.range (PP n + 1))) =
      (List.range (PP n + 1)).filter (fun q => decide (Nat.Prime q)) := by
    apply List.filter_congr
    intro q hq
    rw [primeTest_eq _ _ (by simp at hq; omega)]
  rw [h1]
  apply List.map_congr_left
  intro q hq
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hq
  exact powMax_eq _ _ hq.2.two_le (by have := hq.2.two_le; omega)
def Rof {β : Type} (U : List β) : List ℕ :=
  List.range ((0 :: (U.map (fun _ => (0:ℕ)) ++ U.map (fun _ => (0:ℕ)))).take (PP U.length + 1)).length
theorem Rof_eq {β : Type} (U : List β) : Rof U = List.range (PP U.length + 1) := by
  unfold Rof
  congr 1
  simp only [List.length_take, List.length_cons, List.length_append, List.length_map]
  unfold PP; omega
theorem primeTest_poly : Poly (fun x : List ℕ × ℕ => primeTest x.1 x.2) := by
  unfold primeTest; fun_prop
theorem powMax_poly : Poly (fun x : (List ℕ × ℕ) × ℕ => powMax x.1.1 x.1.2 x.2) := by
  unfold powMax
  apply FptBridge.poly_foldl_grow (op := fun (a : (List ℕ × ℕ) × ℕ) (g : ℕ) (_ : ℕ) => powStep a.1.2 a.2 g)
    (xs := fun a => a.1.1) (g0 := fun _ => 1)
  · unfold powStep; fun_prop
  · fun_prop
  · fun_prop
  · intro a g b
    show (enc (powStep a.1.2 a.2 g)).length ≤ (enc g).length + 0 * _ + (Polynomial.X).eval (enc a).length
    simp only [enc_nat, zero_mul, add_zero, Polynomial.eval_X]
    have h1 : (enc a).length = 2 * (enc a.1).length + 1 + (enc a.2).length := enc_pair a
    have h2 : (enc a.2).length = a.2.size := enc_nat _
    unfold powStep
    split_ifs
    · have := size_mul_le g a.2; omega
    · omega
theorem moduliL_poly : Poly (fun x : List ℕ × ℕ => moduliL x.1 x.2) := by
  unfold moduliL
  have h1 := primeTest_poly
  have h2 := powMax_poly
  fun_prop
end ChvatalOneHard398.SAT.Dec.P
namespace ChvatalOneHard398.SAT.Dec.P
open ChvatalOneHard398.SAT OnlineCRS.Combine ChvatalOneHard398.SAT.Codec ChvatalOneHard398.SAT.Bridge
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
abbrev CIn := Coded (encStepIn encBDD)
theorem encBDD_poly : Poly (fun c : CIn => encBDD c.val.1) := by
  have h : (fun c : CIn => encBDD c.val.1) = fun c => (unframe (encStepIn encBDD c.val)).1 := by
    funext c; simp [encStepIn, unframe_frame]
  rw [h]
  exact Poly.comp (f := fun w => (unframe w).1) (g := fun c : CIn => encStepIn encBDD c.val)
    unframe_fst_poly (coded_val_poly _)
theorem nC_poly : Poly (fun c : CIn => c.val.1.n) :=
  Poly.comp (f := fun d : (ℕ × (List (List ℚ) × List ℚ)) × List Bool => d.1.1) (by fun_prop) stepIn_poly
theorem rowsC_poly : Poly (fun c : CIn => rowsL c.val.1.basis) :=
  Poly.comp (f := fun d : (ℕ × (List (List ℚ) × List ℚ)) × List Bool => d.1.2.1) (by fun_prop) stepIn_poly
theorem tgtC_poly : Poly (fun c : CIn => List.ofFn c.val.1.target) :=
  Poly.comp (f := fun d : (ℕ × (List (List ℚ) × List ℚ)) × List Bool => d.1.2.2) (by fun_prop) stepIn_poly
theorem histC_poly : Poly (fun c : CIn => c.val.2) :=
  Poly.comp (f := fun d : (ℕ × (List (List ℚ) × List ℚ)) × List Bool => d.2) (by fun_prop) stepIn_poly
theorem nu_eq' (n : ℕ) : nu n = ((n:ℚ)+1)*((n:ℚ)+1)*((n:ℚ)+1)*((n:ℚ)+1) := by unfold nu; ring
theorem roundIn_mk_poly : Poly (fun c : CIn => (⟨(c.val.1, nu c.val.1.n)⟩ : Coded encRoundInput)) := by
  apply coded_mk_poly
  have h1 := encBDD_poly
  have h2 := nC_poly
  have : (fun c : CIn => encRoundInput (c.val.1, nu c.val.1.n)) =
      fun c => frame (encBDD c.val.1) ++ encRat (((c.val.1.n:ℚ)+1)*((c.val.1.n:ℚ)+1)*((c.val.1.n:ℚ)+1)*((c.val.1.n:ℚ)+1)) := by
    funext c; simp only [encRoundInput, nu_eq']
  rw [this]
  have h3 := encRat_poly
  fun_prop
theorem ow_poly (f : RoundInput → RoundData) (hf : PolyTime encRoundInput encRoundData f) :
    Poly (fun c : CIn => encRoundData (f (c.val.1, nu c.val.1.n))) := by
  have h2 := poly_of_polyTime hf
  have h3 := coded_val_poly encRoundData
  exact Poly.comp (f := fun y : Coded encRoundData => encRoundData y.val)
    (g := fun c : CIn => (⟨f (c.val.1, nu c.val.1.n)⟩ : Coded encRoundData)) h3
    (Poly.comp (f := fun y : Coded encRoundInput => (⟨f y.val⟩ : Coded encRoundData))
      (g := fun c : CIn => (⟨(c.val.1, nu c.val.1.n)⟩ : Coded encRoundInput)) h2 roundIn_mk_poly)
theorem piece1_enc (o : RoundData) : piece 1 (encRoundData o) = matL (rowsL o.basis) := by
  unfold encRoundData
  simp only [List.append_assoc, piece_frame, piece_zero_frame, encMat_eq]
theorem piece2_enc (o : RoundData) : piece 2 (encRoundData o) = vecL (List.ofFn o.v0) := by
  unfold encRoundData
  simp only [List.append_assoc, piece_frame, piece_zero_frame, encVec_eq]
theorem piece4_enc (o : RoundData) :
    piece 4 (encRoundData o) = matL (rowsL (fun i j => (o.matrix i j : ℚ))) := by
  unfold encRoundData
  simp only [List.append_assoc, piece_frame, piece_zero_frame]
  exact encMat_eq _
theorem peel5_enc (o : RoundData) :
    peel 5 (encRoundData o) = vecL (List.ofFn (fun i => (o.target i : ℚ))) := by
  unfold encRoundData
  simp only [List.append_assoc, peel_frame]
  rw [encVec_eq]; rfl
def BLof (I : List ℕ) (w : List Sym) : List (List ℚ) := rsz2 I (matParse (piece 1 w))
def vLof (I : List ℕ) (w : List Sym) : List ℚ := rsz1 I (vecParse (piece 2 w))
def MLof (I : List ℕ) (w : List Sym) : List (List ℤ) :=
  (rsz2 I (matParse (piece 4 w))).map (List.map Rat.num)
def tLof (I : List ℕ) (w : List Sym) : List ℤ := (rsz1 I (vecParse (peel 5 w))).map Rat.num
theorem BLof_eq (n : ℕ) (o : RoundData) :
    BLof (List.range n) (encRoundData o) = rowsL (rszM n o.basis) := by
  unfold BLof; rw [piece1_enc, matParse_matL, rsz2_eq]
theorem vLof_eq (n : ℕ) (o : RoundData) :
    vLof (List.range n) (encRoundData o) = List.ofFn (rszV n o.v0) := by
  unfold vLof; rw [piece2_enc, vecParse_vecL, rsz1_eq]
theorem MLof_eq (n : ℕ) (o : RoundData) :
    MLof (List.range n) (encRoundData o) = intRows (rszM n o.matrix) := by
  unfold MLof; rw [piece4_enc, matParse_matL, rsz2_int]
theorem tLof_eq (n : ℕ) (o : RoundData) :
    tLof (List.range n) (encRoundData o) = List.ofFn (rszV n o.target) := by
  unfold tLof; rw [peel5_enc, vecParse_vecL, rsz1_int]
theorem rsz2_poly : Poly (fun x : List ℕ × List (List ℚ) => rsz2 x.1 x.2) := by
  unfold rsz2; fun_prop
theorem rsz1_poly : Poly (fun x : List ℕ × List ℚ => rsz1 x.1 x.2) := by
  unfold rsz1; fun_prop
theorem comp2 {α β γ δ : Type} [Coding α] [Coding β] [Coding γ] [Coding δ] {f : β → γ → δ}
    {g : α → β} {h : α → γ} (hf : Poly (fun y : β × γ => f y.1 y.2)) (hg : Poly g) (hh : Poly h) :
    Poly (fun a => f (g a) (h a)) := by
  have := Poly.comp hf (Poly.pair hg hh)
  simpa only using this
theorem comp1 {α β δ : Type} [Coding α] [Coding β] [Coding δ] {f : β → δ}
    {g : α → β} (hf : Poly f) (hg : Poly g) : Poly (fun a => f (g a)) := Poly.comp hf hg
theorem num_map_poly : Poly (fun l : List ℚ => l.map Rat.num) :=
  Poly.list_map (f := fun (_ : List ℚ) (q : ℚ) => q.num) (as := fun l => l) (Poly.comp rat_num_poly Poly.snd) Poly.identity
theorem num_map2_poly : Poly (fun l : List (List ℚ) => l.map (List.map Rat.num)) :=
  Poly.list_map (f := fun (_ : List (List ℚ)) (r : List ℚ) => r.map Rat.num) (as := fun l => l) (Poly.comp num_map_poly Poly.snd)
    Poly.identity
theorem BLof_poly : Poly (fun x : List ℕ × List Sym => BLof x.1 x.2) := by
  unfold BLof
  exact comp2 (f := rsz2) rsz2_poly Poly.fst
    (comp1 (f := matParse) matParse_poly (comp1 (f := piece 1) (piece_poly 1) Poly.snd))
theorem vLof_poly : Poly (fun x : List ℕ × List Sym => vLof x.1 x.2) := by
  unfold vLof
  exact comp2 (f := rsz1) rsz1_poly Poly.fst
    (comp1 (f := vecParse) vecParse_poly (comp1 (f := piece 2) (piece_poly 2) Poly.snd))
theorem MLof_poly : Poly (fun x : List ℕ × List Sym => MLof x.1 x.2) := by
  unfold MLof
  exact comp1 (f := fun l : List (List ℚ) => l.map (List.map Rat.num)) num_map2_poly
    (comp2 (f := rsz2) rsz2_poly Poly.fst
      (comp1 (f := matParse) matParse_poly (comp1 (f := piece 4) (piece_poly 4) Poly.snd)))
theorem tLof_poly : Poly (fun x : List ℕ × List Sym => tLof x.1 x.2) := by
  unfold tLof
  exact comp1 (f := fun l : List ℚ => l.map Rat.num) num_map_poly
    (comp2 (f := rsz1) rsz1_poly Poly.fst
      (comp1 (f := vecParse) vecParse_poly (comp1 (f := peel 5) (peel_poly 5) Poly.snd)))
end ChvatalOneHard398.SAT.Dec.P
namespace ChvatalOneHard398.SAT.Dec.P
open ChvatalOneHard398.SAT OnlineCRS.Combine ChvatalOneHard398.SAT.Codec ChvatalOneHard398.SAT.Bridge
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
theorem detL_poly : Poly detL :=
  (Classical.choose_spec InfoLossLAR.WorstCase.RegevSketch.native_integer_determinant).1
theorem eraseIdx_poly {β : Type} [Coding β] [Inhabited β] :
    Poly (fun x : List β × ℕ => x.1.eraseIdx x.2) := by
  have : (fun x : List β × ℕ => x.1.eraseIdx x.2) = fun x => x.1.take x.2 ++ x.1.drop (x.2 + 1) := by
    funext x; rw [List.eraseIdx_eq_take_drop_succ]
  rw [this]
  exact append_poly (take_poly Poly.fst Poly.snd) (drop_poly Poly.fst (nat_add_poly Poly.snd (Automatic.Poly.const 1)))
@[fun_prop] theorem poly_eraseIdx {α β : Type} [Coding α] [Coding β] [Inhabited β] {l : α → List β}
    {i : α → ℕ} (hl : Poly l) (hi : Poly i) : Poly (fun x => (l x).eraseIdx (i x)) :=
  comp2 (f := List.eraseIdx) eraseIdx_poly hl hi
@[fun_prop] theorem poly_detL {α : Type} [Coding α] {l : α → List (List ℤ)} (hl : Poly l) :
    Poly (fun x => detL (l x)) := comp1 detL_poly hl
theorem minor_poly : Poly (fun x : (List (List ℤ) × ℕ) × ℕ =>
    (x.1.1.eraseIdx x.2).map (fun row => row.eraseIdx x.1.2)) := by
  fun_prop
theorem adjL_poly : Poly (fun x : (List (List ℤ) × ℕ) × ℕ => adjL x.1.1 x.1.2 x.2) := by
  unfold adjL
  have h := minor_poly
  have hd : Poly (fun x : (List (List ℤ) × ℕ) × ℕ =>
      detL ((x.1.1.eraseIdx x.2).map (fun row => row.eraseIdx x.1.2))) := comp1 detL_poly h
  fun_prop
@[fun_prop] theorem poly_adjL {α : Type} [Coding α] {M : α → List (List ℤ)} {r j : α → ℕ}
    (hM : Poly M) (hr : Poly r) (hj : Poly j) : Poly (fun x => adjL (M x) (r x) (j x)) := by
  have := Poly.comp adjL_poly (Poly.pair (Poly.pair hM hr) hj)
  simpa only using this
theorem HLbase_poly : Poly (fun x : (List ℕ × List (List ℤ)) × ℕ => HLbase x.1.1 x.1.2 x.2) := by
  unfold HLbase; fun_prop
theorem HLbit_poly : Poly (fun x : ((List ℕ × List (List ℤ)) × ℕ) × (ℕ × ℕ) =>
    HLbit x.1.1.1 x.1.1.2 x.1.2 x.2.1 x.2.2) := by
  unfold HLbit; fun_prop
theorem tLq_poly : Poly (fun x : List ℕ × List ℤ => tLq x.1 x.2) := by
  unfold tLq; fun_prop
theorem tLbit_poly : Poly (fun x : ((List ℕ × List (List ℤ)) × List ℤ) × (ℕ × ℤ) =>
    tLbit x.1.1.1 x.1.1.2 x.1.2 x.2.1 x.2.2) := by
  unfold tLbit; fun_prop
theorem outVecL_poly : Poly (fun x : (List ℕ × List (List ℚ)) × (List ℚ × List ℤ) =>
    outVecL x.1.1 x.1.2 x.2.1 x.2.2) := by
  unfold outVecL; fun_prop
theorem encParamsL_poly : Poly (fun x : ((List Sym × List Sym) × List (List Sym)) ×
    ((List Sym × ℕ) × (List (List ℚ) × List ℚ)) =>
    encParamsL x.1.1.1 x.1.1.2 x.1.2 x.2.1.1 x.2.1.2 x.2.2.1 x.2.2.2) := by
  unfold encParamsL
  have h1 : Poly (encList (id : List Sym → List Sym)) := encList_poly Poly.identity
  have h2 := matL_poly
  have h3 := vecL_poly
  fun_prop
def bitSumL (LW : List Sym) (rest : List Bool) (base len : ℕ) : ℤ :=
  ((List.range (LW.take len).length).map (fun l =>
    if rest[base + l]?.getD false then (0:ℤ) else ((2 ^ (LW.take l).length : ℕ) : ℤ))).sum
theorem bitSumL_eq (LW : List Sym) (rest : List Bool) (base len : ℕ) (h : len ≤ LW.length) :
    bitSumL LW rest base len = bitSum rest base len := by
  unfold bitSumL bitSum
  rw [List.length_take, min_eq_left h, ← sum_range_list]
  congr 1
  apply List.map_congr_left
  intro l hl
  simp only [List.mem_range] at hl
  rw [List.length_take, min_eq_left (by omega), List.getD_eq_getElem?_getD]
  push_cast; rfl
theorem bitTerm_poly : Poly (fun x : (List Sym × List Bool × ℕ) × ℕ =>
    if x.1.2.1[x.1.2.2 + x.2]?.getD false then (0:ℤ) else ((2 ^ (x.1.1.take x.2).length : ℕ) : ℤ)) := by
  have h1 : Poly (fun x : (List Sym × List Bool × ℕ) × ℕ => x.1.2.1[x.1.2.2 + x.2]?.getD false) := by
    fun_prop
  have h2 : Poly (fun x : (List Sym × List Bool × ℕ) × ℕ => (2 ^ (x.1.1.take x.2).length : ℕ)) := by
    apply poly_pow_length
    exact take_poly (by fun_prop) (by fun_prop)
  exact Poly.ite h1 (Automatic.Poly.const _) (poly_int_ofNat h2)
theorem bitSumL_poly : Poly (fun x : ((List Sym × List Bool) × ℕ) × ℕ =>
    bitSumL x.1.1.1 x.1.1.2 x.1.2 x.2) := by
  unfold bitSumL
  have h := bitTerm_poly
  have hm : Poly (fun x : ((List Sym × List Bool) × ℕ) × ℕ =>
      (List.range (x.1.1.1.take x.2).length).map (fun l =>
        if x.1.1.2[x.1.2 + l]?.getD false then (0:ℤ) else ((2 ^ (x.1.1.1.take l).length : ℕ) : ℤ))) := by
    apply Poly.list_map (f := fun (x : ((List Sym × List Bool) × ℕ) × ℕ) (l : ℕ) =>
        if x.1.1.2[x.1.2 + l]?.getD false then (0:ℤ) else ((2 ^ (x.1.1.1.take l).length : ℕ) : ℤ))
    · have := Poly.comp h (Poly.pair (Poly.pair
        (f := fun y : (((List Sym × List Bool) × ℕ) × ℕ) × ℕ => y.1.1.1.1) (by fun_prop)
        (g := fun y => (y.1.1.1.2, y.1.1.2)) (by fun_prop)) (g := fun y => y.2) (by fun_prop))
      simpa only using this
    · exact poly_range_length (take_poly (by fun_prop) (by fun_prop))
  fun_prop
def yfinL (I : List ℕ) (LW : List Sym) (rest : List Bool) : List ℤ :=
  I.map (fun r => -((2 ^ LW.tail.length : ℕ) : ℤ) + bitSumL LW rest (r * LW.length) LW.length)
theorem yfinL_eq (n B : ℕ) (LW : List Sym) (rest : List Bool) (h : LW.length = B + 1) :
    yfinL (List.range n) LW rest =
      List.ofFn (fun r : Fin n => -(2:ℤ) ^ B + bitSum rest (r.1 * (B + 1)) (B + 1)) := by
  unfold yfinL
  apply range_map_eq_ofFn
  intro r
  rw [bitSumL_eq _ _ _ _ le_rfl, List.length_tail, h]
  push_cast; simp
theorem yfinL_poly : Poly (fun x : List ℕ × (List Sym × List Bool) => yfinL x.1 x.2.1 x.2.2) := by
  unfold yfinL
  have h := bitSumL_poly
  have h' : Poly (fun x : (List ℕ × (List Sym × List Bool)) × ℕ =>
      bitSumL x.1.2.1 x.1.2.2 (x.2 * x.1.2.1.length) x.1.2.1.length) := by
    have := Poly.comp h (Poly.pair (Poly.pair (Poly.pair
      (f := fun x : (List ℕ × (List Sym × List Bool)) × ℕ => x.1.2.1) (by fun_prop)
      (g := fun x => x.1.2.2) (by fun_prop)) (g := fun x => x.2 * x.1.2.1.length) (by fun_prop))
      (g := fun x => x.1.2.1.length) (by fun_prop))
    simpa only using this
  fun_prop
end ChvatalOneHard398.SAT.Dec.P
namespace ChvatalOneHard398.SAT.Dec.P
open ChvatalOneHard398.SAT OnlineCRS.Combine ChvatalOneHard398.SAT.Codec ChvatalOneHard398.SAT.Bridge
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
section
variable (f : RoundInput → RoundData)
def oC (c : CIn) : RoundData := f (c.val.1, nu c.val.1.n)
def owC (c : CIn) : List Sym := encRoundData (oC f c)
def IC (c : CIn) : List ℕ := List.range (rowsL c.val.1.basis).length
def BLC (c : CIn) : List (List ℚ) := BLof (IC c) (owC f c)
def vLC (c : CIn) : List ℚ := vLof (IC c) (owC f c)
def MLC (c : CIn) : List (List ℤ) := MLof (IC c) (owC f c)
def tLC (c : CIn) : List ℤ := tLof (IC c) (owC f c)
def LBC (c : CIn) : List Sym :=
  (((0:Sym) :: owC f c).flatMap (fun _ => ((0:Sym) :: owC f c).flatMap (fun _ => (0:Sym) :: owC f c))) ++
  (((0:Sym) :: owC f c).flatMap (fun _ => ((0:Sym) :: owC f c).flatMap (fun _ => (0:Sym) :: owC f c))) ++
  (((0:Sym) :: owC f c).flatMap (fun _ => ((0:Sym) :: owC f c).flatMap (fun _ => (0:Sym) :: owC f c))) ++
  (((0:Sym) :: owC f c).flatMap (fun _ => ((0:Sym) :: owC f c).flatMap (fun _ => (0:Sym) :: owC f c))) ++
  (((0:Sym) :: owC f c).flatMap (fun _ => ((0:Sym) :: owC f c).flatMap (fun _ => (0:Sym) :: owC f c))) ++
  (((0:Sym) :: owC f c).flatMap (fun _ => ((0:Sym) :: owC f c).flatMap (fun _ => (0:Sym) :: owC f c))) ++
  (((0:Sym) :: owC f c).flatMap (fun _ => ((0:Sym) :: owC f c).flatMap (fun _ => (0:Sym) :: owC f c))) ++
  (((0:Sym) :: owC f c).flatMap (fun _ => ((0:Sym) :: owC f c).flatMap (fun _ => (0:Sym) :: owC f c)))
def LWC (c : CIn) : List Sym := (0:Sym) :: LBC f c
theorem IC_eq (c : CIn) : IC c = List.range c.val.1.n := by
  unfold IC rowsL; rw [List.length_ofFn]
theorem flat3_len {β : Type} (L : List β) :
    (L.flatMap (fun _ => L.flatMap (fun _ => L))).length = L.length ^ 3 := by
  rw [List.length_flatMap]
  have : ∀ a ∈ L, (L.flatMap (fun _ => L)).length = L.length * L.length := by
    intro a _; rw [List.length_flatMap]; simp
  rw [List.map_congr_left this]; simp; ring
theorem LBC_len (c : CIn) : (LBC f c).length = bitsB (oC f c) := by
  unfold LBC bitsB
  simp only [List.length_append, flat3_len, List.length_cons]
  unfold owC; ring
theorem LWC_len (c : CIn) : (LWC f c).length = bitsB (oC f c) + 1 := by
  unfold LWC; rw [List.length_cons, LBC_len]
theorem BLC_eq (c : CIn) : BLC f c = rowsL (rszM c.val.1.n (oC f c).basis) := by
  unfold BLC owC; rw [IC_eq, BLof_eq]
theorem vLC_eq (c : CIn) : vLC f c = List.ofFn (rszV c.val.1.n (oC f c).v0) := by
  unfold vLC owC; rw [IC_eq, vLof_eq]
theorem MLC_eq (c : CIn) : MLC f c = intRows (rszM c.val.1.n (oC f c).matrix) := by
  unfold MLC owC; rw [IC_eq, MLof_eq]
theorem tLC_eq (c : CIn) : tLC f c = List.ofFn (rszV c.val.1.n (oC f c).target) := by
  unfold tLC owC; rw [IC_eq, tLof_eq]
def RC (c : CIn) : List ℕ := Rof (rowsL c.val.1.basis)
def PPC (c : CIn) : ℕ := 2 * ((rowsL c.val.1.basis).length - (rowsL c.val.1.basis).length / 16)
def psC (c : CIn) : List (List Sym) :=
  (moduliL (RC c) (PPC c)).map (fun q => ((RC c).take q).map (fun _ => (1:Sym)))
def HC (c : CIn) : ℕ := Nat.log 2 (moduliL (RC c) (PPC c)).prod
theorem RC_eq (c : CIn) : RC c = List.range (PP c.val.1.n + 1) := by
  unfold RC; rw [Rof_eq]; unfold rowsL; rw [List.length_ofFn]
theorem PPC_eq (c : CIn) : PPC c = PP c.val.1.n := by
  unfold PPC rowsL; rw [List.length_ofFn]; rfl
theorem moduliC_eq (c : CIn) : moduliL (RC c) (PPC c) = moduli c.val.1.n := by
  rw [RC_eq, PPC_eq, moduliL_eq]
theorem psC_eq (c : CIn) : psC c = (moduli c.val.1.n).map (fun q => List.replicate q (1:Sym)) := by
  unfold psC
  rw [moduliC_eq]
  apply List.map_congr_left
  intro q hq
  rw [RC_eq, List.take_range, min_eq_left (by have := moduli_le hq; omega)]
  simp [List.map_const']
theorem HC_eq (c : CIn) : HC c = hmax c.val.1.n := by
  unfold HC hmax; rw [moduliC_eq]
end
theorem rowsLen_poly : Poly (fun c : CIn => (rowsL c.val.1.basis).length) :=
  comp1 (f := List.length) Poly.list_length rowsC_poly
theorem IC_poly : Poly IC := by
  unfold IC; exact poly_range_length rowsC_poly
section
variable (f : RoundInput → RoundData) (hf : PolyTime encRoundInput encRoundData f)
include hf
theorem owC_poly : Poly (owC f) := ow_poly f hf
theorem BLC_poly : Poly (BLC f) := comp2 (f := BLof) BLof_poly IC_poly (owC_poly f hf)
theorem vLC_poly : Poly (vLC f) := comp2 (f := vLof) vLof_poly IC_poly (owC_poly f hf)
theorem MLC_poly : Poly (MLC f) := comp2 (f := MLof) MLof_poly IC_poly (owC_poly f hf)
theorem tLC_poly : Poly (tLC f) := comp2 (f := tLof) tLof_poly IC_poly (owC_poly f hf)
theorem LBC_poly : Poly (LBC f) := by
  have h := owC_poly f hf
  unfold LBC
  fun_prop
theorem LWC_poly : Poly (LWC f) := by
  have h := LBC_poly f hf
  unfold LWC
  exact cons_poly (Automatic.Poly.const _) h
end
theorem RC_poly : Poly RC := by
  unfold RC Rof PP
  have h := rowsC_poly
  fun_prop
theorem PPC_poly : Poly PPC := by
  unfold PPC
  have h := rowsLen_poly
  fun_prop
theorem moduliC_poly : Poly (fun c : CIn => moduliL (RC c) (PPC c)) :=
  comp2 (f := moduliL) moduliL_poly RC_poly PPC_poly
theorem psC_poly : Poly psC := by
  unfold psC
  have h1 := moduliC_poly
  have h2 : Poly (fun p : CIn × ℕ => ((RC p.1).take p.2).map (fun _ => (1:Sym))) :=
    poly_sym_const_map 1 (take_poly (comp1 (f := RC) RC_poly Poly.fst) Poly.snd)
  exact Poly.list_map (f := fun (c : CIn) (q : ℕ) => ((RC c).take q).map (fun _ => (1:Sym))) h2 h1
theorem HC_poly : Poly HC := by
  unfold HC
  have h1 := moduliC_poly
  fun_prop
end ChvatalOneHard398.SAT.Dec.P
namespace ChvatalOneHard398.SAT.Dec.P
open ChvatalOneHard398.SAT OnlineCRS.Combine ChvatalOneHard398.SAT.Codec ChvatalOneHard398.SAT.Bridge
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
section
variable (f : RoundInput → RoundData)
def M0R (c : CIn) : Matrix (Fin c.val.1.n) (Fin c.val.1.n) ℤ := rszM c.val.1.n (oC f c).matrix
def t'R (c : CIn) : Fin c.val.1.n → ℤ := rszV c.val.1.n (oC f c).target
def jC (c : CIn) : ℕ := c.val.2.findIdx id
def restC (c : CIn) : List Bool := c.val.2.drop (jC c + 1)
def iR (c : CIn) : ℕ := (restC c).length / (bitsB (oC f c) + 1)
def kkR (c : CIn) : ℕ := (restC c).length % (bitsB (oC f c) + 1)
def sR (c : CIn) : ℤ := -(2:ℤ) ^ bitsB (oC f c) +
  bitSum (restC c) (iR f c * (bitsB (oC f c) + 1)) (kkR f c)
noncomputable def DC (c : CIn) : ℕ := (detL (MLC f c)).natAbs
def iC (c : CIn) : ℕ := (restC c).length / (LWC f c).length
def kkC (c : CIn) : ℕ := (restC c).length % (LWC f c).length
def PkC (c : CIn) : ℕ := 2 ^ ((LWC f c).take (kkC f c + 1)).length
def sC (c : CIn) : ℤ := -((2 ^ (LWC f c).tail.length : ℕ) : ℤ) +
  bitSumL (LWC f c) (restC c) (iC f c * (LWC f c).length) (kkC f c)
noncomputable def wBaseC (c : CIn) : List Sym :=
  encParamsL ((IC c).map (fun _ => (1:Sym))) ((IC c).map (fun _ => (1:Sym))) (psC c)
    ((true :: c.val.2).map (fun _ => (1:Sym))) (DC f c) (HLbase (IC c) (MLC f c) (DC f c))
    (tLq (IC c) (tLC f c))
noncomputable def wBitC (c : CIn) : List Sym :=
  encParamsL ((IC c).map (fun _ => (1:Sym))) ((IC c).map (fun _ => (1:Sym))) (psC c)
    (((true :: c.val.2).take (jC c + 1)).map (fun _ => (1:Sym))) (PkC f c * DC f c)
    (HLbit (IC c) (MLC f c) (iC f c) (PkC f c) (PkC f c * DC f c))
    (tLbit (IC c) (MLC f c) (tLC f c) (iC f c) (sC f c))
theorem DC_eq (c : CIn) : DC f c = (M0R f c).det.natAbs := by
  unfold DC M0R; rw [MLC_eq, detL_eq]
theorem iC_eq (c : CIn) : iC f c = iR f c := by unfold iC iR; rw [LWC_len]
theorem kkC_eq (c : CIn) : kkC f c = kkR f c := by unfold kkC kkR; rw [LWC_len]
theorem PkC_eq (c : CIn) : PkC f c = 2 ^ (kkR f c + 1) := by
  unfold PkC
  rw [kkC_eq, List.length_take, LWC_len, min_eq_left]
  have := Nat.mod_lt (restC c).length (show 0 < bitsB (oC f c) + 1 by omega)
  unfold kkR; omega
theorem sC_eq (c : CIn) : sC f c = sR f c := by
  unfold sC sR
  have hl : kkR f c ≤ (LWC f c).length := by
    rw [LWC_len]; have := Nat.mod_lt (restC c).length (show 0 < bitsB (oC f c) + 1 by omega)
    unfold kkR; omega
  have ht : (LWC f c).tail.length = bitsB (oC f c) := by
    unfold LWC; rw [List.tail_cons, LBC_len]
  rw [iC_eq, kkC_eq, bitSumL_eq _ _ _ _ (by rw [← kkC_eq]; exact kkC_eq f c ▸ hl), ht, LWC_len]
  push_cast; rfl
theorem map_one_IC (c : CIn) : (IC c).map (fun _ => (1:Sym)) = List.replicate c.val.1.n 1 := by
  rw [IC_eq, List.map_const', List.length_range]
theorem wBase_eq (c : CIn) :
    wBaseC f c = encParams (baseQuery (M0R f c) (t'R f c) (c.val.2.length + 1)) := by
  rw [encParams_base]
  unfold wBaseC
  rw [map_one_IC, psC_eq, DC_eq, List.map_const', List.length_cons, IC_eq, MLC_eq, tLC_eq]
  rfl
theorem wBit_eq (c : CIn) :
    wBitC f c = encParams (bitQueryN (M0R f c) (t'R f c) (jC c + 1) (iR f c) (kkR f c + 1) (sR f c)) := by
  rw [encParams_bit]
  unfold wBitC
  have hj : jC c ≤ c.val.2.length := by unfold jC; exact List.findIdx_le_length
  rw [map_one_IC, psC_eq, DC_eq, List.map_const', List.length_take, List.length_cons,
    min_eq_left (by omega), IC_eq, MLC_eq, tLC_eq, iC_eq, PkC_eq, sC_eq]
  rfl
end
theorem histC_len_poly : Poly (fun c : CIn => c.val.2.length) := comp1 Poly.list_length histC_poly
theorem jC_poly : Poly jC := by
  unfold jC
  have h := histC_poly
  have := Poly.list_findIdx (f := fun (_ : CIn) (b : Bool) => b) (Poly.snd) h
  exact this
theorem restC_poly : Poly restC := by
  unfold restC
  have h := histC_poly; have h2 := jC_poly
  fun_prop
theorem encParamsL_comp {u1 u2 u4 : CIn → List Sym} {ps : CIn → List (List Sym)} {D : CIn → ℕ}
    {HL : CIn → List (List ℚ)} {tL : CIn → List ℚ} (h1 : Poly u1) (h2 : Poly u2) (h3 : Poly ps)
    (h4 : Poly u4) (h5 : Poly D) (h6 : Poly HL) (h7 : Poly tL) :
    Poly (fun c => encParamsL (u1 c) (u2 c) (ps c) (u4 c) (D c) (HL c) (tL c)) := by
  have := Poly.comp encParamsL_poly (Poly.pair (Poly.pair (Poly.pair h1 h2) h3)
    (Poly.pair (Poly.pair h4 h5) (Poly.pair h6 h7)))
  simpa only using this
section
variable (f : RoundInput → RoundData) (hf : PolyTime encRoundInput encRoundData f)
include hf
theorem DC_poly : Poly (DC f) := by
  unfold DC; have := MLC_poly f hf; fun_prop
theorem iC_poly : Poly (iC f) := by
  unfold iC; have := restC_poly; have := LWC_poly f hf; fun_prop
theorem kkC_poly : Poly (kkC f) := by
  unfold kkC; have := restC_poly; have := LWC_poly f hf; fun_prop
theorem PkC_poly : Poly (PkC f) := by
  unfold PkC; have := LWC_poly f hf; have := kkC_poly f hf
  exact poly_pow_length (take_poly (LWC_poly f hf) (by fun_prop))
theorem sC_poly : Poly (sC f) := by
  unfold sC
  have h1 := LWC_poly f hf; have h2 := restC_poly; have h3 := iC_poly f hf; have h4 := kkC_poly f hf
  have hb : Poly (fun c : CIn => bitSumL (LWC f c) (restC c) (iC f c * (LWC f c).length) (kkC f c)) := by
    have := Poly.comp bitSumL_poly (Poly.pair (Poly.pair (Poly.pair h1 h2)
      (g := fun c => iC f c * (LWC f c).length) (by fun_prop)) h4)
    simpa only using this
  have hp : Poly (fun c : CIn => (2 ^ (LWC f c).tail.length : ℕ)) := poly_pow_length (by fun_prop)
  exact poly_int_add (poly_int_neg (poly_int_ofNat hp)) hb
theorem wBaseC_poly : Poly (wBaseC f) := by
  unfold wBaseC
  have hI := IC_poly; have hM := MLC_poly f hf; have hD := DC_poly f hf; have ht := tLC_poly f hf
  have hh := histC_poly
  apply encParamsL_comp
  · exact poly_sym_const_map 1 hI
  · exact poly_sym_const_map 1 hI
  · exact psC_poly
  · exact poly_sym_const_map 1 (by fun_prop)
  · exact hD
  · have := Poly.comp HLbase_poly (Poly.pair (Poly.pair hI hM) hD); simpa only using this
  · have := Poly.comp tLq_poly (Poly.pair hI ht); simpa only using this
theorem wBitC_poly : Poly (wBitC f) := by
  unfold wBitC
  have hI := IC_poly; have hM := MLC_poly f hf; have hD := DC_poly f hf; have ht := tLC_poly f hf
  have hh := histC_poly; have hj := jC_poly; have hi := iC_poly f hf; have hP := PkC_poly f hf
  have hs := sC_poly f hf
  apply encParamsL_comp
  · exact poly_sym_const_map 1 hI
  · exact poly_sym_const_map 1 hI
  · exact psC_poly
  · exact poly_sym_const_map 1 (by fun_prop)
  · fun_prop
  · have := Poly.comp HLbit_poly (Poly.pair (Poly.pair (Poly.pair hI hM) hi)
      (Poly.pair hP (g := fun c => PkC f c * DC f c) (by fun_prop)))
    simpa only using this
  · have := Poly.comp tLbit_poly (Poly.pair (Poly.pair (Poly.pair hI hM) ht) (Poly.pair hi hs))
    simpa only using this
end
theorem formula_poly : Poly (fun w : Coded encParams => encFormula (latticeFormula w.val)) :=
  Poly.comp (f := fun y : Coded encFormula => encFormula y.val)
    (g := fun w : Coded encParams => (⟨latticeFormula w.val⟩ : Coded encFormula))
    (coded_val_poly encFormula) (poly_of_polyTime latticeFormula_polyTime)
theorem formula_of {g : CIn → Params} {w : CIn → List Sym} (hw : Poly w)
    (he : ∀ c, w c = encParams (g c)) : Poly (fun c => encFormula (latticeFormula (g c))) := by
  have h1 : Poly (fun c => (⟨g c⟩ : Coded encParams)) := by
    apply coded_mk_poly
    have : (fun c => encParams (g c)) = w := by funext c; rw [he]
    rw [this]; exact hw
  exact Poly.comp (f := fun y : Coded encParams => encFormula (latticeFormula y.val))
    (g := fun c => (⟨g c⟩ : Coded encParams)) formula_poly h1
section
variable (f : RoundInput → RoundData) (hf : PolyTime encRoundInput encRoundData f)
include hf
theorem Fbase_poly : Poly (fun c : CIn =>
    encFormula (latticeFormula (baseQuery (M0R f c) (t'R f c) (c.val.2.length + 1)))) :=
  formula_of (wBaseC_poly f hf) (wBase_eq f)
theorem Fbit_poly : Poly (fun c : CIn =>
    encFormula (latticeFormula (bitQueryN (M0R f c) (t'R f c) (jC c + 1) (iR f c) (kkR f c + 1) (sR f c)))) :=
  formula_of (wBitC_poly f hf) (wBit_eq f)
end
end ChvatalOneHard398.SAT.Dec.P
namespace ChvatalOneHard398.SAT.Dec.P
open ChvatalOneHard398.SAT OnlineCRS.Combine ChvatalOneHard398.SAT.Codec ChvatalOneHard398.SAT.Bridge
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
section
variable (f : RoundInput → RoundData)
def B'R (c : CIn) : Matrix (Fin c.val.1.n) (Fin c.val.1.n) ℚ := rszM c.val.1.n (oC f c).basis
def v0R (c : CIn) : Fin c.val.1.n → ℚ := rszV c.val.1.n (oC f c).v0
def E0C (c : CIn) : List Sym :=
  encOutput (outVecL (IC c) (BLC f c) (vLC f c) ((IC c).map (fun _ => (0:ℤ))))
def EfinC (c : CIn) : List Sym :=
  encOutput (outVecL (IC c) (BLC f c) (vLC f c) (yfinL (IC c) (LWC f c) (restC c)))
theorem E0C_eq (c : CIn) : E0C f c = encOutput (outVec (B'R f c) (v0R f c) 0) := by
  unfold E0C B'R v0R
  rw [IC_eq, BLC_eq, vLC_eq, range_map_eq_ofFn (fun _ => (0:ℤ)) (0 : Fin c.val.1.n → ℤ) (fun _ => rfl),
    outVecL_eq]
theorem EfinC_eq (c : CIn) : EfinC f c = encOutput (outVec (B'R f c) (v0R f c)
    (fun r => -(2:ℤ) ^ bitsB (oC f c) + bitSum (restC c) (r.1 * (bitsB (oC f c) + 1)) (bitsB (oC f c) + 1))) := by
  unfold EfinC B'R v0R
  rw [IC_eq, BLC_eq, vLC_eq, yfinL_eq _ (bitsB (oC f c)) _ _ (LWC_len f c), outVecL_eq]
noncomputable def coreEnc (c : CIn) : List Sym :=
  if decide (DC f c < 2) then 1 :: E0C f c
  else if decide (jC c = c.val.2.length) then
    (if decide (c.val.2.length < HC c) then
      0 :: encFormula (latticeFormula (baseQuery (M0R f c) (t'R f c) (c.val.2.length + 1)))
    else 1 :: E0C f c)
  else if decide (jC c < HC c) then
    (if decide ((restC c).length < (IC c).length * (LWC f c).length) then
      0 :: encFormula (latticeFormula (bitQueryN (M0R f c) (t'R f c) (jC c + 1) (iR f c) (kkR f c + 1) (sR f c)))
    else 1 :: EfinC f c)
  else 1 :: E0C f c
theorem core_enc (c : CIn) :
    encStepOut encFormula encOutput (coreLarge (B'R f c) (v0R f c) (M0R f c) (t'R f c)
      (hmax c.val.1.n) (bitsB (oC f c)) c.val.2) = coreEnc f c := by
  have hI : (IC c).length = c.val.1.n := by rw [IC_eq, List.length_range]
  have hW : (LWC f c).length = bitsB (oC f c) + 1 := LWC_len f c
  unfold coreEnc
  rw [DC_eq, HC_eq, hI, hW, E0C_eq, EfinC_eq]
  unfold coreLarge
  by_cases h1 : (M0R f c).det.natAbs < 2
  · simp only [h1, decide_true, if_true, encStepOut]
  simp only [h1, decide_false, if_false, Bool.false_eq_true]
  by_cases h2 : c.val.2.findIdx id = c.val.2.length
  · have h2' : jC c = c.val.2.length := h2
    simp only [h2, h2', decide_true, if_true]
    by_cases h3 : c.val.2.length < hmax c.val.1.n
    · simp only [h3, decide_true, if_true, encStepOut]
    · simp only [h3, decide_false, if_false, Bool.false_eq_true, encStepOut]
  have h2' : ¬ jC c = c.val.2.length := h2
  simp only [h2, h2', decide_false, if_false, Bool.false_eq_true]
  by_cases h3 : c.val.2.findIdx id < hmax c.val.1.n
  · have h3' : jC c < hmax c.val.1.n := h3
    simp only [h3, h3', decide_true, if_true]
    by_cases h4 : (c.val.2.drop (c.val.2.findIdx id + 1)).length < c.val.1.n * (bitsB (oC f c) + 1)
    · have h4' : (restC c).length < c.val.1.n * (bitsB (oC f c) + 1) := h4
      rw [dif_pos h4]
      simp only [h4', decide_true, if_true, encStepOut]
      rw [bitQuery_eq]
      rfl
    · have h4' : ¬ (restC c).length < c.val.1.n * (bitsB (oC f c) + 1) := h4
      rw [dif_neg h4]
      simp only [h4', decide_false, if_false, Bool.false_eq_true, encStepOut]
      rfl
  · have h3' : ¬ jC c < hmax c.val.1.n := h3
    simp only [h3, h3', decide_false, if_false, Bool.false_eq_true, encStepOut]
end
theorem encOutput_poly : Poly encOutput := encList_poly encRat_poly
section
variable (f : RoundInput → RoundData) (hf : PolyTime encRoundInput encRoundData f)
include hf
theorem E0C_poly : Poly (E0C f) := by
  unfold E0C
  have h := Poly.comp outVecL_poly (Poly.pair (Poly.pair IC_poly (BLC_poly f hf))
    (Poly.pair (vLC_poly f hf) (g := fun c => (IC c).map (fun _ => (0:ℤ))) (by have := IC_poly; fun_prop)))
  exact comp1 encOutput_poly (by simpa only using h)
theorem EfinC_poly : Poly (EfinC f) := by
  unfold EfinC
  have hy : Poly (fun c : CIn => yfinL (IC c) (LWC f c) (restC c)) := by
    have := Poly.comp yfinL_poly (Poly.pair IC_poly (Poly.pair (LWC_poly f hf) restC_poly))
    simpa only using this
  have h := Poly.comp outVecL_poly (Poly.pair (Poly.pair IC_poly (BLC_poly f hf))
    (Poly.pair (vLC_poly f hf) hy))
  exact comp1 encOutput_poly (by simpa only using h)
theorem coreEnc_poly : Poly (coreEnc f) := by
  unfold coreEnc
  have h0 := E0C_poly f hf; have h1 := EfinC_poly f hf
  have hb := Fbase_poly f hf; have hbt := Fbit_poly f hf
  have hD := DC_poly f hf; have hj := jC_poly; have hH := HC_poly; have hl := histC_len_poly
  have hr := restC_poly; have hI := IC_poly; have hW := LWC_poly f hf
  have c1 : Poly (fun c : CIn => (1:Sym) :: E0C f c) := cons_poly (Automatic.Poly.const _) h0
  have c2 : Poly (fun c : CIn => (1:Sym) :: EfinC f c) := cons_poly (Automatic.Poly.const _) h1
  have c3 := cons_poly (f := fun _ : CIn => (0:Sym)) (Automatic.Poly.const _) hb
  have c4 := cons_poly (f := fun _ : CIn => (0:Sym)) (Automatic.Poly.const _) hbt
  have d1 : Poly (fun c : CIn => decide (DC f c < 2)) := by fun_prop
  have d2 : Poly (fun c : CIn => decide (jC c = c.val.2.length)) := by fun_prop
  have d3 : Poly (fun c : CIn => decide (c.val.2.length < HC c)) := by fun_prop
  have d4 : Poly (fun c : CIn => decide (jC c < HC c)) := by fun_prop
  have d5 : Poly (fun c : CIn => decide ((restC c).length < (IC c).length * (LWC f c).length)) := by fun_prop
  exact Poly.ite d1 c1 (Poly.ite d2 (Poly.ite d3 c3 c1) (Poly.ite d4 (Poly.ite d5 c4 c2) c1))
end
end ChvatalOneHard398.SAT.Dec.P
namespace ChvatalOneHard398.SAT.Dec.P
open ChvatalOneHard398.SAT OnlineCRS.Combine ChvatalOneHard398.SAT.Codec ChvatalOneHard398.SAT.Bridge
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open scoped BigOperators
noncomputable def wL (I : List ℕ) (ML : List (List ℤ)) (tL e : List ℤ) : List ℤ :=
  I.map (fun r => (I.map (fun j => adjL ML r j * (tL[j]?.getD 0 - e[j]?.getD 0))).sum)
noncomputable def candL (I : List ℕ) (BL : List (List ℚ)) (vL : List ℚ) (ML : List (List ℤ))
    (tL : List ℤ) (tq : List ℚ) (e : List ℤ) : Bool × (List ℤ × ℚ) :=
  ((( wL I ML tL e).filter (fun w => decide (w % ((detL ML).natAbs : ℤ) ≠ 0))).isEmpty,
   ((wL I ML tL e).map (fun (w : ℤ) => ((w : ℚ) / (detL ML : ℚ)).num),
    (I.map (fun r => (vL[r]?.getD 0 + (I.map (fun j => (BL[r]?.getD [])[j]?.getD 0 *
      ((((wL I ML tL e).map (fun (w : ℤ) => ((w : ℚ) / (detL ML : ℚ)).num))[j]?.getD 0 : ℤ) : ℚ))).sum -
        tq[r]?.getD 0) * (vL[r]?.getD 0 + (I.map (fun j => (BL[r]?.getD [])[j]?.getD 0 *
      ((((wL I ML tL e).map (fun (w : ℤ) => ((w : ℚ) / (detL ML : ℚ)).num))[j]?.getD 0 : ℤ) : ℚ))).sum -
        tq[r]?.getD 0))).sum))
def chooseStep (b a : Bool × (List ℤ × ℚ)) : Bool × (List ℤ × ℚ) :=
  if (!b.1 || decide (a.2.2 < b.2.2)) then a else b
noncomputable def smallL (I : List ℕ) (BL : List (List ℚ)) (vL : List ℚ) (ML : List (List ℤ))
    (tL : List ℤ) (tq : List ℚ) (es : List (List ℤ)) : List ℚ :=
  if (((es.map (candL I BL vL ML tL tq)).filter (fun a => a.1)).foldl chooseStep (false, ([], 0))).1 then
    outVecL I BL vL (((es.map (candL I BL vL ML tL tq)).filter (fun a => a.1)).foldl chooseStep (false, ([], 0))).2.1
  else outVecL I BL vL (I.map (fun _ => 0))
section
variable {n : ℕ} (B' : Matrix (Fin n) (Fin n) ℚ) (v0 : Fin n → ℚ) (M0 : Matrix (Fin n) (Fin n) ℤ)
  (t' : Fin n → ℤ) (t : Fin n → ℚ)
theorem wL_eq (e : List ℤ) : wL (List.range n) (intRows M0) (List.ofFn t') e =
    List.ofFn (Matrix.mulVec M0.adjugate (fun r => t' r - e.getD r.1 0)) := by
  unfold wL
  apply range_map_eq_ofFn; intro r
  rw [range_map_eq_ofFn _ (fun j => M0.adjugate r j * (t' j - e.getD j.1 0)), List.sum_ofFn]
  · rfl
  · intro j; rw [adjL_eq, ofFn_getD, dif_pos j.2, List.getD_eq_getElem?_getD]
theorem div_num (w d : ℤ) (h : d ∣ w) : (((w : ℚ) / (d : ℚ)).num) = w / d := by
  rcases eq_or_ne d 0 with rfl | hd
  · simp
  · rw [← Int.cast_div h (by exact_mod_cast hd), Rat.num_intCast]
theorem candL_spec (e : List ℤ) :
    (candOf B' v0 M0 t' t e = none ∧
      (candL (List.range n) (rowsL B') (List.ofFn v0) (intRows M0) (List.ofFn t') (List.ofFn t) e).1 = false) ∨
    (∃ y d, candOf B' v0 M0 t' t e = some (y, d) ∧
      candL (List.range n) (rowsL B') (List.ofFn v0) (intRows M0) (List.ofFn t') (List.ofFn t) e =
        (true, (List.ofFn y, d))) := by
  have hdet := detL_eq M0
  have hw := wL_eq M0 t' e
  unfold candOf
  dsimp only
  set w := Matrix.mulVec M0.adjugate (fun r => t' r - e.getD r.1 0) with hwdef
  have hok : (((wL (List.range n) (intRows M0) (List.ofFn t') e).filter
      (fun w => decide (w % ((detL (intRows M0)).natAbs : ℤ) ≠ 0))).isEmpty = true) ↔ ∀ r, M0.det ∣ w r := by
    rw [hw, hdet, List.isEmpty_iff, List.filter_eq_nil_iff]
    simp only [List.mem_ofFn, decide_eq_true_eq, not_not, forall_exists_index, forall_apply_eq_imp_iff]
    constructor
    · intro h r
      have := h r
      rw [← Int.natAbs_dvd, Int.dvd_iff_emod_eq_zero]; exact this
    · intro h r
      have := h r
      rw [← Int.natAbs_dvd, Int.dvd_iff_emod_eq_zero] at this; exact this
  by_cases hall : ∀ r, M0.det ∣ w r
  · right
    refine ⟨fun r => w r / M0.det, _, by rw [if_pos hall], ?_⟩
    have hy : (wL (List.range n) (intRows M0) (List.ofFn t') e).map
        (fun (w : ℤ) => ((w : ℚ) / (detL (intRows M0) : ℚ)).num) = List.ofFn (fun r => w r / M0.det) := by
      rw [hw, hdet, List.map_ofFn]
      congr 1; funext r; exact div_num _ _ (hall r)
    have hinner : ∀ r : Fin n, (List.range n).map (fun j => ((rowsL B')[r.1]?.getD [])[j]?.getD 0 *
        (((List.ofFn (fun r => w r / M0.det))[j]?.getD 0 : ℤ) : ℚ)) =
        List.ofFn (fun j => B' r j * ((w j / M0.det : ℤ) : ℚ)) := by
      intro r
      apply range_map_eq_ofFn
      intro j
      unfold rowsL
      simp [ofFn_getD, j.2, r.2]
    unfold candL
    rw [hy, (hok.2 hall)]
    congr 2
    rw [range_map_eq_ofFn _ (fun r => (v0 r + ∑ j, B' r j * ((w j / M0.det : ℤ) : ℚ) - t r) ^ 2),
      List.sum_ofFn]
    intro r
    rw [pow_two, hinner r, List.sum_ofFn]
    simp only [ofFn_getD, r.2, dite_true]
  · left
    refine ⟨by rw [if_neg hall], ?_⟩
    unfold candL
    simp only
    by_contra hc
    exact hall (hok.1 (by simpa using hc))
inductive Rel : Option ((Fin n → ℤ) × ℚ) → Bool × (List ℤ × ℚ) → Prop
  | none (s : List ℤ × ℚ) : Rel none (false, s)
  | some (y : Fin n → ℤ) (d : ℚ) : Rel (some (y, d)) (true, (List.ofFn y, d))
theorem fold_rel (es : List (List ℤ)) : ∀ (s : Option ((Fin n → ℤ) × ℚ)) (s' : Bool × (List ℤ × ℚ)),
    Rel s s' → Rel ((es.filterMap (candOf B' v0 M0 t' t)).foldl pickMin s)
      (((es.map (candL (List.range n) (rowsL B') (List.ofFn v0) (intRows M0) (List.ofFn t')
        (List.ofFn t))).filter (fun a => a.1)).foldl chooseStep s') := by
  induction es with
  | nil => intro s s' h; simpa using h
  | cons e es ih =>
    intro s s' hrel
    rcases candL_spec B' v0 M0 t' t e with ⟨h1, h2⟩ | ⟨y, d, h1, h2⟩
    · rw [List.filterMap_cons_none h1, List.map_cons, List.filter_cons_of_neg (by simp [h2])]
      exact ih s s' hrel
    · rw [List.filterMap_cons_some h1, List.map_cons, List.filter_cons_of_pos (by simp [h2]),
        List.foldl_cons, List.foldl_cons, h2]
      apply ih
      cases hrel with
      | none s0 => simp only [pickMin, chooseStep, Bool.not_false, Bool.true_or, if_true]; exact Rel.some y d
      | some y0 d0 =>
        simp only [pickMin, chooseStep, Bool.not_true, Bool.false_or, decide_eq_true_eq]
        split_ifs
        · exact Rel.some y d
        · exact Rel.some y0 d0
theorem smallL_eq (es : List (List ℤ)) :
    smallL (List.range n) (rowsL B') (List.ofFn v0) (intRows M0) (List.ofFn t') (List.ofFn t) es =
      match (es.filterMap (candOf B' v0 M0 t' t)).foldl pickMin none with
      | none => outVec B' v0 0
      | some b => outVec B' v0 b.1 := by
  have h := fold_rel B' v0 M0 t' t es none (false, ([], 0)) (Rel.none _)
  unfold smallL
  revert h
  generalize (es.filterMap (candOf B' v0 M0 t' t)).foldl pickMin none = S
  generalize ((es.map (candL (List.range n) (rowsL B') (List.ofFn v0) (intRows M0) (List.ofFn t')
        (List.ofFn t))).filter (fun a => a.1)).foldl chooseStep (false, ([], 0)) = S'
  intro h
  cases h with
  | none s =>
    simp only [Bool.false_eq_true, if_false]
    rw [range_map_eq_ofFn (fun _ => (0:ℤ)) (0 : Fin n → ℤ) (fun _ => rfl), outVecL_eq]
  | some y d =>
    simp only [if_true]
    rw [outVecL_eq]
end
end ChvatalOneHard398.SAT.Dec.P
namespace ChvatalOneHard398.SAT.Dec.P
open ChvatalOneHard398.SAT OnlineCRS.Combine ChvatalOneHard398.SAT.Codec ChvatalOneHard398.SAT.Bridge
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
variable {α : Type} [Coding α]
theorem wL_poly : Poly (fun x : ((List ℕ × List (List ℤ)) × List ℤ) × List ℤ =>
    wL x.1.1.1 x.1.1.2 x.1.2 x.2) := by
  unfold wL; fun_prop
@[fun_prop] theorem poly_wL {I : α → List ℕ} {ML : α → List (List ℤ)} {tL e : α → List ℤ}
    (hI : Poly I) (hM : Poly ML) (ht : Poly tL) (he : Poly e) :
    Poly (fun x => wL (I x) (ML x) (tL x) (e x)) := by
  have := Poly.comp wL_poly (Poly.pair (Poly.pair (Poly.pair hI hM) ht) he)
  simpa only using this
abbrev T7 := ((List ℕ × List (List ℚ)) × (List ℚ × List (List ℤ))) × ((List ℤ × List ℚ) × List (List ℤ))
noncomputable def okF (ML : List (List ℤ)) (ws : List ℤ) : Bool :=
  (ws.filter (fun w => decide (w % ((detL ML).natAbs : ℤ) ≠ 0))).isEmpty
noncomputable def yF (ML : List (List ℤ)) (ws : List ℤ) : List ℤ :=
  ws.map (fun (w : ℤ) => ((w : ℚ) / (detL ML : ℚ)).num)
def innerF (I : List ℕ) (row : List ℚ) (yl : List ℤ) : ℚ :=
  (I.map (fun j => row[j]?.getD 0 * ((yl[j]?.getD 0 : ℤ) : ℚ))).sum
def gF (I : List ℕ) (BL : List (List ℚ)) (vL tq : List ℚ) (yl : List ℤ) (r : ℕ) : ℚ :=
  vL[r]?.getD 0 + innerF I (BL[r]?.getD []) yl - tq[r]?.getD 0
def dF (I : List ℕ) (BL : List (List ℚ)) (vL tq : List ℚ) (yl : List ℤ) : ℚ :=
  (I.map (fun r => gF I BL vL tq yl r * gF I BL vL tq yl r)).sum
theorem candL_eq (I : List ℕ) (BL : List (List ℚ)) (vL : List ℚ) (ML : List (List ℤ))
    (tL : List ℤ) (tq : List ℚ) (e : List ℤ) :
    candL I BL vL ML tL tq e = (okF ML (wL I ML tL e), (yF ML (wL I ML tL e),
      dF I BL vL tq (yF ML (wL I ML tL e)))) := rfl
theorem okF_poly : Poly (fun x : List (List ℤ) × List ℤ => okF x.1 x.2) := by
  have he : (fun x : List (List ℤ) × List ℤ => okF x.1 x.2) =
      fun x => (x.2.filter (fun w => !decide (w % (((detL x.1).natAbs : ℕ) : ℤ) = 0))).isEmpty := by
    funext x; unfold okF; congr 2; funext w; simp
  rw [he]
  have hD : Poly (fun x : List (List ℤ) × List ℤ => (detL x.1).natAbs) := by fun_prop
  have hp : Poly (fun p : (List (List ℤ) × List ℤ) × ℤ => !decide (p.2 % (((detL p.1.1).natAbs : ℕ) : ℤ) = 0)) := by
    have h1 : Poly (fun p : (List (List ℤ) × List ℤ) × ℤ => p.2 % (((detL p.1.1).natAbs : ℕ) : ℤ)) :=
      poly_int_emod (by fun_prop) (by fun_prop)
    exact poly_bnot (poly_int_eq h1 (Automatic.Poly.const 0))
  exact comp1 Poly.list_empty (Poly.list_filter (f := fun (x : List (List ℤ) × List ℤ) (w : ℤ) =>
    !decide (w % (((detL x.1).natAbs : ℕ) : ℤ) = 0)) hp Poly.snd)
theorem yF_poly : Poly (fun x : List (List ℤ) × List ℤ => yF x.1 x.2) := by
  unfold yF; fun_prop
theorem innerF_poly : Poly (fun x : (List ℕ × List ℚ) × List ℤ => innerF x.1.1 x.1.2 x.2) := by
  unfold innerF; fun_prop
theorem gF_poly : Poly (fun x : ((List ℕ × List (List ℚ)) × (List ℚ × List ℚ)) × (List ℤ × ℕ) =>
    gF x.1.1.1 x.1.1.2 x.1.2.1 x.1.2.2 x.2.1 x.2.2) := by
  unfold gF
  have h := innerF_poly
  have h2 : Poly (fun x : ((List ℕ × List (List ℚ)) × (List ℚ × List ℚ)) × (List ℤ × ℕ) =>
      innerF x.1.1.1 (x.1.1.2[x.2.2]?.getD []) x.2.1) := by
    have := Poly.comp h (Poly.pair (Poly.pair (f := fun x : ((List ℕ × List (List ℚ)) × (List ℚ × List ℚ)) × (List ℤ × ℕ) => x.1.1.1)
      (by fun_prop) (g := fun x => x.1.1.2[x.2.2]?.getD []) (by fun_prop)) (g := fun x => x.2.1) (by fun_prop))
    simpa only using this
  fun_prop
theorem dF_poly : Poly (fun x : ((List ℕ × List (List ℚ)) × (List ℚ × List ℚ)) × List ℤ =>
    dF x.1.1.1 x.1.1.2 x.1.2.1 x.1.2.2 x.2) := by
  unfold dF
  have h := gF_poly
  have h2 : Poly (fun p : (((List ℕ × List (List ℚ)) × (List ℚ × List ℚ)) × List ℤ) × ℕ =>
      gF p.1.1.1.1 p.1.1.1.2 p.1.1.2.1 p.1.1.2.2 p.1.2 p.2) := by
    have := Poly.comp h (Poly.pair (f := fun p : (((List ℕ × List (List ℚ)) × (List ℚ × List ℚ)) × List ℤ) × ℕ => p.1.1)
      (by fun_prop) (g := fun p => (p.1.2, p.2)) (by fun_prop))
    simpa only using this
  have h3 : Poly (fun p : (((List ℕ × List (List ℚ)) × (List ℚ × List ℚ)) × List ℤ) × ℕ =>
      gF p.1.1.1.1 p.1.1.1.2 p.1.1.2.1 p.1.1.2.2 p.1.2 p.2 * gF p.1.1.1.1 p.1.1.1.2 p.1.1.2.1 p.1.1.2.2 p.1.2 p.2) :=
    poly_rat_mul' h2 h2
  have h4 := Poly.list_map (f := fun (x : ((List ℕ × List (List ℚ)) × (List ℚ × List ℚ)) × List ℤ) (r : ℕ) =>
      gF x.1.1.1 x.1.1.2 x.1.2.1 x.1.2.2 x.2 r * gF x.1.1.1 x.1.1.2 x.1.2.1 x.1.2.2 x.2 r)
    (as := fun x => x.1.1.1) h3 (by fun_prop)
  exact poly_rat_list_sum h4
theorem candL_poly : Poly (fun x : T7 × List ℤ =>
    candL x.1.1.1.1 x.1.1.1.2 x.1.1.2.1 x.1.1.2.2 x.1.2.1.1 x.1.2.1.2 x.2) := by
  simp only [candL_eq]
  have hw : Poly (fun x : T7 × List ℤ => wL x.1.1.1.1 x.1.1.2.2 x.1.2.1.1 x.2) := by fun_prop
  have hM : Poly (fun x : T7 × List ℤ => x.1.1.2.2) := by fun_prop
  have hy : Poly (fun x : T7 × List ℤ => yF x.1.1.2.2 (wL x.1.1.1.1 x.1.1.2.2 x.1.2.1.1 x.2)) :=
    comp2 (f := yF) yF_poly hM hw
  have ho : Poly (fun x : T7 × List ℤ => okF x.1.1.2.2 (wL x.1.1.1.1 x.1.1.2.2 x.1.2.1.1 x.2)) :=
    comp2 (f := okF) okF_poly hM hw
  have hd : Poly (fun x : T7 × List ℤ => dF x.1.1.1.1 x.1.1.1.2 x.1.1.2.1 x.1.2.1.2
      (yF x.1.1.2.2 (wL x.1.1.1.1 x.1.1.2.2 x.1.2.1.1 x.2))) := by
    have := Poly.comp dF_poly (Poly.pair (Poly.pair (Poly.pair
      (f := fun x : T7 × List ℤ => x.1.1.1.1) (by fun_prop) (g := fun x => x.1.1.1.2) (by fun_prop))
      (Poly.pair (f := fun x : T7 × List ℤ => x.1.1.2.1) (by fun_prop) (g := fun x => x.1.2.1.2) (by fun_prop))) hy)
    simpa only using this
  exact Poly.pair ho (Poly.pair hy hd)
theorem chooseP_poly : Poly (fun x : (Bool × (List ℤ × ℚ)) × (Bool × (List ℤ × ℚ)) =>
    (!x.1.1 || decide (x.2.2.2 < x.1.2.2))) := by
  fun_prop
theorem foldChoose_poly : Poly (fun x : List (Bool × (List ℤ × ℚ)) × (Bool × (List ℤ × ℚ)) =>
    x.1.foldl chooseStep x.2) :=
  Poly.of_program (PolyProgram.listChoose chooseP_poly.program default)
theorem smallL_poly : Poly (fun x : T7 =>
    smallL x.1.1.1 x.1.1.2 x.1.2.1 x.1.2.2 x.2.1.1 x.2.1.2 x.2.2) := by
  have hc : Poly (fun x : T7 => (x.2.2.map (candL x.1.1.1 x.1.1.2 x.1.2.1 x.1.2.2 x.2.1.1 x.2.1.2)).filter
      (fun a => a.1)) := by
    have h1 : Poly (fun x : T7 => x.2.2.map (candL x.1.1.1 x.1.1.2 x.1.2.1 x.1.2.2 x.2.1.1 x.2.1.2)) :=
      Poly.list_map (f := fun (x : T7) (e : List ℤ) => candL x.1.1.1 x.1.1.2 x.1.2.1 x.1.2.2 x.2.1.1 x.2.1.2 e)
        candL_poly (by fun_prop)
    exact Poly.list_filter (f := fun (_ : T7) (a : Bool × (List ℤ × ℚ)) => a.1) (by fun_prop) h1
  have hF : Poly (fun x : T7 => ((x.2.2.map (candL x.1.1.1 x.1.1.2 x.1.2.1 x.1.2.2 x.2.1.1 x.2.1.2)).filter
      (fun a => a.1)).foldl chooseStep (false, ([], 0))) := by
    have := Poly.comp foldChoose_poly (Poly.pair hc (Automatic.Poly.const (false, (([] : List ℤ), (0:ℚ)))))
    simpa only using this
  unfold smallL
  have ho := outVecL_poly
  have hb : Poly (fun x : T7 => (((x.2.2.map (candL x.1.1.1 x.1.1.2 x.1.2.1 x.1.2.2 x.2.1.1 x.2.1.2)).filter
      (fun a => a.1)).foldl chooseStep (false, ([], 0))).1) := by fun_prop
  have h1 : Poly (fun x : T7 => outVecL x.1.1.1 x.1.1.2 x.1.2.1
      (((x.2.2.map (candL x.1.1.1 x.1.1.2 x.1.2.1 x.1.2.2 x.2.1.1 x.2.1.2)).filter
      (fun a => a.1)).foldl chooseStep (false, ([], 0))).2.1) := by
    have := Poly.comp outVecL_poly (Poly.pair (Poly.pair (f := fun x : T7 => x.1.1.1) (by fun_prop)
      (g := fun x : T7 => x.1.1.2) (by fun_prop)) (Poly.pair (f := fun x : T7 => x.1.2.1) (by fun_prop)
      (g := fun x : T7 => (((x.2.2.map (candL x.1.1.1 x.1.1.2 x.1.2.1 x.1.2.2 x.2.1.1 x.2.1.2)).filter
      (fun a => a.1)).foldl chooseStep (false, ([], 0))).2.1) (by fun_prop)))
    simpa only using this
  have h2 : Poly (fun x : T7 => outVecL x.1.1.1 x.1.1.2 x.1.2.1 (x.1.1.1.map (fun _ => (0:ℤ)))) := by
    have := Poly.comp outVecL_poly (Poly.pair (Poly.pair (f := fun x : T7 => x.1.1.1) (by fun_prop)
      (g := fun x : T7 => x.1.1.2) (by fun_prop)) (Poly.pair (f := fun x : T7 => x.1.2.1) (by fun_prop)
      (g := fun x : T7 => x.1.1.1.map (fun _ => (0:ℤ))) (by fun_prop)))
    simpa only using this
  exact Poly.ite hb h1 h2
def boxT (N0 n : ℕ) : List (List ℤ) := ((List.range N0).map (fun m => boxList m (Ebox m)))[n]?.getD []
theorem boxT_eq (N0 n : ℕ) (h : n < N0) : boxT N0 n = boxList n (Ebox n) := by
  unfold boxT; simp [h]
section
variable (N0 : ℕ) (f : RoundInput → RoundData)
noncomputable def smallC (c : CIn) : List ℚ :=
  smallL (IC c) (BLC f c) (vLC f c) (MLC f c) (tLC f c) (List.ofFn c.val.1.target) (boxT N0 c.val.1.n)
theorem smallC_eq (c : CIn) (h : c.val.1.n < N0) :
    smallC N0 f c = smallOut (B'R f c) (v0R f c) (M0R f c) (t'R f c) c.val.1.target := by
  unfold smallC smallOut
  rw [IC_eq, BLC_eq, vLC_eq, MLC_eq, tLC_eq, boxT_eq _ _ h, smallL_eq]
  rfl
noncomputable def decEnc (c : CIn) : List Sym :=
  if decide (c.val.1.n < N0) then 1 :: encOutput (smallC N0 f c) else coreEnc f c
theorem decEnc_eq (c : CIn) : encStepOut encFormula encOutput (decNext N0 f c.val) = decEnc N0 f c := by
  unfold decEnc
  by_cases h : c.val.1.n < N0
  · simp only [h, decide_true, if_true]
    unfold decNext
    rw [if_pos h, smallC_eq N0 f c h]
    rfl
  · simp only [h, decide_false, Bool.false_eq_true, if_false]
    rw [← core_enc]
    unfold decNext
    rw [if_neg h]
    rfl
end
section
variable (N0 : ℕ) (f : RoundInput → RoundData) (hf : PolyTime encRoundInput encRoundData f)
include hf
theorem smallC_poly : Poly (smallC N0 f) := by
  unfold smallC
  have hb : Poly (fun c : CIn => boxT N0 c.val.1.n) := by
    unfold boxT; have := nC_poly; fun_prop
  have := Poly.comp smallL_poly (Poly.pair (Poly.pair (Poly.pair IC_poly (BLC_poly f hf))
    (Poly.pair (vLC_poly f hf) (MLC_poly f hf))) (Poly.pair (Poly.pair (tLC_poly f hf) tgtC_poly) hb))
  simpa only using this
theorem decEnc_poly : Poly (decEnc N0 f) := by
  unfold decEnc
  have h1 := smallC_poly N0 f hf
  have h2 := coreEnc_poly f hf
  have hn := nC_poly
  have h3 : Poly (fun c : CIn => (1:Sym) :: encOutput (smallC N0 f c)) :=
    cons_poly (Automatic.Poly.const _) (comp1 encOutput_poly h1)
  exact Poly.ite (by fun_prop) h3 h2
theorem decNext_polyTime_main :
    PolyTime (encStepIn encBDD) (encStepOut encFormula encOutput) (decNext N0 f) := by
  apply polyTime_of_poly
  apply coded_mk_poly
  have : (fun c : CIn => encStepOut encFormula encOutput (decNext N0 f c.val)) = decEnc N0 f := by
    funext c; exact decEnc_eq N0 f c
  rw [this]
  exact decEnc_poly N0 f hf
end
end ChvatalOneHard398.SAT.Dec.P
open ChvatalOneHard398.SAT
theorem solution (N0 : ℕ) (f : RoundInput → RoundData)
    (hf : PolyTime encRoundInput encRoundData f) :
    PolyTime (encStepIn encBDD) (encStepOut encFormula encOutput) (ChvatalOneHard398.SAT.Dec.decNext N0 f) :=
  ChvatalOneHard398.SAT.Dec.P.decNext_polyTime_main N0 f hf
