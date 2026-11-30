-- Prove2me | Definitions.hex_cd.hex_9b.Def_FourBlockIP350_NF_PParse
-- name    : FourBlockIP350_NF_PParse
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T16:41:12.681052+00:00
-- url     : https://prove2.me/theorems/cd9b1cfe-e468-5079-8e03-984186c00d9e
-- title:
--   Polynomial-time parser and encoders for generalized hmBcfold instances
-- statement:
--   A library of polynomial-time list programs and their correctness proofs for reading generalized $n$-fold instances and writing answers. It is part of the implementation of Theorem 2.8 (generalized $n$-fold optimization).
--
--   1. A parser that maps the binary encoding `encNFold Q` of an instance back to its raw list data `instData Q`. It reads the dimensions, the flattened blocks, $b$, $c$ and the box bounds, and runs in time polynomial in the length of the input word, even on malformed words.
--   2. The computation of the parameter $\kappa(K,\Delta)$, the bit length of the dynamic-programming table bound, from the input word.
--   3. Polynomial-time writers for the integer and integer-list encodings, shown equal to the platform encoders.
--
--   **Formalization Note** The library proves `parse_exists'`, `kf_exists'` and `encAnsL_poly'` in namespace `FourBlockIP350.NF`, with helpers in `FourBlockIP350.NF.PARSE`. Running time is certified in the `OAI.MetricKMedian.Binary.Automatic.Poly` calculus.
-- source:
--   Theorem 2.8 of 'A Fixed-Parameter Algorithm for 4-Block Integer Programming' (STOC 2027 #350), p. 5; Graver-best augmentation of Eisenbrand–Hunkenschröder–Klein (arXiv:1802.06289)

import Mathlib
import Definitions.hex_36.hex_e7.Def_FourBlockIP350_NF_Alg
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime
import Theorems.hex_83.hex_c1.Thm_FptBridge_poly_foldl_grow
namespace FourBlockIP350.NF.PARSE
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic FourBlockIP350.Main
@[fun_prop] theorem nat_div_poly : Poly (fun x : ℕ × ℕ => x.1 / x.2) := ⟨PolyProgram.natDiv⟩
@[fun_prop] theorem nat_gcd_poly : Poly (fun x : ℕ × ℕ => Nat.gcd x.1 x.2) := ⟨PolyProgram.natGcd⟩
@[fun_prop] theorem nat_bits_poly : Poly (fun x : ℕ => x.bits) := ⟨PolyProgram.natAsList⟩
theorem enc_nat_length (n : ℕ) : (enc n).length = n.size := by
  show n.bits.length = n.size
  exact Nat.size_eq_bits_len n
theorem size_mul_le (a b : ℕ) : (a * b).size ≤ a.size + b.size := by
  rw [Nat.size_le, pow_add]
  exact Nat.mul_lt_mul'' (Nat.lt_size_self a) (Nat.lt_size_self b)
theorem size_le_of_le {a b : ℕ} (h : a ≤ b) : a.size ≤ b.size := Nat.size_le_size h
theorem size_succ_le (b : ℕ) : (b + 1).size ≤ b.size + 1 := by
  rw [Nat.size_le, pow_succ]
  have := Nat.lt_size_self b
  omega
open QMCNumericRuntime in
def rd (xs : List Bool) : ℕ × List Bool :=
  (bitValue ((xs.drop (inputWidth xs + 1)).take (inputWidth xs)).reverse,
    xs.drop (inputWidth xs + 1 + inputWidth xs))
open QMCNumericRuntime in
@[fun_prop] theorem rd_poly : Poly rd := by
  unfold rd
  have hd : Poly (fun xs : List Bool => xs.drop (inputWidth xs + 1)) :=
    Poly.comp (f := fun x : List Bool × ℕ => x.1.drop x.2) parser_drop_poly
      (g := fun xs : List Bool => (xs, inputWidth xs + 1)) (by fun_prop)
  have ht : Poly (fun xs : List Bool =>
      (xs.drop (inputWidth xs + 1)).take (inputWidth xs)) :=
    Poly.comp parser_take_poly (Poly.pair hd inputWidth_poly)
  have hr : Poly (fun xs : List Bool =>
      ((xs.drop (inputWidth xs + 1)).take (inputWidth xs)).reverse) :=
    Poly.comp parser_reverse_poly ht
  exact Poly.pair (Poly.comp bitValue_poly hr)
    (Poly.comp (f := fun x : List Bool × ℕ => x.1.drop x.2) parser_drop_poly
      (g := fun xs : List Bool => (xs, inputWidth xs + 1 + inputWidth xs)) (by fun_prop))
open QMCNumericRuntime in
theorem bitValue_ofFn_testBit : ∀ (w a : ℕ),
    bitValue (List.ofFn fun i : Fin w => a.testBit i) = a % 2 ^ w := by
  intro w
  induction w with
  | zero => intro a; simp [bitValue, Nat.mod_one]
  | succ w ih =>
    intro a
    rw [List.ofFn_succ, bitValue]
    have h1 : (List.ofFn fun i : Fin w => a.testBit (i.succ : ℕ)) =
        List.ofFn fun i : Fin w => (a / 2).testBit i := by
      congr 1; funext i; simp [Fin.val_succ, Nat.testBit_succ]
    rw [h1, ih (a / 2)]
    simp only [Fin.val_zero, Nat.testBit_zero]
    rw [pow_succ, mul_comm (2 ^ w) 2, Nat.mod_mul]
    rcases Nat.mod_two_eq_zero_or_one a with h | h <;> simp [h]
theorem bin_reverse (w a : ℕ) :
    (IntMul.bin w a).reverse = List.ofFn fun i : Fin w => a.testBit i := by
  apply List.ext_getElem
  · simp [IntMul.bin]
  · intro i h1 h2
    simp only [IntMul.bin, List.getElem_reverse, List.getElem_ofFn, List.length_ofFn]
    congr 1
    simp at h1 h2
    omega
theorem rd_encNat (a : ℕ) (r : List Bool) : rd (encNat a ++ r) = (a, r) := by
  have he : encNat a ++ r = List.replicate a.size true ++ false :: (IntMul.bin a.size a ++ r) := by
    unfold encNat; simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
  have hw : QMCNumericRuntime.inputWidth (encNat a ++ r) = a.size := by
    rw [he]; exact QMCNumericRuntime.inputWidth_prefix _ _
  unfold rd
  rw [hw]
  have hd : (encNat a ++ r).drop (a.size + 1) = IntMul.bin a.size a ++ r := by
    rw [he, show List.replicate a.size true ++ false :: (IntMul.bin a.size a ++ r) =
      (List.replicate a.size true ++ [false]) ++ (IntMul.bin a.size a ++ r) by simp]
    exact List.drop_left' (by simp)
  have hlen : (IntMul.bin a.size a).length = a.size := by simp [IntMul.bin]
  refine Prod.ext ?_ ?_
  · simp only
    rw [hd, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega),
      bin_reverse, bitValue_ofFn_testBit]
    exact Nat.mod_eq_of_lt (Nat.lt_size_self a)
  · simp only
    rw [show a.size + 1 + a.size = (a.size + 1) + a.size by rfl, ← List.drop_drop, hd,
      List.drop_append_of_le_length (by omega)]
    simp [hlen]
theorem rd_encNat' (a : ℕ) : rd (encNat a) = (a, []) := by
  simpa using rd_encNat a []
def encN (P : ℕ) : List Bool := P.bits.map (fun _ => true) ++ false :: P.bits.reverse
@[fun_prop] theorem encN_poly : Poly encN := by
  unfold encN
  fun_prop
open QMCNumericRuntime in
theorem bitValue_inj : ∀ (l m : List Bool), l.length = m.length → bitValue l = bitValue m → l = m
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | a :: l, b :: m, h, hv => by
    simp only [bitValue] at hv
    have hab : a = b := by
      have := congrArg (fun n => n % 2) hv
      cases a <;> cases b <;> simp [Bool.toNat] at this ⊢ <;> omega
    subst hab
    have : bitValue l = bitValue m := by cases a <;> simp [Bool.toNat] at hv <;> omega
    rw [bitValue_inj l m (by simpa using h) this]
theorem bits_eq_bin_reverse (P : ℕ) : P.bits = (IntMul.bin P.size P).reverse := by
  apply bitValue_inj
  · simp [IntMul.bin, Nat.size_eq_bits_len]
  · rw [QMCNumericRuntime.bitValue_bits, bin_reverse, bitValue_ofFn_testBit,
      Nat.mod_eq_of_lt (Nat.lt_size_self P)]
theorem encN_eq (P : ℕ) : encN P = encNat P := by
  unfold encN encNat
  have hs : P.bits.length = P.size := Nat.size_eq_bits_len P
  rw [bits_eq_bin_reverse P, List.reverse_reverse]
  have hm : (List.map (fun _ => true) (IntMul.bin P.size P).reverse) = List.replicate P.size true := by
    rw [List.map_const', List.length_reverse]; simp [IntMul.bin]
  rw [hm]
  simp
def rngL (e : ℕ) (p : List Unit) : List ℕ := (List.range p.length).filter (fun i => decide (i < e))
theorem rngL_eq {e : ℕ} {p : List Unit} (h : e ≤ p.length) : rngL e p = List.range e := by
  unfold rngL
  rw [show p.length = e + (p.length - e) by omega, List.range_add, List.filter_append]
  rw [List.filter_eq_self.2 (by intro a ha; simpa using ha)]
  rw [List.filter_eq_nil_iff.2 (by intro a ha; simp at ha ⊢; omega)]
  simp
@[fun_prop] theorem rngL_poly : Poly (fun x : ℕ × List Unit => rngL x.1 x.2) := by
  unfold rngL
  apply Poly.list_filter (f := fun (x : ℕ × List Unit) (i : ℕ) => decide (i < x.1))
    (as := fun x : ℕ × List Unit => List.range x.2.length)
  · fun_prop
  · exact Poly.comp (f := fun xs : List Unit => List.range xs.length)
      (g := fun x : ℕ × List Unit => x.2) Poly.list_indices Poly.snd
def powL (x : ℕ × ℕ × List Unit) : ℕ := (rngL x.2.1 x.2.2).foldl (fun acc _ => acc * x.1) 1
theorem foldl_mul_const (m : ℕ) : ∀ (l : List ℕ) (c : ℕ),
    l.foldl (fun acc _ => acc * m) c = c * m ^ l.length
  | [], c => by simp
  | _ :: l, c => by
    rw [List.foldl_cons, foldl_mul_const m l, List.length_cons, pow_succ]; ring
theorem powL_eq {m e : ℕ} {p : List Unit} (h : e ≤ p.length) : powL (m, e, p) = m ^ e := by
  unfold powL; simp only; rw [rngL_eq h, foldl_mul_const]; simp
@[fun_prop] theorem powL_poly : Poly powL := by
  unfold powL
  apply FptBridge.poly_foldl_grow (op := fun (x : ℕ × ℕ × List Unit) (acc : ℕ) (_ : ℕ) => acc * x.1)
    (xs := fun x => rngL x.2.1 x.2.2) (g0 := fun _ => 1)
  · fun_prop
  · exact Poly.comp rngL_poly (Poly.comp Poly.snd Poly.identity)
  · fun_prop
  · intro a g b
    show (enc (g * a.1)).length ≤ (enc g).length + 0 * _ + Polynomial.X.eval (enc a).length
    rw [enc_nat_length, enc_nat_length, Polynomial.eval_X, zero_mul, add_zero]
    have h1 := size_mul_le g a.1
    have h2 : a.1.size ≤ (enc a).length := by
      show a.1.size ≤ (encodePair enc enc a).length
      rw [encodePair_length, enc_nat_length]; omega
    omega
@[fun_prop] theorem intAbs_poly : Poly Int.natAbs := ⟨PolyProgram.intAbs⟩
@[fun_prop] theorem intNeg_poly : Poly (fun z : ℤ => decide (z < 0)) := ⟨PolyProgram.intSign⟩
def encI (z : ℤ) : List Bool := decide (z < 0) :: encN z.natAbs
@[fun_prop] theorem encI_poly : Poly encI := by
  unfold encI
  exact Poly.comp Poly.list_cons (Poly.pair intNeg_poly (Poly.comp encN_poly intAbs_poly))
theorem encI_eq (z : ℤ) : encI z = encInt z := by
  unfold encI encInt; rw [encN_eq]
def encLI (xs : List ℤ) : List Bool := encN xs.length ++ xs.flatMap encI
@[fun_prop] theorem encLI_poly : Poly encLI := by
  unfold encLI
  have h1 : Poly (fun xs : List ℤ => encN xs.length) := Poly.comp encN_poly Poly.list_length
  have h2 : Poly (fun xs : List ℤ => xs.flatMap encI) :=
    Poly.list_flatMap (f := fun _ z => encI z) (as := fun xs => xs)
      (Poly.comp encI_poly Poly.snd) Poly.identity
  exact Poly.comp Poly.list_append (Poly.pair h1 h2)
theorem encLI_eq (xs : List ℤ) : encLI xs = encList encInt xs := by
  unfold encLI encList; rw [encN_eq]
  congr 1
  congr 1; funext z; exact encI_eq z
open QMCNumericRuntime in
theorem bitValue_lt : ∀ l : List Bool, bitValue l < 2 ^ l.length
  | [] => by simp [bitValue]
  | b :: l => by
    have := bitValue_lt l
    simp only [bitValue, List.length_cons, pow_succ]
    cases b <;> simp [Bool.toNat] <;> omega
theorem rd_len (xs : List Bool) : (rd xs).2.length + 2 * (rd xs).1.size ≤ xs.length := by
  unfold rd
  simp only
  set w := QMCNumericRuntime.inputWidth xs
  have hs := Nat.size_le.2 (bitValue_lt ((xs.drop (w + 1)).take w).reverse)
  simp only [List.length_reverse, List.length_take, List.length_drop] at hs
  simp only [List.length_drop]
  have : min w (xs.length - (w + 1)) ≤ w := min_le_left _ _
  have : min w (xs.length - (w + 1)) ≤ xs.length - (w + 1) := min_le_right _ _
  omega
def rdI (r : List Bool) : ℤ × List Bool :=
  (Signed.value (r.head?.getD false) (rd r.tail).1, (rd r.tail).2)
@[fun_prop] theorem rdI_poly : Poly rdI := by
  unfold rdI
  have h1 : Poly (fun r : List Bool => rd r.tail) := Poly.comp rd_poly Poly.list_tail
  have h2 : Poly (fun r : List Bool => (rd r.tail).1) :=
    Poly.comp (f := fun y : ℕ × List Bool => y.1) Poly.fst h1
  have h3 : Poly (fun r : List Bool => (rd r.tail).2) :=
    Poly.comp (f := fun y : ℕ × List Bool => y.2) Poly.snd h1
  have h4 : Poly (fun r : List Bool => r.head?.getD false) := Poly.list_head false
  exact Poly.pair (Poly.comp (f := fun x : Bool × ℕ => Signed.value x.1 x.2)
    QMCNumericRuntime.parser_signed_poly (Poly.pair h4 h2)) h3
theorem rdI_enc (z : ℤ) (r : List Bool) : rdI (encInt z ++ r) = (z, r) := by
  unfold rdI encInt
  simp only [List.cons_append, List.head?_cons, Option.getD_some, List.tail_cons, rd_encNat]
  exact Prod.ext (Signed.value_parts z) rfl
theorem rdI_len (r : List Bool) :
    (rdI r).2.length + 2 * (rdI r).1.natAbs.size ≤ r.length := by
  unfold rdI
  simp only [Signed.abs_value]
  have := rd_len r.tail
  simp only [List.length_tail] at this
  omega
def stepI (st : List Bool × List ℤ) : List Bool × List ℤ :=
  ((rdI st.1).2, st.2 ++ [(rdI st.1).1])
@[fun_prop] theorem stepI_poly : Poly stepI := by
  unfold stepI
  have h1 : Poly (fun st : List Bool × List ℤ => rdI st.1) := Poly.comp rdI_poly Poly.fst
  have h2 : Poly (fun st : List Bool × List ℤ => [(rdI st.1).1]) :=
    Poly.comp (f := fun x : ℤ × List ℤ => x.1 :: x.2) Poly.list_cons
      (Poly.pair (Poly.comp (f := fun y : ℤ × List Bool => y.1) Poly.fst h1) (Automatic.Poly.const []))
  exact Poly.pair (Poly.comp (f := fun y : ℤ × List Bool => y.2) Poly.snd h1)
    (Poly.comp (f := fun x : List ℤ × List ℤ => x.1 ++ x.2) Poly.list_append
      (Poly.pair Poly.snd h2))
theorem encBools_length (l : List Bool) : (enc l).length = 3 * l.length := by
  show (encodeList encodeBool l).length = 3 * l.length
  induction l with
  | nil => rfl
  | cons b l ih => rw [EncodedList.cons_length, ih]; simp [encodeBool]; ring
theorem encInts_append_length (l : List ℤ) (z : ℤ) :
    (enc (l ++ [z])).length = (enc l).length + 2 * (3 + z.natAbs.size) + 1 := by
  show (encodeList enc (l ++ [z])).length = (encodeList enc l).length + 2 * (3 + z.natAbs.size) + 1
  induction l with
  | nil =>
    simp only [List.nil_append, EncodedList.cons_length, EncodedList.nil, List.length_nil]
    show 2 * (Signed.encode z).length + 1 + 0 = 0 + 2 * (3 + z.natAbs.size) + 1
    rw [Signed.encode_length, Nat.size_eq_bits_len]; ring
  | cons a l ih => rw [List.cons_append, EncodedList.cons_length, EncodedList.cons_length, ih]; ring
theorem stepI_grow (st : List Bool × List ℤ) : (enc (stepI st)).length ≤ (enc st).length + 7 := by
  show (encodePair enc enc (stepI st)).length ≤ (encodePair enc enc st).length + 7
  rw [encodePair_length, encodePair_length]
  unfold stepI
  simp only
  rw [encBools_length, encBools_length, encInts_append_length]
  have := rdI_len st.1
  omega
def rdL (x : List Bool × List Bool) : List ℤ × List Bool :=
  let st := ((List.range x.1.length).filter (fun i => decide (i < (rd x.2).1))).foldl
    (fun st _ => stepI st) ((rd x.2).2, ([] : List ℤ))
  (st.2, st.1)
theorem rdL_fold_poly : Poly (fun x : List Bool × List Bool =>
    ((List.range x.1.length).filter (fun i => decide (i < (rd x.2).1))).foldl
      (fun st _ => stepI st) ((rd x.2).2, ([] : List ℤ))) := by
  apply FptBridge.poly_foldl_grow
    (op := fun (_ : List Bool × List Bool) (st : List Bool × List ℤ) (_ : ℕ) => stepI st)
    (xs := fun x => (List.range x.1.length).filter (fun i => decide (i < (rd x.2).1)))
    (g0 := fun x => ((rd x.2).2, ([] : List ℤ)))
  · exact Poly.comp stepI_poly (Poly.comp Poly.fst Poly.snd)
  · apply Poly.list_filter (f := fun (x : List Bool × List Bool) (i : ℕ) => decide (i < (rd x.2).1))
      (as := fun x : List Bool × List Bool => List.range x.1.length)
    · have : Poly (fun x : (List Bool × List Bool) × ℕ => (rd x.1.2).1) :=
        Poly.comp (f := fun y : ℕ × List Bool => y.1) Poly.fst
          (Poly.comp rd_poly (Poly.comp Poly.snd Poly.fst))
      exact Poly.nat_lt_comp Poly.snd this
    · exact Poly.comp (f := fun xs : List Bool => List.range xs.length) Poly.list_indices Poly.fst
  · exact Poly.pair (Poly.comp (f := fun y : ℕ × List Bool => y.2) Poly.snd
      (Poly.comp rd_poly Poly.snd)) (Automatic.Poly.const _)
  · intro a g b
    show (enc (stepI g)).length ≤ (enc g).length + 0 * _ + (Polynomial.C 7).eval (enc a).length
    rw [Polynomial.eval_C, zero_mul, add_zero]
    exact stepI_grow g
@[fun_prop] theorem rdL_poly : Poly rdL := by
  unfold rdL
  exact Poly.pair (Poly.comp Poly.snd rdL_fold_poly) (Poly.comp Poly.fst rdL_fold_poly)
theorem fold_stepI : ∀ (ys : List ℤ) (l : List ℕ) (rest : List Bool) (acc : List ℤ),
    l.length = ys.length →
    l.foldl (fun st _ => stepI st) (ys.flatMap encInt ++ rest, acc) = (rest, acc ++ ys)
  | [], [], rest, acc, _ => by simp
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | y :: ys, _ :: l, rest, acc, h => by
    rw [List.foldl_cons]
    have hs : stepI ((y :: ys).flatMap encInt ++ rest, acc) = (ys.flatMap encInt ++ rest, acc ++ [y]) := by
      unfold stepI
      rw [List.flatMap_cons, List.append_assoc, rdI_enc]
    rw [hs, fold_stepI ys l rest (acc ++ [y]) (by simpa using h)]
    simp
theorem filter_range_lt {e N : ℕ} (h : e ≤ N) :
    (List.range N).filter (fun i => decide (i < e)) = List.range e := by
  rw [show N = e + (N - e) by omega, List.range_add, List.filter_append]
  rw [List.filter_eq_self.2 (by intro a ha; simpa using ha)]
  rw [List.filter_eq_nil_iff.2 (by intro a ha; simp at ha ⊢; omega)]
  simp
theorem rdL_enc (w : List Bool) (xs : List ℤ) (rest : List Bool) (h : xs.length ≤ w.length) :
    rdL (w, encList encInt xs ++ rest) = (xs, rest) := by
  unfold rdL encList
  simp only
  rw [List.append_assoc, rd_encNat, filter_range_lt h, fold_stepI xs _ rest [] (by simp)]
  simp
def s0 (w : List Bool) : List Bool := (rd (rd w).2).2
def s1 (w : List Bool) : List Bool := (rdL (w, s0 w)).2
def s2 (w : List Bool) : List Bool := (rdL (w, s1 w)).2
def s3 (w : List Bool) : List Bool := (rdL (w, s2 w)).2
def s4 (w : List Bool) : List Bool := (rdL (w, s3 w)).2
theorem rdLw_poly {s : List Bool → List Bool} (hs : Poly s) :
    Poly (fun w => rdL (w, s w)) := Poly.comp rdL_poly (Poly.pair Poly.identity hs)
theorem rdLw1_poly {s : List Bool → List Bool} (hs : Poly s) :
    Poly (fun w => (rdL (w, s w)).1) :=
  Poly.comp (f := fun y : List ℤ × List Bool => y.1) Poly.fst (rdLw_poly hs)
theorem rdLw2_poly {s : List Bool → List Bool} (hs : Poly s) :
    Poly (fun w => (rdL (w, s w)).2) :=
  Poly.comp (f := fun y : List ℤ × List Bool => y.2) Poly.snd (rdLw_poly hs)
theorem rd1_poly : Poly (fun w : List Bool => (rd w).1) :=
  Poly.comp (f := fun y : ℕ × List Bool => y.1) Poly.fst rd_poly
theorem rd2_poly : Poly (fun w : List Bool => (rd w).2) :=
  Poly.comp (f := fun y : ℕ × List Bool => y.2) Poly.snd rd_poly
theorem s0_poly : Poly s0 :=
  Poly.comp (f := fun w : List Bool => (rd w).2) (g := fun w : List Bool => (rd w).2) rd2_poly rd2_poly
theorem s1_poly : Poly s1 := rdLw2_poly s0_poly
theorem s2_poly : Poly s2 := rdLw2_poly s1_poly
theorem s3_poly : Poly s3 := rdLw2_poly s2_poly
theorem s4_poly : Poly s4 := rdLw2_poly s3_poly
abbrev Raw := ℕ × ℕ × List ℤ × List ℤ × List ℤ × List ℤ × List ℤ
def rdAll (w : List Bool) : Raw :=
  ((rd w).1, (rd (rd w).2).1, (rdL (w, s0 w)).1, (rdL (w, s1 w)).1, (rdL (w, s2 w)).1,
    (rdL (w, s3 w)).1, (rdL (w, s4 w)).1)
theorem rdAll_poly : Poly rdAll := by
  unfold rdAll
  exact Poly.pair rd1_poly (Poly.pair (Poly.comp (f := fun w : List Bool => (rd w).1)
    (g := fun w : List Bool => (rd w).2) rd1_poly rd2_poly) (Poly.pair (rdLw1_poly s0_poly)
    (Poly.pair (rdLw1_poly s1_poly) (Poly.pair (rdLw1_poly s2_poly) (Poly.pair (rdLw1_poly s3_poly)
      (rdLw1_poly s4_poly))))))
abbrev Env := Bool × ℕ × ℕ × List ℤ
def rg (e : ℕ) (l : List ℤ) : List ℕ := (List.range l.length).filter (fun i => decide (i < e))
theorem rg_poly : Poly (fun x : ℕ × List ℤ => rg x.1 x.2) := by
  unfold rg
  apply Poly.list_filter (f := fun (x : ℕ × List ℤ) (i : ℕ) => decide (i < x.1))
    (as := fun x : ℕ × List ℤ => List.range x.2.length)
  · exact Poly.nat_lt_comp Poly.snd (Poly.comp Poly.fst Poly.fst)
  · exact Poly.comp (f := fun xs : List ℤ => List.range xs.length) Poly.list_indices Poly.snd
def entG (p : (Env × ℕ) × ℕ) (c : ℕ) : ℤ :=
  (p.1.1.2.2.2)[(if p.1.1.1 then p.1.1.2.1 + p.1.2 * p.1.1.2.1 + p.2 else p.2) *
    (p.1.1.2.2.1 * p.1.1.2.1) + p.1.2 * p.1.1.2.1 + c]?.getD 0
def rowG (p : (Env × ℕ) × ℕ) : List ℤ := (rg p.1.1.2.1 p.1.1.2.2.2).map (entG p)
def blkG (p : Env × ℕ) : List (List ℤ) := (rg p.1.2.1 p.1.2.2.2).map (fun r => rowG (p, r))
def matsG (e : Env) : List (List (List ℤ)) := (rg e.2.2.1 e.2.2.2).map (fun i => blkG (e, i))
theorem padd {α : Type} [Coding α] {f g : α → ℕ} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => f x + g x) := Poly.comp Poly.nat_add (Poly.pair hf hg)
theorem pmul {α : Type} [Coding α] {f g : α → ℕ} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => f x * g x) := Poly.comp Poly.nat_mul (Poly.pair hf hg)
theorem entG_poly : Poly (fun x : ((Env × ℕ) × ℕ) × ℕ => entG x.1 x.2) := by
  unfold entG
  have hE : Poly (fun x : ((Env × ℕ) × ℕ) × ℕ => x.1.1.1) :=
    Poly.comp Poly.fst (Poly.comp Poly.fst Poly.fst)
  have hd : Poly (fun x : ((Env × ℕ) × ℕ) × ℕ => x.1.1.1.1) := Poly.comp Poly.fst hE
  have hK : Poly (fun x : ((Env × ℕ) × ℕ) × ℕ => x.1.1.1.2.1) :=
    Poly.comp Poly.fst (Poly.comp Poly.snd hE)
  have hn : Poly (fun x : ((Env × ℕ) × ℕ) × ℕ => x.1.1.1.2.2.1) :=
    Poly.comp Poly.fst (Poly.comp Poly.snd (Poly.comp Poly.snd hE))
  have hM : Poly (fun x : ((Env × ℕ) × ℕ) × ℕ => x.1.1.1.2.2.2) :=
    Poly.comp Poly.snd (Poly.comp Poly.snd (Poly.comp Poly.snd hE))
  have hi : Poly (fun x : ((Env × ℕ) × ℕ) × ℕ => x.1.1.2) :=
    Poly.comp Poly.snd (Poly.comp Poly.fst Poly.fst)
  have hr : Poly (fun x : ((Env × ℕ) × ℕ) × ℕ => x.1.2) := Poly.comp Poly.snd Poly.fst
  have hc : Poly (fun x : ((Env × ℕ) × ℕ) × ℕ => x.2) := Poly.snd
  have hrow : Poly (fun x : ((Env × ℕ) × ℕ) × ℕ =>
      if x.1.1.1.1 then x.1.1.1.2.1 + x.1.1.2 * x.1.1.1.2.1 + x.1.2 else x.1.2) :=
    Poly.ite hd (padd (padd hK (pmul hi hK)) hr) hr
  exact Poly.list_getD_comp 0 hM (padd (padd (pmul hrow (pmul hn hK)) (pmul hi hK)) hc)
theorem rowG_poly : Poly rowG := by
  unfold rowG
  apply Poly.list_map (f := fun (p : (Env × ℕ) × ℕ) (c : ℕ) => entG p c)
    (as := fun p : (Env × ℕ) × ℕ => rg p.1.1.2.1 p.1.1.2.2.2)
  · exact entG_poly
  · exact Poly.comp rg_poly (Poly.pair
      (Poly.comp Poly.fst (Poly.comp Poly.snd (Poly.comp Poly.fst Poly.fst)))
      (Poly.comp Poly.snd (Poly.comp Poly.snd (Poly.comp Poly.snd (Poly.comp Poly.fst Poly.fst)))))
theorem blkG_poly : Poly blkG := by
  unfold blkG
  apply Poly.list_map (f := fun (p : Env × ℕ) (r : ℕ) => rowG (p, r))
    (as := fun p : Env × ℕ => rg p.1.2.1 p.1.2.2.2)
  · exact rowG_poly
  · exact Poly.comp rg_poly (Poly.pair
      (Poly.comp Poly.fst (Poly.comp Poly.snd Poly.fst))
      (Poly.comp Poly.snd (Poly.comp Poly.snd (Poly.comp Poly.snd Poly.fst))))
theorem matsG_poly : Poly matsG := by
  unfold matsG
  apply Poly.list_map (f := fun (e : Env) (i : ℕ) => blkG (e, i))
    (as := fun e : Env => rg e.2.2.1 e.2.2.2)
  · exact blkG_poly
  · exact Poly.comp rg_poly (Poly.pair
      (Poly.comp Poly.fst (Poly.comp Poly.snd Poly.snd))
      (Poly.comp Poly.snd (Poly.comp Poly.snd Poly.snd)))
theorem min_poly : Poly (fun x : ℕ × ℕ => min x.1 x.2) := by
  have : (fun x : ℕ × ℕ => min x.1 x.2) = fun x => if x.1 ≤ x.2 then x.1 else x.2 := by
    funext x; exact min_def x.1 x.2
  rw [this]
  exact Poly.ite_prop (Poly.nat_le_comp Poly.fst Poly.snd) Poly.fst Poly.snd
def build (x : Raw) : Inst :=
  (x.1, x.2.1,
    matsG (false, min x.1 x.2.2.1.length, min x.2.1 x.2.2.1.length, x.2.2.1),
    matsG (true, min x.1 x.2.2.1.length, min x.2.1 x.2.2.1.length, x.2.2.1),
    x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1, x.2.2.2.2.2.2)
theorem build_poly : Poly build := by
  unfold build
  have hk : Poly (fun x : Raw => x.1) := Poly.fst
  have hn : Poly (fun x : Raw => x.2.1) := Poly.comp Poly.fst Poly.snd
  have hM : Poly (fun x : Raw => x.2.2.1) := Poly.comp Poly.fst (Poly.comp Poly.snd Poly.snd)
  have hT : Poly (fun x : Raw => x.2.2.2) := Poly.comp Poly.snd (Poly.comp Poly.snd Poly.snd)
  have hL : Poly (fun x : Raw => x.2.2.1.length) := Poly.comp Poly.list_length hM
  have hKc : Poly (fun x : Raw => min x.1 x.2.2.1.length) := Poly.comp min_poly (Poly.pair hk hL)
  have hnc : Poly (fun x : Raw => min x.2.1 x.2.2.1.length) := Poly.comp min_poly (Poly.pair hn hL)
  have hm : ∀ d : Bool, Poly (fun x : Raw =>
      matsG (d, min x.1 x.2.2.1.length, min x.2.1 x.2.2.1.length, x.2.2.1)) := fun d =>
    Poly.comp matsG_poly (Poly.pair (Automatic.Poly.const d) (Poly.pair hKc (Poly.pair hnc hM)))
  exact Poly.pair hk (Poly.pair hn (Poly.pair (hm false) (Poly.pair (hm true) (Poly.pair
    (Poly.comp Poly.fst hT) (Poly.pair (Poly.comp Poly.fst (Poly.comp Poly.snd hT))
      (Poly.pair (Poly.comp Poly.fst (Poly.comp Poly.snd (Poly.comp Poly.snd hT)))
        (Poly.comp Poly.snd (Poly.comp Poly.snd (Poly.comp Poly.snd hT)))))))))
def parse (w : List Bool) : Inst := build (rdAll w)
theorem parse_poly : Poly parse := by
  unfold parse; exact Poly.comp (f := build) (g := rdAll) build_poly rdAll_poly
theorem flatMap_getElem? {α β : Type} (f : α → List β) (m : ℕ) (hf : ∀ a, (f a).length = m)
    {J : ℕ} (hJ : J < m) :
    ∀ (l : List α) (R : ℕ), (l.flatMap f)[R * m + J]? = l[R]?.bind (fun a => (f a)[J]?)
  | [], R => by simp
  | a :: l, 0 => by
    rw [List.flatMap_cons, List.getElem?_append_left (by rw [hf a]; omega)]
    simp
  | a :: l, R + 1 => by
    rw [List.flatMap_cons, List.getElem?_append_right (by rw [hf a]; nlinarith)]
    rw [hf a, show (R + 1) * m + J - m = R * m + J by rw [add_mul, one_mul]; omega]
    rw [flatMap_getElem? f m hf hJ l R]
    simp
theorem flatMap_length_const {α β : Type} (f : α → List β) (m : ℕ) (hf : ∀ a, (f a).length = m) :
    ∀ l : List α, (l.flatMap f).length = l.length * m
  | [] => by simp
  | a :: l => by
    rw [List.flatMap_cons, List.length_append, hf a, flatMap_length_const f m hf l]
    simp [add_mul, add_comm]
theorem localOrder_length (K n : ℕ) : (localOrder K n).length = n * K := by
  unfold localOrder
  rw [flatMap_length_const _ K (by simp)]; simp
theorem blockOrder_length (K n : ℕ) : (blockOrder K n).length = K + n * K := by
  unfold blockOrder
  rw [List.length_append, flatMap_length_const _ K (by simp)]; simp
theorem localOrder_get (K n i c : ℕ) (hi : i < n) (hc : c < K) :
    (localOrder K n)[i * K + c]? = some (⟨i, hi⟩, ⟨c, hc⟩) := by
  unfold localOrder
  rw [flatMap_getElem? _ K (by simp) hc]
  rw [List.getElem?_eq_getElem (by simpa using hi)]
  simp only [List.getElem_finRange, Option.bind_some]
  rw [List.getElem?_map, List.getElem?_eq_getElem (by simpa using hc)]
  simp
theorem blockOrder_get_none (K n r : ℕ) (hr : r < K) :
    (blockOrder K n)[r]? = some (none, ⟨r, hr⟩) := by
  unfold blockOrder
  rw [List.getElem?_append_left (by simpa using hr), List.getElem?_map,
    List.getElem?_eq_getElem (by simpa using hr)]
  simp
theorem blockOrder_get_some (K n i r : ℕ) (hi : i < n) (hr : r < K) :
    (blockOrder K n)[K + i * K + r]? = some (some ⟨i, hi⟩, ⟨r, hr⟩) := by
  unfold blockOrder
  rw [List.getElem?_append_right (by simp; omega)]
  simp only [List.length_map, List.length_finRange]
  rw [show K + i * K + r - K = i * K + r by omega, flatMap_getElem? _ K (by simp) hr]
  rw [List.getElem?_eq_getElem (by simpa using hi)]
  simp only [List.getElem_finRange, Option.bind_some]
  rw [List.getElem?_map, List.getElem?_eq_getElem (by simpa using hr)]
  simp
def mList {K n : ℕ} (Q : NFold K n) : List ℤ :=
  (blockOrder K n).flatMap fun r => (localOrder K n).map fun j => Q.matrix r j
theorem mList_length {K n : ℕ} (Q : NFold K n) : (mList Q).length = (K + n * K) * (n * K) := by
  unfold mList
  rw [flatMap_length_const _ (n * K) (by intro a; simp [localOrder_length]), blockOrder_length]
theorem mList_get {K n : ℕ} (Q : NFold K n) (R i c : ℕ) (hi : i < n) (hc : c < K) :
    (mList Q)[R * (n * K) + i * K + c]? =
      (blockOrder K n)[R]?.map (fun r => Q.matrix r (⟨i, hi⟩, ⟨c, hc⟩)) := by
  unfold mList
  have hJ : i * K + c < n * K := by nlinarith
  rw [add_assoc, flatMap_getElem? _ (n * K) (by intro a; simp [localOrder_length]) hJ]
  rcases (blockOrder K n)[R]? with _ | a
  · rfl
  · simp only [Option.bind_some, Option.map_some, List.getElem?_map, localOrder_get K n i c hi hc]
theorem dims_le {K n : ℕ} (hK : 0 < K) (hn : 0 < n) :
    K ≤ (K + n * K) * (n * K) ∧ n ≤ (K + n * K) * (n * K) := by
  have h1 : 1 ≤ n * K := Nat.mul_pos hn hK
  have h2 : n ≤ n * K := Nat.le_mul_of_pos_right n hK
  constructor <;> nlinarith
theorem range_map_finRange {β : Type} {n : ℕ} (F : ℕ → β) (G : Fin n → β)
    (h : ∀ i : Fin n, F i = G i) : (List.range n).map F = (List.finRange n).map G := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_range, List.getElem_finRange]
  exact h ⟨i, by simpa using h1⟩
theorem matsG_B {K n : ℕ} (Q : NFold K n) (hK : 0 < K) (hn : 0 < n) :
    matsG (false, K, n, mList Q) = (List.finRange n).map (fun i => matL (Q.B i)) := by
  have hL := mList_length Q
  have hKL : K ≤ (mList Q).length := by rw [hL]; exact (dims_le hK hn).1
  have hnL : n ≤ (mList Q).length := by rw [hL]; exact (dims_le hK hn).2
  unfold matsG
  simp only [rg, filter_range_lt hnL]
  apply range_map_finRange
  intro i
  unfold blkG matL
  simp only [rg, filter_range_lt hKL]
  apply range_map_finRange
  intro r
  unfold rowG
  simp only [rg, filter_range_lt hKL]
  apply range_map_finRange
  intro c
  show ((mList Q)[(r : ℕ) * (n * K) + i * K + c]?).getD 0 = _
  rw [mList_get Q r i c i.2 c.2, blockOrder_get_none K n r r.2]
  simp [NFold.matrix]
theorem matsG_D {K n : ℕ} (Q : NFold K n) (hK : 0 < K) (hn : 0 < n) :
    matsG (true, K, n, mList Q) = (List.finRange n).map (fun i => matL (Q.D i)) := by
  have hL := mList_length Q
  have hKL : K ≤ (mList Q).length := by rw [hL]; exact (dims_le hK hn).1
  have hnL : n ≤ (mList Q).length := by rw [hL]; exact (dims_le hK hn).2
  unfold matsG
  simp only [rg, filter_range_lt hnL]
  apply range_map_finRange
  intro i
  unfold blkG matL
  simp only [rg, filter_range_lt hKL]
  apply range_map_finRange
  intro r
  unfold rowG
  simp only [rg, filter_range_lt hKL]
  apply range_map_finRange
  intro c
  show ((mList Q)[(K + i * K + r : ℕ) * (n * K) + i * K + c]?).getD 0 = _
  rw [mList_get Q _ i c i.2 c.2, blockOrder_get_some K n i r i.2 r.2]
  simp [NFold.matrix]
theorem build_inst {K n : ℕ} (Q : BoundedNFold K n) (hK : 0 < K) (hn : 0 < n) :
    build (K, n, mList Q.blocks, (blockOrder K n).map Q.b, vecOf Q.c, vecOf Q.lower,
      vecOf Q.upper) = instData Q := by
  have hL := mList_length Q.blocks
  have hKL : K ≤ (mList Q.blocks).length := by rw [hL]; exact (dims_le hK hn).1
  have hnL : n ≤ (mList Q.blocks).length := by rw [hL]; exact (dims_le hK hn).2
  unfold build instData
  simp only [min_eq_left hKL, min_eq_left hnL]
  rw [matsG_B Q.blocks hK hn, matsG_D Q.blocks hK hn]
theorem le_flatMap_encInt (xs : List ℤ) : xs.length ≤ (xs.flatMap encInt).length := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [List.flatMap_cons, encInt]; omega
theorem le_encList (xs : List ℤ) : xs.length ≤ (encList encInt xs).length := by
  unfold encList; simp only [List.length_append]; have := le_flatMap_encInt xs; omega
theorem parse_enc {K n : ℕ} (Q : BoundedNFold K n) (hK : 0 < K) (hn : 0 < n) :
    parse (encNFold Q) = instData Q := by
  rw [← build_inst Q hK hn]
  unfold parse
  congr 1
  set w := encNFold Q with hw
  set E1 := encList encInt (mList Q.blocks) with hE1
  set E2 := encList encInt ((blockOrder K n).map Q.b) with hE2
  set E3 := encList encInt (vecOf Q.c) with hE3
  set E4 := encList encInt (vecOf Q.lower) with hE4
  set E5 := encList encInt (vecOf Q.upper) with hE5
  have hw' : w = encNat K ++ (encNat n ++ (E1 ++ (E2 ++ (E3 ++ (E4 ++ E5))))) := by
    rw [hw, hE1, hE2, hE3, hE4, hE5]; unfold encNFold encVector vecOf mList; simp only [List.append_assoc]
  have hlen : E1.length + E2.length + E3.length + E4.length + E5.length ≤ w.length := by
    rw [hw']; simp only [List.length_append]; omega
  have l1 : (mList Q.blocks).length ≤ E1.length := le_encList _
  have l2 : ((blockOrder K n).map Q.b).length ≤ E2.length := le_encList _
  have l3 : (vecOf Q.c).length ≤ E3.length := le_encList _
  have l4 : (vecOf Q.lower).length ≤ E4.length := le_encList _
  have l5 : (vecOf Q.upper).length ≤ E5.length := le_encList _
  have r1 : rd w = (K, encNat n ++ (E1 ++ (E2 ++ (E3 ++ (E4 ++ E5))))) := by rw [hw', rd_encNat]
  have r2 : rd (encNat n ++ (E1 ++ (E2 ++ (E3 ++ (E4 ++ E5))))) = (n, E1 ++ (E2 ++ (E3 ++ (E4 ++ E5)))) :=
    rd_encNat _ _
  have h0 : s0 w = E1 ++ (E2 ++ (E3 ++ (E4 ++ E5))) := by unfold s0; rw [r1, r2]
  have q1 : rdL (w, s0 w) = (mList Q.blocks, E2 ++ (E3 ++ (E4 ++ E5))) := by
    rw [h0]; exact rdL_enc _ _ _ (by omega)
  have h1 : s1 w = E2 ++ (E3 ++ (E4 ++ E5)) := by unfold s1; rw [q1]
  have q2 : rdL (w, s1 w) = ((blockOrder K n).map Q.b, E3 ++ (E4 ++ E5)) := by
    rw [h1]; exact rdL_enc _ _ _ (by omega)
  have h2 : s2 w = E3 ++ (E4 ++ E5) := by unfold s2; rw [q2]
  have q3 : rdL (w, s2 w) = (vecOf Q.c, E4 ++ E5) := by
    rw [h2]; exact rdL_enc _ _ _ (by omega)
  have h3 : s3 w = E4 ++ E5 := by unfold s3; rw [q3]
  have q4 : rdL (w, s3 w) = (vecOf Q.lower, E5) := by
    rw [h3]; exact rdL_enc _ _ _ (by omega)
  have h4 : s4 w = E5 := by unfold s4; rw [q4]
  have q5 : rdL (w, s4 w) = (vecOf Q.upper, []) := by
    rw [h4, ← List.append_nil E5]; exact rdL_enc _ _ _ (by omega)
  unfold rdAll
  rw [r1, r2, q1, q2, q3, q4, q5]
theorem max_poly : Poly (fun p : Inst × (ℕ × ℤ) => max p.2.1 p.2.2.natAbs) := by
  have : (fun p : Inst × (ℕ × ℤ) => max p.2.1 p.2.2.natAbs) =
      fun p => if p.2.1 ≤ p.2.2.natAbs then p.2.2.natAbs else p.2.1 := by
    funext p; exact max_def _ _
  rw [this]
  have h1 : Poly (fun p : Inst × (ℕ × ℤ) => p.2.1) := Poly.comp Poly.fst Poly.snd
  have h2 : Poly (fun p : Inst × (ℕ × ℤ) => p.2.2.natAbs) :=
    Poly.comp (f := Int.natAbs) (g := fun p : Inst × (ℕ × ℤ) => p.2.2) intAbs_poly
      (Poly.comp Poly.snd Poly.snd)
  exact Poly.ite_prop (Poly.nat_le_comp h1 h2) h2 h1
theorem flat_poly : Poly (fun I : Inst => ((I.Bs ++ I.Ds).flatMap id).flatMap id) := by
  have hB : Poly (fun I : Inst => I.Bs) := by
    unfold Inst.Bs
    exact Poly.comp (f := fun y : List (List (List ℤ)) × _ => y.1) (g := fun I : Inst => I.2.2)
      Poly.fst (Poly.comp Poly.snd Poly.snd)
  have hD : Poly (fun I : Inst => I.Ds) := by
    unfold Inst.Ds
    exact Poly.comp (f := fun y : List (List (List ℤ)) × _ => y.1) (g := fun I : Inst => I.2.2.2)
      Poly.fst (Poly.comp Poly.snd (Poly.comp Poly.snd Poly.snd))
  have hBD : Poly (fun I : Inst => I.Bs ++ I.Ds) :=
    Poly.comp (f := fun x : List (List (List ℤ)) × List (List (List ℤ)) => x.1 ++ x.2)
      Poly.list_append (Poly.pair hB hD)
  have hF1 : Poly (fun I : Inst => (I.Bs ++ I.Ds).flatMap id) :=
    Poly.list_flatMap (f := fun _ y => id y) (as := fun I : Inst => I.Bs ++ I.Ds) Poly.snd hBD
  exact Poly.list_flatMap (f := fun _ y => id y) (as := fun I : Inst => (I.Bs ++ I.Ds).flatMap id)
    Poly.snd hF1
theorem maxEntryL_poly : Poly maxEntryL := by
  unfold maxEntryL
  apply FptBridge.poly_foldl_grow (op := fun (_ : Inst) (m : ℕ) (x : ℤ) => max m x.natAbs)
    (xs := fun I : Inst => ((I.Bs ++ I.Ds).flatMap id).flatMap id) (g0 := fun _ => 0)
  · exact max_poly
  · exact flat_poly
  · exact Automatic.Poly.const _
  · intro a g b
    show (Nat.bits (max g b.natAbs)).length ≤ (Nat.bits g).length +
      1 * (2 * (Signed.encode b).length + 1) + (0 : Polynomial ℕ).eval (enc a).length
    rw [Signed.encode_length, Polynomial.eval_zero]
    rcases le_total g b.natAbs with h | h
    · rw [max_eq_right h]; omega
    · rw [max_eq_left h]; omega
theorem fold_max_le : ∀ (l : List ℤ) (a y : ℕ),
    l.foldl (fun m x => max m x.natAbs) a ≤ y ↔ a ≤ y ∧ ∀ x ∈ l, x.natAbs ≤ y
  | [], a, y => by simp
  | x :: l, a, y => by
    rw [List.foldl_cons, fold_max_le l, max_le_iff]
    simp only [List.mem_cons, forall_eq_or_imp]
    tauto
theorem mem_flat {K n : ℕ} (Q : BoundedNFold K n) (x : ℤ) :
    x ∈ (((instData Q).Bs ++ (instData Q).Ds).flatMap id).flatMap id ↔
      ∃ i r c, x = Q.blocks.B i r c ∨ x = Q.blocks.D i r c := by
  simp only [Inst.Bs, Inst.Ds, instData, matL, List.mem_flatMap, List.mem_append, List.mem_map,
    List.mem_finRange, true_and, id]
  constructor
  · rintro ⟨row, ⟨blk, (⟨i, rfl⟩ | ⟨i, rfl⟩), hrow⟩, hx⟩
    · obtain ⟨r, _, rfl⟩ := List.mem_map.1 hrow
      obtain ⟨c, _, rfl⟩ := List.mem_map.1 hx
      exact ⟨i, r, c, Or.inl rfl⟩
    · obtain ⟨r, _, rfl⟩ := List.mem_map.1 hrow
      obtain ⟨c, _, rfl⟩ := List.mem_map.1 hx
      exact ⟨i, r, c, Or.inr rfl⟩
  · rintro ⟨i, r, c, rfl | rfl⟩
    · exact ⟨_, ⟨_, Or.inl ⟨i, rfl⟩, List.mem_map.2 ⟨r, List.mem_finRange _, rfl⟩⟩,
        List.mem_map.2 ⟨c, List.mem_finRange _, rfl⟩⟩
    · exact ⟨_, ⟨_, Or.inr ⟨i, rfl⟩, List.mem_map.2 ⟨r, List.mem_finRange _, rfl⟩⟩,
        List.mem_map.2 ⟨c, List.mem_finRange _, rfl⟩⟩
theorem maxEntryL_inst {K n : ℕ} (Q : BoundedNFold K n) :
    maxEntryL (instData Q) = maxEntry Q.blocks := by
  apply le_antisymm
  · unfold maxEntryL
    rw [fold_max_le]
    refine ⟨Nat.zero_le _, fun x hx => ?_⟩
    obtain ⟨i, r, c, h | h⟩ := (mem_flat Q x).1 hx <;> subst h <;> unfold maxEntry
    · exact le_trans (le_max_left _ _)
        (Finset.le_sup (f := fun p : Fin n × Fin K × Fin K =>
          max (Q.blocks.B p.1 p.2.1 p.2.2).natAbs (Q.blocks.D p.1 p.2.1 p.2.2).natAbs)
          (Finset.mem_univ (i, r, c)))
    · exact le_trans (le_max_right _ _)
        (Finset.le_sup (f := fun p : Fin n × Fin K × Fin K =>
          max (Q.blocks.B p.1 p.2.1 p.2.2).natAbs (Q.blocks.D p.1 p.2.1 p.2.2).natAbs)
          (Finset.mem_univ (i, r, c)))
  · unfold maxEntry
    apply Finset.sup_le
    rintro ⟨i, r, c⟩ _
    have key := (fold_max_le ((((instData Q).Bs ++ (instData Q).Ds).flatMap id).flatMap id) 0
      (maxEntryL (instData Q))).1 le_rfl
    exact max_le (key.2 _ ((mem_flat Q _).2 ⟨i, r, c, Or.inl rfl⟩))
      (key.2 _ ((mem_flat Q _).2 ⟨i, r, c, Or.inr rfl⟩))
def kg1 (x : (ℕ × ℕ) × List Unit) : ℕ :=
  3 * x.1.1 * powL (2 * (3 * x.1.1) * (x.1.2 + 1) + 1, 3 * x.1.1, x.2)
def kG (x : (ℕ × ℕ) × List Unit) : ℕ :=
  powL (2 * (3 * x.1.1) * (3 * x.1.1 * (x.1.2 + 1) * kg1 x) + 1, 3 * x.1.1, x.2) * kg1 x
def kapL (x : (ℕ × ℕ) × List Unit) : ℕ :=
  (powL (2 * (x.1.2 + 1 + 1) * (kG x + 1) + 1, 3 * x.1.1 + 2, x.2)).size
theorem hk_poly : Poly (fun x : (ℕ × ℕ) × List Unit => x.1.1) :=
  Poly.comp (f := fun y : ℕ × ℕ => y.1) (g := fun x : (ℕ × ℕ) × List Unit => x.1) Poly.fst Poly.fst
theorem hd_poly : Poly (fun x : (ℕ × ℕ) × List Unit => x.1.2) :=
  Poly.comp (f := fun y : ℕ × ℕ => y.2) (g := fun x : (ℕ × ℕ) × List Unit => x.1) Poly.snd Poly.fst
theorem hp_poly : Poly (fun x : (ℕ × ℕ) × List Unit => x.2) := Poly.snd
theorem c_poly (c : ℕ) : Poly (fun _ : (ℕ × ℕ) × List Unit => c) := Automatic.Poly.const c
theorem k3_poly : Poly (fun x : (ℕ × ℕ) × List Unit => 3 * x.1.1) := pmul (c_poly 3) hk_poly
theorem kg1_poly : Poly kg1 := by
  have hB : Poly (fun x : (ℕ × ℕ) × List Unit => 2 * (3 * x.1.1) * (x.1.2 + 1) + 1) :=
    padd (pmul (pmul (c_poly 2) k3_poly) (padd hd_poly (c_poly 1))) (c_poly 1)
  have hP : Poly (fun x : (ℕ × ℕ) × List Unit => powL (2 * (3 * x.1.1) * (x.1.2 + 1) + 1, 3 * x.1.1, x.2)) :=
    Poly.comp powL_poly (Poly.pair hB (Poly.pair k3_poly hp_poly))
  exact pmul k3_poly hP
theorem kG_poly : Poly kG := by
  have hB : Poly (fun x : (ℕ × ℕ) × List Unit =>
      2 * (3 * x.1.1) * (3 * x.1.1 * (x.1.2 + 1) * kg1 x) + 1) :=
    padd (pmul (pmul (c_poly 2) k3_poly) (pmul (pmul k3_poly (padd hd_poly (c_poly 1))) kg1_poly))
      (c_poly 1)
  have hP : Poly (fun x : (ℕ × ℕ) × List Unit =>
      powL (2 * (3 * x.1.1) * (3 * x.1.1 * (x.1.2 + 1) * kg1 x) + 1, 3 * x.1.1, x.2)) :=
    Poly.comp powL_poly (Poly.pair hB (Poly.pair k3_poly hp_poly))
  exact pmul hP kg1_poly
theorem size_poly : Poly Nat.size := by
  have : Nat.size = fun n : ℕ => n.bits.length := by funext n; exact (Nat.size_eq_bits_len n).symm
  rw [this]
  exact Poly.comp Poly.list_length nat_bits_poly
theorem kapL_poly : Poly kapL := by
  have hB : Poly (fun x : (ℕ × ℕ) × List Unit => 2 * (x.1.2 + 1 + 1) * (kG x + 1) + 1) :=
    padd (pmul (pmul (c_poly 2) (padd (padd hd_poly (c_poly 1)) (c_poly 1))) (padd kG_poly (c_poly 1)))
      (c_poly 1)
  have hP : Poly (fun x : (ℕ × ℕ) × List Unit =>
      powL (2 * (x.1.2 + 1 + 1) * (kG x + 1) + 1, 3 * x.1.1 + 2, x.2)) :=
    Poly.comp powL_poly (Poly.pair hB (Poly.pair (padd k3_poly (c_poly 2)) hp_poly))
  exact Poly.comp (f := Nat.size) size_poly hP
theorem kapL_eq (k D : ℕ) (p : List Unit) (h : 3 * k + 2 ≤ p.length) :
    kapL ((k, D), p) = kap k D := by
  unfold kapL kG kg1 kap dpNeed graverBound g1
  have e1 : ∀ m, powL (m, 3 * k, p) = m ^ (3 * k) := fun m => powL_eq (by omega)
  have e2 : ∀ m, powL (m, 3 * k + 2, p) = m ^ (3 * k + 2) := fun m => powL_eq h
  simp only [e1, e2]
def units (w : List Bool) : List Unit := (w ++ w ++ w ++ [false, false]).map (fun _ => ())
theorem units_poly : Poly units := by
  unfold units
  have h1 : Poly (fun w : List Bool => w ++ w) :=
    Poly.comp (f := fun x : List Bool × List Bool => x.1 ++ x.2) Poly.list_append
      (Poly.pair Poly.identity Poly.identity)
  have h2 : Poly (fun w : List Bool => w ++ w ++ w) :=
    Poly.comp (f := fun x : List Bool × List Bool => x.1 ++ x.2) Poly.list_append
      (Poly.pair h1 Poly.identity)
  have h3 : Poly (fun w : List Bool => w ++ w ++ w ++ [false, false]) :=
    Poly.comp (f := fun x : List Bool × List Bool => x.1 ++ x.2) Poly.list_append
      (Poly.pair h2 (Automatic.Poly.const _))
  exact Poly.list_map (f := fun _ _ => ()) (Automatic.Poly.const _) h3
def kf (w : List Bool) : ℕ := kapL ((min (parse w).1 w.length, maxEntryL (parse w)), units w)
theorem kf_poly : Poly kf := by
  unfold kf
  have h1 : Poly (fun w : List Bool => (parse w).1) :=
    Poly.comp (f := fun I : Inst => I.1) Poly.fst parse_poly
  have h2 : Poly (fun w : List Bool => min (parse w).1 w.length) :=
    Poly.comp min_poly (Poly.pair h1 Poly.list_length)
  have h3 : Poly (fun w : List Bool => maxEntryL (parse w)) :=
    Poly.comp (f := maxEntryL) (g := parse) maxEntryL_poly parse_poly
  exact Poly.comp kapL_poly (Poly.pair (Poly.pair h2 h3) units_poly)
theorem kf_enc {K n : ℕ} (Q : BoundedNFold K n) (hK : 0 < K) (hn : 0 < n) :
    kf (encNFold Q) = kap K (maxEntry Q.blocks) := by
  have hKw : K ≤ (encNFold Q).length := by
    have h1 : K ≤ (mList Q.blocks).length := by rw [mList_length]; exact (dims_le hK hn).1
    have h2 := le_encList (mList Q.blocks)
    have h3 : (encList encInt (mList Q.blocks)).length ≤ (encNFold Q).length := by
      unfold encNFold mList; simp only [List.length_append]; omega
    omega
  unfold kf
  rw [parse_enc Q hK hn, maxEntryL_inst]
  show kapL ((min K (encNFold Q).length, _), _) = _
  rw [min_eq_left hKw]
  apply kapL_eq
  simp [units]; omega
end FourBlockIP350.NF.PARSE
namespace FourBlockIP350.NF
open FourBlockIP350.Main OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open scoped BigOperators
theorem encAnsL_poly' : Automatic.Poly encAnsL := by
  have he : encAnsL = fun r : Bool × List ℤ × ℤ =>
      if r.1 then [true] ++ PARSE.encLI r.2.1 ++ PARSE.encI r.2.2 else [false, false] := by
    funext r; unfold encAnsL; rw [PARSE.encLI_eq, PARSE.encI_eq]
  rw [he]
  apply Poly.ite Poly.fst
  · have a1 : Poly (fun r : Bool × List ℤ × ℤ => PARSE.encLI r.2.1) :=
      Poly.comp PARSE.encLI_poly (Poly.comp Poly.fst Poly.snd)
    have a2 : Poly (fun r : Bool × List ℤ × ℤ => PARSE.encI r.2.2) :=
      Poly.comp PARSE.encI_poly (Poly.comp Poly.snd Poly.snd)
    have a0 : Poly (fun r : Bool × List ℤ × ℤ => [true] ++ PARSE.encLI r.2.1) :=
      Poly.comp (f := fun x : List Bool × List Bool => x.1 ++ x.2) Poly.list_append
        (Poly.pair (Automatic.Poly.const _) a1)
    exact Poly.comp (f := fun x : List Bool × List Bool => x.1 ++ x.2) Poly.list_append (Poly.pair a0 a2)
  · exact Automatic.Poly.const _
end FourBlockIP350.NF
namespace FourBlockIP350.NF
open FourBlockIP350.Main OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
theorem parse_exists' : ∃ parse : List Bool → Inst, Automatic.Poly parse ∧
    ∀ (K n : ℕ) (Q : BoundedNFold K n), 0 < K → 0 < n → parse (encNFold Q) = instData Q :=
  ⟨PARSE.parse, PARSE.parse_poly, fun _ _ Q hK hn => PARSE.parse_enc Q hK hn⟩
theorem kf_exists' : ∃ kf : List Bool → ℕ, Automatic.Poly kf ∧
    ∀ (K n : ℕ) (Q : BoundedNFold K n), 0 < K → 0 < n →
      kf (encNFold Q) = kap K (maxEntry Q.blocks) :=
  ⟨PARSE.kf, PARSE.kf_poly, fun _ _ Q hK hn => PARSE.kf_enc Q hK hn⟩
end FourBlockIP350.NF


