-- Prove2me | solution 1 for STOC2027BoolCSP.Approximation.lemma_7_2_score_factor_machine
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T19:43:47.530798+00:00
-- url     : https://prove2.me/submissions/526ae83b-4168-4169-a9c3-f6bf2e7c560b

import Theorems.hex_ca.hex_ed.Thm_STOC2027BoolCSP_Approximation_Raw_factor_polytime
import Theorems.hex_f9.hex_7f.Thm_STOC2027BoolCSP_Approximation_det_machine_of_polytime
import Definitions.hex_83.hex_39.Def_BuhaiPapers_Background_PolyTime_Rat
import Definitions.hex_67.hex_82.Def_BuhaiPapers_Background_PolyTime_Lists
import Definitions.hex_4c.hex_2a.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_PolyTime
import Definitions.hex_5b.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_List
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Definitions.hex_24.hex_7e.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_Binary
import Definitions.hex_5b.hex_bd.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Iteration
import Definitions.hex_00.hex_a0.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Plain

/-! Codecs (adapted from the parse worker's Sol_parse.lean) -/

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
open STOC2027BoolCSP.Approximation

namespace FMach.Codec

def leadTrue (u : List Bool) : ℕ := (u.takeWhile id).length

def ltStep (s : Bool × ℕ) (b : Bool) : Bool × ℕ := if s.1 && b then (true, s.2 + 1) else (false, s.2)

lemma foldl_ltStep_false (u : List Bool) (c : ℕ) : u.foldl ltStep (false, c) = (false, c) := by
  induction u with
  | nil => rfl
  | cons b u ih => simp [ltStep, ih]

lemma foldl_ltStep (u : List Bool) (c : ℕ) : u.foldl ltStep (true, c) = ((u.all id), c + leadTrue u) := by
  induction u generalizing c with
  | nil => simp [leadTrue]
  | cons b u ih =>
    cases b
    · simp [ltStep, foldl_ltStep_false, leadTrue]
    · simp only [List.foldl_cons, ltStep, Bool.and_self, if_true, ih, leadTrue, List.takeWhile_cons,
        id_eq, List.length_cons, List.all_cons, Bool.true_and]
      simp; omega

lemma leadTrue_eq (u : List Bool) : leadTrue u = (u.foldl ltStep (true, 0)).2 := by
  rw [foldl_ltStep]; simp

theorem leadTrue_pt : ComputableTidilyInPolyTime leadTrue encBits encUnary := by
  have hstep : ComputableTidilyInPolyTime (fun p : (Bool × ℕ) × Bool => ltStep p.1 p.2)
      (encPair (encPair encBool encUnary) encBool) (encPair encBool encUnary) := by
    unfold ltStep; fun_prop
  have h := foldl_of_bounded_growth (encA := encBool) (encL := encBits) (list := fun u : List Bool => u)
    (init := fun _ => ((true, 0) : Bool × ℕ)) id' (const _) hstep (growth := 1) (by
      intro s b
      unfold ltStep
      split_ifs <;> simp [encUnary_apply])
  have h2 := (snd encBool encUnary).comp h
  simpa [Function.comp_def, ← leadTrue_eq] using h2

@[fun_prop]
theorem leadTrue_pt' {γ : Type} {encIn : γ ↪ List Bool} {f : γ → List Bool}
    (hf : ComputableTidilyInPolyTime f encIn encBits) :
    ComputableTidilyInPolyTime (fun a => leadTrue (f a)) encIn encUnary := leadTrue_pt.comp hf

@[fun_prop]
theorem bitsDrop' {γ : Type} {encIn : γ ↪ List Bool} {f : γ → List Bool} {c : γ → ℕ}
    (hf : ComputableTidilyInPolyTime f encIn encBits) (hc : ComputableTidilyInPolyTime c encIn encUnary) :
    ComputableTidilyInPolyTime (fun a => (f a).drop (c a)) encIn encBits :=
  (dropUnary (encA := encBool) (encL := encBits)).comp (hf.prod hc)

@[fun_prop]
theorem bitsTake' {γ : Type} {encIn : γ ↪ List Bool} {f : γ → List Bool} {c : γ → ℕ}
    (hf : ComputableTidilyInPolyTime f encIn encBits) (hc : ComputableTidilyInPolyTime c encIn encUnary) :
    ComputableTidilyInPolyTime (fun a => (f a).take (c a)) encIn encBits :=
  listToBits.comp (listTakeWithInput (bitsToList.comp hf) hc)

@[fun_prop]
theorem ofBits' {γ : Type} {encIn : γ ↪ List Bool} {f : γ → List Bool}
    (hf : ComputableTidilyInPolyTime f encIn encBits) :
    ComputableTidilyInPolyTime (fun a => ofBits (f a)) encIn encNat := bitsToNat.comp hf

/-- Read one `natCode` from the front of a word: its value and the remaining word. -/
def readNat (w : List Bool) : ℕ × List Bool :=
  (ofBits ((w.drop (leadTrue w + 1)).take (leadTrue w)), w.drop (2 * leadTrue w + 1))

theorem readNat_pt : ComputableTidilyInPolyTime readNat encBits (encPair encNat encBits) := by
  unfold readNat
  fun_prop


lemma ofBits_bits' (a : ℕ) : ofBits a.bits = a := Nat.foldr_bit_bits a

lemma natCode_eq (a : ℕ) : natCode a = List.replicate a.bits.length true ++ false :: a.bits := by
  simp [natCode, unaryCode]

lemma leadTrue_replicate (k : ℕ) (rest : List Bool) :
    leadTrue (List.replicate k true ++ false :: rest) = k := by
  unfold leadTrue
  induction k with
  | zero => simp
  | succ k ih => simp [List.replicate_succ]

lemma leadTrue_unaryCode (k : ℕ) (rest : List Bool) : leadTrue (unaryCode k ++ rest) = k := by
  simpa [unaryCode] using leadTrue_replicate k rest

lemma leadTrue_natCode (a : ℕ) (rest : List Bool) : leadTrue (natCode a ++ rest) = a.bits.length := by
  rw [natCode_eq]; simpa using leadTrue_replicate a.bits.length (a.bits ++ rest)

theorem readNat_natCode (a : ℕ) (rest : List Bool) : readNat (natCode a ++ rest) = (a, rest) := by
  unfold readNat
  simp only [leadTrue_natCode]
  rw [natCode_eq]
  have h1 : (List.replicate a.bits.length true ++ false :: a.bits ++ rest).drop
      (2 * a.bits.length + 1) = rest := by
    apply List.drop_left'
    simp; omega
  have h2 : ((List.replicate a.bits.length true ++ false :: a.bits ++ rest).drop
      (a.bits.length + 1)).take a.bits.length = a.bits := by
    rw [show List.replicate a.bits.length true ++ false :: a.bits ++ rest =
      (List.replicate a.bits.length true ++ [false]) ++ (a.bits ++ rest) by simp]
    rw [List.drop_left' (by simp)]
    simp
  rw [h1, h2, ofBits_bits']

lemma natCode_length (a : ℕ) : (natCode a).length = 2 * a.bits.length + 1 := by
  simp [natCode, unaryCode]; omega

lemma bits_ofBits_length_le (w : List Bool) : (ofBits w).bits.length ≤ w.length := by
  rw [bits_ofBits]
  exact (List.rdropWhile_prefix (p := fun b => !b) (l := w)).length_le

/-- Size facts for `readNat`: the value has at most `leadTrue` bits and the rest is the suffix after
`2 * leadTrue + 1` bits. -/
lemma readNat_fst_bits_le (w : List Bool) :
    (readNat w).1.bits.length ≤ min (leadTrue w) (w.length - (leadTrue w + 1)) := by
  unfold readNat
  have := bits_ofBits_length_le ((w.drop (leadTrue w + 1)).take (leadTrue w))
  simp only [List.length_take, List.length_drop] at this
  omega

lemma readNat_snd (w : List Bool) : (readNat w).2 = w.drop (2 * leadTrue w + 1) := rfl

lemma readNat_suffix (w : List Bool) : (readNat w).2 <:+ w := List.drop_suffix _ _

lemma readNat_size (w : List Bool) :
    2 * (readNat w).1.bits.length + 1 + (readNat w).2.length ≤ w.length + 1 := by
  have h := readNat_fst_bits_le w
  rw [readNat_snd, List.length_drop]
  omega

/-- The rational with sign bit `s`, absolute numerator `a` and denominator `d`. -/
def ratOf (s : Bool) (a d : ℕ) : ℚ := (if s then -(a : ℚ) else (a : ℚ)) / (d : ℚ)

theorem ratOf_pt : ComputableTidilyInPolyTime (fun p : Bool × ℕ × ℕ => ratOf p.1 p.2.1 p.2.2)
    (encPair encBool (encPair encNat encNat)) Encoding.encRat := by
  unfold ratOf
  apply ComputableInPolyTime.tidy
  fun_prop

/-- Read one `ratCode` (sign bit, natCode of `|num|`, natCode of `den`). -/
def readRat (w : List Bool) : ℚ × List Bool :=
  (ratOf ((w.take 1).any id) (readNat (w.drop 1)).1 (readNat (readNat (w.drop 1)).2).1,
    (readNat (readNat (w.drop 1)).2).2)

theorem readRat_pt : ComputableTidilyInPolyTime readRat encBits (encPair Encoding.encRat encBits) := by
  unfold readRat
  have h1 : ComputableTidilyInPolyTime (fun w : List Bool => (w.take 1).any id) encBits encBool := by
    fun_prop
  have h2 : ComputableTidilyInPolyTime (fun w : List Bool => readNat (w.drop 1)) encBits
      (encPair encNat encBits) := readNat_pt.comp (by fun_prop)
  have h3 : ComputableTidilyInPolyTime (fun w : List Bool => readNat (readNat (w.drop 1)).2) encBits
      (encPair encNat encBits) := readNat_pt.comp ((snd _ _).comp h2)
  have hq := ratOf_pt.comp (h1.prod (((fst _ _).comp h2).prod ((fst _ _).comp h3)))
  exact hq.prod ((snd _ _).comp h3)

theorem readRat_ratCode (q : ℚ) (rest : List Bool) : readRat (ratCode q ++ rest) = (q, rest) := by
  unfold readRat
  simp only [ratCode, intCode, List.cons_append, List.append_assoc, List.take_succ_cons, List.take_zero,
    List.any_cons, List.any_nil, id_eq, Bool.or_false, List.drop_succ_cons, List.drop_zero,
    readNat_natCode]
  refine Prod.ext ?_ rfl
  unfold ratOf
  conv_rhs => rw [← Rat.num_div_den q]
  congr 1
  by_cases h : q.num < 0
  · simp [h]
    rw [abs_of_neg (by exact_mod_cast h), neg_neg]
  · simp [h]
    exact Rat.num_nonneg.mp (by omega)


theorem encRat_length (q : ℚ) :
    (Encoding.encRat q).length = 2 * (q.num.natAbs.bits.length + 1) + 1 + q.den.bits.length := by
  have : Encoding.encRat q = Encoding.frame (decide (q.num < 0) :: q.num.natAbs.bits) ++ q.den.bits := rfl
  rw [this]
  simp [Encoding.frame]
  ring

theorem intDivNat_bounds (z : ℤ) (d : ℕ) :
    ((z : ℚ) / (d : ℚ)).num.natAbs ≤ z.natAbs ∧ ((z : ℚ) / (d : ℚ)).den ≤ max d 1 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  have hd' : (d : ℤ) ≠ 0 := by exact_mod_cast hd.ne'
  have e : (z : ℚ) / (d : ℚ) = Rat.divInt z d := by rw [Rat.divInt_eq_div]; simp
  rw [e]
  constructor
  · rcases eq_or_ne z 0 with rfl | hz
    · simp
    exact Nat.le_of_dvd (Int.natAbs_pos.mpr hz) (Int.natAbs_dvd_natAbs.mpr (Rat.num_dvd z hd'))
  · have := Rat.den_dvd z d
    have h2 : (Rat.divInt z d).den ∣ d := by exact_mod_cast this
    exact (Nat.le_of_dvd hd h2).trans (le_max_left _ _)

lemma bits_length_mono {a b : ℕ} (h : a ≤ b) : a.bits.length ≤ b.bits.length := by
  rw [Nat.size_eq_bits_len, Nat.size_eq_bits_len]; exact Nat.size_le_size h

theorem ratOf_bounds (s : Bool) (a d : ℕ) :
    (ratOf s a d).num.natAbs ≤ a ∧ (ratOf s a d).den ≤ max d 1 := by
  have e : ratOf s a d = (((if s then -(a : ℤ) else (a : ℤ)) : ℤ) : ℚ) / (d : ℚ) := by
    unfold ratOf; split <;> simp
  rw [e]
  have := intDivNat_bounds (if s then -(a : ℤ) else (a : ℤ)) d
  cases s <;> simpa using this

lemma readRat_suffix (w : List Bool) : (readRat w).2 <:+ w :=
  ((readNat_suffix _).trans (readNat_suffix _)).trans (List.drop_suffix _ _)

theorem readRat_size (w : List Bool) : (Encoding.encRat (readRat w).1).length ≤ 3 * w.length + 4 := by
  rw [encRat_length]
  obtain ⟨h1, h2⟩ := ratOf_bounds ((w.take 1).any id) (readNat (w.drop 1)).1
    (readNat (readNat (w.drop 1)).2).1
  have hb1 := bits_length_mono h1
  have hb2 := bits_length_mono h2
  have ha := readNat_fst_bits_le (w.drop 1)
  have hd := readNat_fst_bits_le (readNat (w.drop 1)).2
  have hs := (readNat_suffix (w.drop 1)).length_le
  have hmax : (max (readNat (readNat (w.drop 1)).2).1 1).bits.length ≤
      (readNat (readNat (w.drop 1)).2).1.bits.length + 1 := by
    rcases le_total (readNat (readNat (w.drop 1)).2).1 1 with h | h
    · rw [max_eq_right h]; simp
    · rw [max_eq_left h]; omega
  simp only [readRat, List.length_drop] at *
  omega

theorem unaryCode_pt : ComputableTidilyInPolyTime unaryCode encUnary encBits := by
  unfold unaryCode
  have h : ComputableTidilyInPolyTime (fun n : ℕ => List.replicate n true) encUnary encBits :=
    id'.of_enc_eq (fun _ => rfl)
  exact bitsAppend h (const _)

theorem natCode_pt : ComputableTidilyInPolyTime natCode encNat encBits := by
  unfold natCode
  have hb : ComputableTidilyInPolyTime (fun x : ℕ => Nat.bits x) encNat encBits :=
    id'.of_enc_eq (fun _ => rfl)
  exact bitsAppend (unaryCode_pt.comp (length_bits.comp hb)) hb

@[fun_prop]
theorem natCode_pt' {γ : Type} {encIn : γ ↪ List Bool} {f : γ → ℕ}
    (hf : ComputableTidilyInPolyTime f encIn encNat) :
    ComputableTidilyInPolyTime (fun a => natCode (f a)) encIn encBits := natCode_pt.comp hf

theorem intCode_pt : ComputableTidilyInPolyTime intCode encIntBin encBits := by
  unfold intCode
  exact bitsCons intBin_isNeg (natCode_pt.comp intBin_natAbs)

@[fun_prop]
theorem intCode_pt' {γ : Type} {encIn : γ ↪ List Bool} {f : γ → ℤ}
    (hf : ComputableTidilyInPolyTime f encIn encIntBin) :
    ComputableTidilyInPolyTime (fun a => intCode (f a)) encIn encBits := intCode_pt.comp hf

theorem ratCode_pt : ComputableTidilyInPolyTime ratCode Encoding.encRat encBits := by
  unfold ratCode
  exact bitsAppend (intCode_pt.comp (ComputableInPolyTime.rat_num.tidy))
    (natCode_pt.comp (ComputableInPolyTime.rat_den.tidy))

@[fun_prop]
theorem ratCode_pt' {γ : Type} {encIn : γ ↪ List Bool} {f : γ → ℚ}
    (hf : ComputableTidilyInPolyTime f encIn Encoding.encRat) :
    ComputableTidilyInPolyTime (fun a => ratCode (f a)) encIn encBits := ratCode_pt.comp hf

/-- Plain-layer form of the ratCode writer. -/
theorem ratCode_polytime : ComputableInPolyTime ratCode Encoding.encRat encBits :=
  ComputableInPolyTime.of_tidy ratCode_pt

/-- Plain-layer form of the unary-code reader: `leadTrue (unaryCode b ++ rest) = b`. -/
theorem leadTrue_polytime : ComputableInPolyTime leadTrue encBits encUnary :=
  ComputableInPolyTime.of_tidy leadTrue_pt


end FMach.Codec


open Turing.MultiTapeTM
open STOC2027BoolCSP.Approximation STOC2027BoolCSP.Approximation.Raw

namespace FMach
open Codec

/-! ### Reading the matrix entries -/

def rStep (s : List Bool × List ℚ) : List Bool × List ℚ :=
  ((readRat s.1).2, s.2 ++ [(readRat s.1).1])

abbrev encRS : List Bool × List ℚ ↪ List Bool := encPair encBits (encList Encoding.encRat)

theorem rStep_pt : ComputableTidilyInPolyTime rStep encRS encRS := by
  unfold rStep
  have h := readRat_pt.comp (ComputableTidilyInPolyTime.fst encBits (encList Encoding.encRat))
  exact ((ComputableTidilyInPolyTime.snd _ _).comp h).prod
    (ComputableTidilyInPolyTime.listAppend' (ComputableTidilyInPolyTime.snd _ _)
      (ComputableTidilyInPolyTime.cons' ((ComputableTidilyInPolyTime.fst _ _).comp h)
        (ComputableTidilyInPolyTime.const [])))

theorem iterate_rStep (l : List ℚ) (rest : List Bool) (acc : List ℚ) :
    rStep^[l.length] (l.flatMap ratCode ++ rest, acc) = (rest, acc ++ l) := by
  induction l generalizing acc with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons, Function.iterate_succ_apply, List.flatMap_cons, List.append_assoc]
    simp only [rStep, readRat_ratCode]
    rw [ih]; simp

def rows (N : ℕ) (flat : List ℚ) : RawMat :=
  (List.range N).map fun i => (flat.drop (i * N)).take N

def parseIn (w : List Bool) : RawMat × ℚ :=
  (rows (leadTrue w) (rStep^[leadTrue w * leadTrue w] (w.drop (leadTrue w + 1), [])).2,
    (readRat (rStep^[leadTrue w * leadTrue w] (w.drop (leadTrue w + 1), [])).1).1)

theorem leadTrue_le (w : List Bool) : leadTrue w ≤ w.length := by
  unfold leadTrue; exact (List.takeWhile_sublist _).length_le

theorem iter_pt : ComputableInPolyTime
    (fun w : List Bool => rStep^[leadTrue w * leadTrue w] (w.drop (leadTrue w + 1), [])) encBits encRS := by
  have hc : ComputableInPolyTime (fun w : List Bool => leadTrue w * leadTrue w) encBits encUnary :=
    .of_tidy (by fun_prop)
  have hi : ComputableInPolyTime (fun w : List Bool => ((w.drop (leadTrue w + 1), []) : List Bool × List ℚ))
      encBits encRS := .of_tidy (by fun_prop)
  refine (ComputableInPolyTime.iterate_spec hc hi (.of_tidy rStep_pt)
    (fun w i st => st.1 <:+ w ∧ (encList Encoding.encRat st.2).length ≤ i * (6 * w.length + 9))
    (fun w => ⟨List.drop_suffix _ _, by simp⟩) ?_
    (size := fun w => 2 * w.length + 1 + w.length * w.length * (6 * w.length + 9)) ?_ ?_).1
  · intro w i st _ ⟨h1, h2⟩
    refine ⟨(readRat_suffix _).trans h1, ?_⟩
    have h3 := readRat_size st.1
    have h4 := h1.length_le
    simp only [rStep, length_encList, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil] at h2 ⊢
    have := Nat.add_one_mul i (6 * w.length + 9)
    omega
  · have hs : PolyBounded (fun w : List Bool => (encBits w).length) (fun w => w.length) := .self
    exact (((PolyBounded.const 2).mul hs).add (.const 1)).add
      ((hs.mul hs).mul (((PolyBounded.const 6).mul hs).add (.const 9)))
  · intro w i st hi ⟨h1, h2⟩
    have hN := leadTrue_le w
    have hcnt : i ≤ w.length * w.length := hi.trans (Nat.mul_le_mul hN hN)
    have h4 := h1.length_le
    have : i * (6 * w.length + 9) ≤ w.length * w.length * (6 * w.length + 9) :=
      Nat.mul_le_mul_right _ hcnt
    simp only [encRS, length_encPair, encBits_apply]
    omega

theorem parseIn_pt : ComputableInPolyTime parseIn encBits (encPair encRawMat Encoding.encRat) := by
  have hN : ComputableInPolyTime (fun w : List Bool => leadTrue w) encBits encUnary := .of_tidy (by fun_prop)
  have hrows : ComputableInPolyTime (fun p : ℕ × List ℚ => rows p.1 p.2)
      (encPair encUnary (encList Encoding.encRat)) encRawMat := by
    unfold rows encRawMat
    apply ComputableInPolyTime.of_tidy
    fun_prop
  have hrr : ComputableInPolyTime (fun p : List Bool × List ℚ => (readRat p.1).1) encRS Encoding.encRat :=
    .of_tidy ((ComputableTidilyInPolyTime.fst _ _).comp (readRat_pt.comp (ComputableTidilyInPolyTime.fst _ _)))
  unfold parseIn
  exact (hrows.comp (hN.prod ((ComputableInPolyTime.snd _ _).comp iter_pt))).prod (hrr.comp iter_pt)

/-! ### Writing the output -/

def outCode (M : RawMat) : List Bool := unaryCode M.length ++ M.flatMap fun r => r.flatMap ratCode

theorem outCode_pt : ComputableInPolyTime outCode encRawMat encBits := by
  unfold outCode encRawMat
  apply ComputableInPolyTime.of_tidy
  refine ComputableTidilyInPolyTime.bitsAppend (unaryCode_pt.comp (by fun_prop)) ?_
  refine ComputableTidilyInPolyTime.flatMapToBitsWithInput (f := fun _ (r : List ℚ) => r.flatMap ratCode)
    ComputableTidilyInPolyTime.id' ?_
  exact ComputableTidilyInPolyTime.flatMapToBitsWithInput (f := fun _ q => ratCode q)
    (ComputableTidilyInPolyTime.snd _ _) (ratCode_pt.comp (ComputableTidilyInPolyTime.snd _ _))

theorem outCode_rawMat {N : ℕ} (A : Matrix (Fin N) (Fin N) ℚ) : outCode (rawMat A) = sqMatCode A := by
  simp [outCode, sqMatCode, rawMat, List.ofFn_eq_map, List.flatMap_map]

theorem eval_mono (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : p.eval a ≤ p.eval b := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h i)

/-! ### Parsing the code of a square matrix -/

theorem rows_flatten {α : Type} (N : ℕ) (R : List (List α)) (hR : ∀ r ∈ R, r.length = N) (i : ℕ)
    (hi : i < R.length) : (R.flatten.drop (i * N)).take N = R[i] := by
  induction R generalizing i with
  | nil => simp at hi
  | cons r R ih =>
    have hr : r.length = N := hR r (by simp)
    rcases i with _ | i
    · simp [List.take_append_of_le_length (le_of_eq hr.symm), hr, List.take_of_length_le]
    · rw [List.flatten_cons, show (i + 1) * N = N + i * N by ring, ← List.drop_drop,
        List.drop_append_of_le_length (le_of_eq hr.symm)]
      simp only [← hr, List.drop_length, List.nil_append]
      rw [hr]
      simpa using ih (fun r' hr' => hR r' (by simp [hr'])) i (by simpa using hi)

theorem parseIn_code {N : ℕ} (B : Matrix (Fin N) (Fin N) ℚ) (μ : ℚ) :
    parseIn (sqMatCode B ++ ratCode μ) = (rawMat B, μ) := by
  set R : List (List ℚ) := rawMat B with hRdef
  have hRlen : ∀ r ∈ R, r.length = N := by
    intro r hr; simp [hRdef, rawMat] at hr; obtain ⟨i, rfl⟩ := hr; simp
  have hflat : (List.finRange N).flatMap (fun i => (List.finRange N).flatMap fun j => ratCode (B i j)) =
      R.flatten.flatMap ratCode := by
    simp [hRdef, rawMat, List.ofFn_eq_map, List.flatMap_map, List.flatten_eq_flatMap, List.flatMap_assoc]
  have hlenF : R.flatten.length = N * N := by
    simp [hRdef, rawMat, List.sum_ofFn]
  have hw : sqMatCode B ++ ratCode μ = unaryCode N ++ (R.flatten.flatMap ratCode ++ ratCode μ) := by
    simp [sqMatCode, hflat]
  have hlt : leadTrue (sqMatCode B ++ ratCode μ) = N := by rw [hw, leadTrue_unaryCode]
  have hdrop : (sqMatCode B ++ ratCode μ).drop (N + 1) = R.flatten.flatMap ratCode ++ ratCode μ := by
    rw [hw]; apply List.drop_left'; simp [unaryCode]
  have hit : rStep^[N * N] (R.flatten.flatMap ratCode ++ ratCode μ, []) = (ratCode μ, R.flatten) := by
    have := iterate_rStep R.flatten (ratCode μ) []
    rw [hlenF] at this; simpa using this
  unfold parseIn
  rw [hlt, hdrop, hit]
  have hμ := readRat_ratCode μ []
  simp only [List.append_nil] at hμ
  rw [hμ]
  refine Prod.ext ?_ rfl
  show rows N R.flatten = R
  have hRl : R.length = N := by simp [hRdef, rawMat]
  apply List.ext_getElem
  · simp [rows, hRl]
  · intro i h1 h2
    simp only [rows, List.getElem_map, List.getElem_range]
    exact rows_flatten N R hRlen i h2

end FMach

open FMach in
theorem solution (k : ℕ) (hk : 5 ≤ k) :
    ∃ (Mach : CoinMachine) (P : Polynomial ℕ), ∀ (N : ℕ) (B : Matrix (Fin N) (Fin N) ℚ),
      (ratToReal B).PosSemidef → (∀ i, B i i = 1) → ∀ μ : ℚ, 0 < μ → μ ≤ 1 →
        Mach.HaltsWithin (sqMatCode B ++ ratCode μ) []
          (P.eval (1 + (sqMatCode B ++ ratCode μ).length + precBits μ))
          (sqMatCode (scoreFactor k N B μ)) := by
  obtain ⟨f, hf, hspec⟩ := Raw.factor_polytime k hk
  have hF : ComputableInPolyTime (fun w => outCode (f (parseIn w))) (Function.Embedding.refl _)
      (Function.Embedding.refl _) :=
    outCode_pt.comp (hf.comp parseIn_pt)
  obtain ⟨M, p, hM⟩ := det_machine_of_polytime _ hF
  refine ⟨M, p, fun N B hB hd μ hμ hμ1 => ?_⟩
  have h := hM (sqMatCode B ++ ratCode μ)
  rw [parseIn_code, hspec N B hB hd μ hμ hμ1, outCode_rawMat] at h
  obtain ⟨s, c, hs, h1, h2, h3⟩ := h
  refine ⟨s, c, hs.trans ?_, h1, h2, h3⟩
  exact eval_mono p (by omega)
