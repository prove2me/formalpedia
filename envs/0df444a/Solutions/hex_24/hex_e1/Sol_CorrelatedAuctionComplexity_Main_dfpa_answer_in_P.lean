-- Prove2me | solution 1 for CorrelatedAuctionComplexity.Main.dfpa_answer_in_P
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T17:28:45.72855+00:00
-- url     : https://prove2.me/submissions/e51e2cc0-923b-4f49-afab-cc7f43d5868c

import Definitions.hex_25.hex_a8.Def_CorrelatedAuctionComplexity_Main_MemL
import Definitions.hex_f6.hex_56.Def_LinearChoresCLS_LinearNashCodec
import Theorems.hex_09.hex_07.Thm_CorrelatedAuctionComplexity_Main_MemL_valid_check
import Theorems.hex_7b.hex_fc.Thm_CorrelatedAuctionComplexity_Main_MemL_UL_poly
import Theorems.hex_12.hex_5d.Thm_CorrelatedAuctionComplexity_Main_MemL_uQ_eq
import Theorems.hex_a6.hex_db.Thm_CorrelatedAuctionComplexity_Main_MemL_decode_bridge
import Theorems.hex_26.hex_de.Thm_CorrelatedAuctionComplexity_Main_MemL_decode_profile
import Theorems.hex_98.hex_f0.Thm_NetworkEquilibriumCLS_checkLang_mem_P_of_clib
set_option autoImplicit false
namespace CorrelatedAuctionComplexity.Main.CKCodec
open Turing.MultiTapeTM
theorem natBits_eq (n : ℕ) : natBits n = n.bits := by
  unfold natBits
  rw [Nat.digits_two_eq_bits, List.map_map]
  conv_rhs => rw [← List.map_id n.bits]
  apply List.map_congr_left
  intro b _
  cases b <;> simp
theorem bitsNat_eq (s : Bits) : bitsNat s = ofBits s := by
  unfold bitsNat ofBits
  induction s with
  | nil => rfl
  | cons b s ih =>
    simp only [List.foldr_cons, ih]
    cases b <;> simp [Nat.bit] <;> omega
theorem encodeNat_eq (n : ℕ) :
    encodeNat n = List.replicate n.bits.length true ++ false :: n.bits := by
  simp [encodeNat, natBits_eq]
theorem natBits_poly : ComputableTidilyInPolyTime natBits encNat encBits := by
  have : natBits = Nat.bits := funext natBits_eq
  rw [this]; exact ComputableTidilyInPolyTime.natBits
theorem encodeNat_poly : ComputableTidilyInPolyTime encodeNat encNat encBits := by
  have : encodeNat = fun n => List.replicate n.bits.length true ++ false :: n.bits :=
    funext encodeNat_eq
  rw [this]
  have hb := ComputableTidilyInPolyTime.natBits
  have hl : ComputableTidilyInPolyTime (fun n : ℕ => n.bits.length) encNat encUnary :=
    ComputableTidilyInPolyTime.length_bits.comp hb
  have hr : ComputableTidilyInPolyTime (fun n : ℕ => List.replicate n.bits.length true)
      encNat encBits :=
    ComputableTidilyInPolyTime.listToBits.comp
      (ComputableTidilyInPolyTime.replicate hl (ComputableTidilyInPolyTime.const true))
  exact ComputableTidilyInPolyTime.bitsAppend hr
    (ComputableTidilyInPolyTime.bitsCons (ComputableTidilyInPolyTime.const false) hb)
theorem pack_poly : ComputableTidilyInPolyTime pack (encList encNat) encBits := by
  have : pack = fun ns : List ℕ => ns.flatMap (fun n => encodeNat n) := rfl
  rw [this]
  exact ComputableTidilyInPolyTime.flatMapToBitsWithInput (list := fun ns => ns)
    (ComputableTidilyInPolyTime.id') (encodeNat_poly.comp (ComputableTidilyInPolyTime.snd _ _))
theorem pack_poly' : ComputableInPolyTime pack (encList encNat) encBits := .of_tidy pack_poly
theorem prefixLength_replicate (m : ℕ) (t : Bits) :
    prefixLength (List.replicate m true ++ false :: t) = some (m, t) := by
  induction m with
  | zero => rfl
  | succ m ih => simp [List.replicate_succ, prefixLength, ih]
theorem readNat_encodeNat (n : ℕ) (rest : Bits) :
    readNat (encodeNat n ++ rest) = some (n, rest) := by
  have hb : ofBits n.bits = n := LinearChoresCLS.Codec.ofBits_bits n
  simp only [readNat, encodeNat_eq, List.append_assoc, List.cons_append, prefixLength_replicate]
  simp [List.take_left', List.drop_left', bitsNat_eq, hb, natBits_eq]
theorem encodeNat_ne_nil (n : ℕ) : encodeNat n ≠ [] := by
  rw [encodeNat_eq]; simp
theorem length_le_length_pack (ns : List ℕ) : ns.length ≤ (pack ns).length := by
  induction ns with
  | nil => simp
  | cons n ns ih =>
    have h1 : 1 ≤ (encodeNat n).length := List.length_pos_iff.mpr (encodeNat_ne_nil n)
    simp only [pack, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
    omega
theorem unpackAux_pack (ns : List ℕ) : ∀ fuel, ns.length ≤ fuel →
    unpackAux fuel (pack ns) = some ns := by
  induction ns with
  | nil => intro fuel _; cases fuel <;> simp [unpackAux, pack]
  | cons n ns ih =>
    intro fuel hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp at hf; omega⟩
    have hp : pack (n :: ns) = encodeNat n ++ pack ns := by simp [pack]
    have hne : encodeNat n ++ pack ns ≠ [] := by simp [encodeNat_ne_nil]
    rw [hp]
    simp only [unpackAux, hne, if_false, readNat_encodeNat]
    simp only [List.length_cons] at hf
    simp [ih f (by omega)]
theorem unpack_pack (ns : List ℕ) : unpack (pack ns) = some ns :=
  unpackAux_pack ns _ (length_le_length_pack ns)
def kOf (x : Bits) (i : ℕ) : ℕ := (x.drop i).idxOf false
def bodyOf (x : Bits) (i : ℕ) : Bits := (x.drop (i + kOf x i + 1)).take (kOf x i)
def validAt (x : Bits) (i : ℕ) : Bool :=
  decide (kOf x i < (x.drop i).length) && decide (kOf x i ≤ (x.drop (i + kOf x i + 1)).length) &&
    decide ((ofBits (bodyOf x i)).bits = bodyOf x i)
abbrev St := ℕ × (List ℕ × Bool)
abbrev encSt : St ↪ List Bool := encPair encUnary (encPair (encList encNat) encBool)
def stepU (x : Bits) (st : St) : St :=
  if st.2.2 && decide (st.1 < x.length) then
    (if validAt x st.1 then (st.1 + 2 * kOf x st.1 + 1, (ofBits (bodyOf x st.1) :: st.2.1, true))
      else (st.1, (st.2.1, false)))
  else st
def finU (x : Bits) : St := (stepU x)^[x.length] (0, ([], true))
def finOut (x : Bits) (st : St) : Option (List ℕ) :=
  if st.2.2 && decide (x.length ≤ st.1) then some st.2.1.reverse else none
theorem prefixLength_eq (s : Bits) : prefixLength s =
    if s.idxOf false < s.length then some (s.idxOf false, s.drop (s.idxOf false + 1)) else none := by
  induction s with
  | nil => simp [prefixLength]
  | cons b s ih =>
    cases b
    · simp [prefixLength]
    · simp only [prefixLength, ih, List.idxOf_cons, List.length_cons]
      split_ifs with h1 h2 h2 <;> simp_all <;> omega
theorem readNat_drop (x : Bits) (i : ℕ) :
    readNat (x.drop i) = if validAt x i then
      some (ofBits (bodyOf x i), x.drop (i + 2 * kOf x i + 1)) else none := by
  have ht : (x.drop i).drop (kOf x i + 1) = x.drop (i + kOf x i + 1) := by
    rw [List.drop_drop]; (try congr 1); (try omega)
  have hrest : (x.drop (i + kOf x i + 1)).drop (kOf x i) = x.drop (i + 2 * kOf x i + 1) := by
    rw [List.drop_drop]; (try congr 1); (try omega)
  have hk : (x.drop i).idxOf false = kOf x i := rfl
  unfold readNat
  rw [prefixLength_eq, hk, ht]
  by_cases h1 : kOf x i < (x.drop i).length
  · rw [if_pos h1]
    simp only [Option.bind_eq_bind, Option.bind_some]
    by_cases h2 : kOf x i ≤ (x.drop (i + kOf x i + 1)).length
    · rw [if_pos h2]
      simp only [bitsNat_eq, natBits_eq, hrest]
      by_cases h3 : (ofBits (bodyOf x i)).bits = bodyOf x i
      · have hv : validAt x i = true := by simp only [validAt, h1, h2, h3, decide_true, Bool.and_self]
        rw [if_pos hv]
        unfold bodyOf at h3
        simp [h3, bodyOf]
      · have hv : validAt x i = false := by simp only [validAt, h3, decide_false, Bool.and_false]
        rw [hv]
        unfold bodyOf at h3
        simp [h3]
    · rw [if_neg h2]
      have hv : validAt x i = false := by simp only [validAt, h2, decide_false, Bool.and_false, Bool.false_and]
      rw [hv]; rfl
  · rw [if_neg h1]
    have hv : validAt x i = false := by simp only [validAt, h1, decide_false, Bool.and_false, Bool.false_and]
    rw [hv]; rfl
theorem stepU_false (x : Bits) (i : ℕ) (acc : List ℕ) :
    stepU x (i, (acc, false)) = (i, (acc, false)) := by simp [stepU]
theorem iter_false (x : Bits) (n i : ℕ) (acc : List ℕ) :
    (stepU x)^[n] (i, (acc, false)) = (i, (acc, false)) :=
  Function.iterate_fixed (stepU_false x i acc) n
theorem iter_spec (x : Bits) (fuel : ℕ) : ∀ (i : ℕ) (acc : List ℕ),
    finOut x ((stepU x)^[fuel] (i, (acc, true))) =
      (unpackAux fuel (x.drop i)).map (fun ns => acc.reverse ++ ns) := by
  induction fuel with
  | zero =>
    intro i acc
    simp only [Function.iterate_zero, id, finOut, unpackAux, List.drop_eq_nil_iff, Bool.true_and]
    by_cases h : x.length ≤ i <;> simp [h]
  | succ fuel ih =>
    intro i acc
    rw [Function.iterate_succ_apply]
    by_cases hi : i < x.length
    · have hne : x.drop i ≠ [] := by simp [List.drop_eq_nil_iff]; omega
      simp only [unpackAux, hne, if_false, readNat_drop]
      by_cases hv : validAt x i
      · have : stepU x (i, (acc, true)) =
            (i + 2 * kOf x i + 1, (ofBits (bodyOf x i) :: acc, true)) := by
          simp [stepU, hi, hv]
        rw [this, ih]
        simp only [hv, if_true]
        simp only [Option.bind_eq_bind, Option.bind_some]
        generalize unpackAux fuel (x.drop (i + 2 * kOf x i + 1)) = o
        cases o <;> simp
      · have : stepU x (i, (acc, true)) = (i, (acc, false)) := by simp [stepU, hi, hv]
        rw [this, iter_false]
        simp [finOut, hv]
    · have : stepU x (i, (acc, true)) = (i, (acc, true)) := by simp [stepU, hi]
      rw [this, Function.iterate_fixed this]
      have hnil : x.drop i = [] := by simp [List.drop_eq_nil_iff]; omega
      simp [finOut, hnil, unpackAux]; omega
theorem unpack_eq_finOut (x : Bits) : unpack x = finOut x (finU x) := by
  have := iter_spec x x.length 0 []
  simp only [List.drop_zero, List.reverse_nil, List.nil_append, Option.map_id'] at this
  rw [unpack, finU, this]
theorem kOf_poly : ComputableTidilyInPolyTime (fun p : Bits × ℕ => kOf p.1 p.2)
    (encPair encBits encUnary) encUnary := by
  unfold kOf
  fun_prop
theorem bodyOf_poly : ComputableTidilyInPolyTime (fun p : Bits × ℕ => bodyOf p.1 p.2)
    (encPair encBits encUnary) encBits := by
  unfold bodyOf
  have := kOf_poly
  fun_prop
theorem validAt_poly : ComputableTidilyInPolyTime (fun p : Bits × ℕ => validAt p.1 p.2)
    (encPair encBits encUnary) encBool := by
  unfold validAt
  have := kOf_poly
  have := bodyOf_poly
  fun_prop
theorem stepU_poly : ComputableTidilyInPolyTime (fun q : Bits × St => stepU q.1 q.2)
    (encPair encBits encSt) encSt := by
  unfold stepU
  have := kOf_poly
  have := bodyOf_poly
  have := validAt_poly
  fun_prop
theorem encSt_length (i : ℕ) (acc : List ℕ) (b : Bool) :
    (encSt (i, (acc, b))).length = 2 * i + 2 * (encList encNat acc).length + 3 := by
  simp only [encSt, length_encPair, encUnary_apply, List.length_replicate, encBool_apply,
    List.length_singleton]
  omega
theorem stepU_growth (x : Bits) (st : St) :
    (encSt (stepU x st)).length ≤ (encSt st).length + (8 * x.length + 8) := by
  obtain ⟨i, acc, b⟩ := st
  by_cases hc : (b && decide (i < x.length)) = true
  · by_cases hv : validAt x i = true
    · have : stepU x (i, (acc, b)) =
          (i + 2 * kOf x i + 1, (ofBits (bodyOf x i) :: acc, true)) := by
        simp only [stepU, hc, hv, if_true]
      rw [this, encSt_length, encSt_length]
      have hbits : (ofBits (bodyOf x i)).bits = bodyOf x i := by
        simp only [validAt, Bool.and_eq_true, decide_eq_true_eq] at hv
        exact hv.2
      have hk : kOf x i ≤ x.length := by
        simp only [validAt, Bool.and_eq_true, decide_eq_true_eq] at hv
        have := hv.1.1
        simp only [List.length_drop] at this
        omega
      have hb : (bodyOf x i).length ≤ kOf x i := by
        unfold bodyOf; exact List.length_take_le _ _
      have hcons : (encList encNat (ofBits (bodyOf x i) :: acc)).length =
          2 * (bodyOf x i).length + 1 + (encList encNat acc).length := by
        rw [length_encList, length_encList]
        simp [encNat_apply, hbits]
      rw [hcons]
      omega
    · have : stepU x (i, (acc, b)) = (i, (acc, false)) := by
        simp only [stepU, hc, if_true]
        simp [hv]
      rw [this, encSt_length, encSt_length]
      omega
  · have : stepU x (i, (acc, b)) = (i, (acc, b)) := by
      simp only [stepU]
      simp [hc]
    rw [this]
    omega
theorem finU_poly : ComputableTidilyInPolyTime finU encBits encSt := by
  unfold finU
  refine ComputableTidilyInPolyTime.iterateWithInput_of_bounded_growth
    (count := fun x : Bits => x.length) (init := fun _ => (0, ([], true))) (step := stepU)
    ComputableTidilyInPolyTime.length_bits (ComputableTidilyInPolyTime.const _) stepU_poly
    (growth := fun x => 8 * x.length + 8) ⟨?_, fun x st => stepU_growth x st⟩
  refine PolyBounded.of_forall_le 16 1 (fun x => ?_)
  simp only [encBits, Function.Embedding.refl_apply, pow_one]
  omega
def unpackL (s : Bits) : List ℕ := (unpack s).getD []
def unpackOk (s : Bits) : Bool := (unpack s).isSome
theorem unpackOk_eq (s : Bits) :
    unpackOk s = ((finU s).2.2 && decide (s.length ≤ (finU s).1)) := by
  unfold unpackOk
  rw [unpack_eq_finOut, finOut]
  split_ifs with h <;> simp_all
theorem unpackL_eq (s : Bits) :
    unpackL s = if ((finU s).2.2 && decide (s.length ≤ (finU s).1)) then (finU s).2.1.reverse
      else [] := by
  unfold unpackL
  rw [unpack_eq_finOut, finOut]
  split_ifs with h <;> simp_all
theorem unpackOk_poly : ComputableTidilyInPolyTime unpackOk encBits encBool := by
  have : unpackOk = fun s => ((finU s).2.2 && decide (s.length ≤ (finU s).1)) :=
    funext unpackOk_eq
  rw [this]
  have := finU_poly
  fun_prop
theorem unpackL_poly : ComputableTidilyInPolyTime unpackL encBits (encList encNat) := by
  have : unpackL = fun s => if ((finU s).2.2 && decide (s.length ≤ (finU s).1)) then
      (finU s).2.1.reverse else [] := funext unpackL_eq
  rw [this]
  have := finU_poly
  fun_prop
theorem unpackL_pack (ns : List ℕ) : unpackL (pack ns) = ns := by simp [unpackL, unpack_pack]
theorem unpackOk_pack (ns : List ℕ) : unpackOk (pack ns) = true := by simp [unpackOk, unpack_pack]
theorem unpack_eq_some_of_ok (s : Bits) (h : unpackOk s = true) : unpack s = some (unpackL s) := by
  unfold unpackOk at h; unfold unpackL
  cases hu : unpack s <;> simp_all
open Encoding (encRat)
theorem intCode_poly : ComputableTidilyInPolyTime intCode encIntBin encNat := by
  unfold intCode
  have h1 := ComputableTidilyInPolyTime.intBin_isNeg
  have h2 := ComputableTidilyInPolyTime.intBin_natAbs
  fun_prop
theorem intDecode_poly : ComputableTidilyInPolyTime intDecode encNat encIntBin := by
  unfold intDecode
  have hid : ComputableTidilyInPolyTime (fun z : ℕ => z) encNat encNat := .id'
  have h2c : ComputableTidilyInPolyTime (fun _ : ℕ => (2 : ℕ)) encNat encNat := .const _
  have h0c : ComputableTidilyInPolyTime (fun _ : ℕ => (0 : ℕ)) encNat encNat := .const _
  have hdiv : ComputableTidilyInPolyTime (fun z : ℕ => z / 2) encNat encNat :=
    ComputableTidilyInPolyTime.binary_div' hid h2c
  have hmod : ComputableTidilyInPolyTime (fun z : ℕ => decide (z % 2 = 0)) encNat encBool :=
    ComputableTidilyInPolyTime.decide_eq' (ComputableTidilyInPolyTime.binary_mod' hid h2c) h0c
  have hc : ComputableTidilyInPolyTime (fun z : ℕ => ((z / 2 : ℕ) : ℤ)) encNat encIntBin :=
    ComputableTidilyInPolyTime.intBin_natCast.comp hdiv
  exact ComputableTidilyInPolyTime.ite_decide hmod hc
    (ComputableTidilyInPolyTime.intBin_neg.comp hc)
theorem ratCode_poly : ComputableTidilyInPolyTime ratCode encRat (encList encNat) := by
  unfold ratCode
  have hn : ComputableTidilyInPolyTime (fun q : ℚ => intCode q.num) encRat encNat :=
    intCode_poly.comp (ComputableInPolyTime.rat_num).tidy
  have hd : ComputableTidilyInPolyTime (fun q : ℚ => q.den) encRat encNat :=
    (ComputableInPolyTime.rat_den).tidy
  fun_prop
theorem encodeRat_poly : ComputableTidilyInPolyTime encodeRat encRat encBits :=
  pack_poly.comp ratCode_poly
theorem ratAt_poly : ComputableTidilyInPolyTime (fun p : List ℕ × ℕ => ratAt p.1 p.2)
    (encPair (encList encNat) encUnary) encRat := by
  unfold ratAt
  have ha : ComputableInPolyTime (fun p : List ℕ × ℕ => intDecode (p.1.getD p.2 0))
      (encPair (encList encNat) encUnary) encIntBin := by
    have := intDecode_poly
    exact .of_tidy (by fun_prop)
  have hidx : ComputableTidilyInPolyTime (fun p : List ℕ × ℕ => p.2 + 1)
      (encPair (encList encNat) encUnary) encUnary :=
    ComputableTidilyInPolyTime.unary_add.comp
      ((ComputableTidilyInPolyTime.snd _ _).prod (ComputableTidilyInPolyTime.const 1))
  have hg : ComputableTidilyInPolyTime (fun p : List ℕ × ℕ => p.1.getD (p.2 + 1) 0)
      (encPair (encList encNat) encUnary) encNat :=
    (ComputableTidilyInPolyTime.listGetD (encA := encNat) (encL := encList encNat) 0).comp
      ((ComputableTidilyInPolyTime.fst _ _).prod hidx)
  have hb : ComputableInPolyTime (fun p : List ℕ × ℕ => p.1.getD (p.2 + 1) 0 + 1)
      (encPair (encList encNat) encUnary) encNat :=
    .of_tidy (ComputableTidilyInPolyTime.binary_add' hg (ComputableTidilyInPolyTime.const 1))
  exact (ComputableInPolyTime.rat_div' (ComputableInPolyTime.rat_intCast' ha)
    (ComputableInPolyTime.rat_natCast' hb)).tidy
theorem intDecode_intCode (z : ℤ) : intDecode (intCode z) = z := by
  unfold intDecode intCode
  by_cases hz : z < 0
  · simp only [hz, if_true]
    have h1 : (2 * z.natAbs + 1) % 2 ≠ 0 := by omega
    have h2 : (2 * z.natAbs + 1) / 2 = z.natAbs := by omega
    simp only [h1, if_false, h2]
    omega
  · simp only [hz, if_false]
    have h1 : (2 * z.natAbs) % 2 = 0 := by omega
    have h2 : (2 * z.natAbs) / 2 = z.natAbs := by omega
    simp only [h1, if_true, h2]
    omega
theorem ratAt_append_ratCode (pre post : List ℕ) (q : ℚ) :
    ratAt (pre ++ ratCode q ++ post) pre.length = q := by
  unfold ratAt ratCode
  have hd : q.den - 1 + 1 = q.den := Nat.sub_add_cancel q.den_pos
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right, intDecode_intCode, hd,
    Rat.num_div_den]
theorem ratAt_ratCode (q : ℚ) : ratAt (ratCode q) 0 = q := by
  simpa using ratAt_append_ratCode [] [] q
theorem prefixLength_some {s t : Bits} {k : ℕ} (h : prefixLength s = some (k, t)) :
    s = List.replicate k true ++ false :: t := by
  induction s generalizing k t with
  | nil => simp [prefixLength] at h
  | cons b s ih =>
    cases b
    · simp only [prefixLength, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
    · simp only [prefixLength, Option.bind_eq_bind] at h
      cases hp : prefixLength s with
      | none => simp [hp] at h
      | some r =>
        obtain ⟨k', t'⟩ := r
        simp only [hp, Option.bind_some, Option.pure_def, Option.some.injEq,
          Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [ih hp]
        simp [List.replicate_succ]
theorem readNat_some {s t : Bits} {n : ℕ} (h : readNat s = some (n, t)) :
    s = encodeNat n ++ t := by
  unfold readNat at h
  cases hp : prefixLength s with
  | none => simp [hp] at h
  | some r =>
    obtain ⟨k, u⟩ := r
    simp only [hp, Option.bind_eq_bind, Option.bind_some] at h
    by_cases hk : k ≤ u.length
    · simp only [hk, if_true] at h
      by_cases hv : natBits (bitsNat (u.take k)) = u.take k
      · simp only [hv, if_true, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [prefixLength_some hp]
        unfold encodeNat
        rw [hv, List.length_take, min_eq_left hk]
        simp
      · simp [hv] at h
    · simp [hk] at h
theorem unpackAux_some : ∀ (fuel : ℕ) (s : Bits) (ns : List ℕ),
    unpackAux fuel s = some ns → s = pack ns
  | 0, s, ns, h => by
    unfold unpackAux at h
    split_ifs at h with hs
    · simp only [Option.some.injEq] at h; subst h; simp [hs, pack]
  | fuel + 1, s, ns, h => by
    unfold unpackAux at h
    split_ifs at h with hs
    · simp only [Option.some.injEq] at h; subst h; simp [hs, pack]
    · simp only [Option.bind_eq_bind] at h
      cases hr : readNat s with
      | none => simp [hr] at h
      | some r =>
        obtain ⟨n, t⟩ := r
        simp only [hr, Option.bind_some] at h
        cases hu : unpackAux fuel t with
        | none => simp [hu] at h
        | some ms =>
          simp only [hu, Option.bind_some, Option.pure_def, Option.some.injEq] at h
          subst h
          rw [readNat_some hr, unpackAux_some fuel t ms hu]
          simp [pack]
theorem pack_of_unpack {s : Bits} {ns : List ℕ} (h : unpack s = some ns) : s = pack ns :=
  unpackAux_some _ _ _ h
theorem unpack_eq_some_iff (s : Bits) (ns : List ℕ) : unpack s = some ns ↔ s = pack ns :=
  ⟨pack_of_unpack, fun h => h ▸ unpack_pack ns⟩
theorem pack_unpackL_of_ok {s : Bits} (h : unpackOk s = true) : pack (unpackL s) = s :=
  (pack_of_unpack (unpack_eq_some_of_ok s h)).symm
theorem pack_injective : Function.Injective pack := fun a b h => by
  have := unpack_pack a; rw [h, unpack_pack] at this; exact (Option.some.inj this).symm
theorem encodeNat_poly' : ComputableInPolyTime encodeNat encNat encBits := .of_tidy encodeNat_poly
theorem natBits_poly' : ComputableInPolyTime natBits encNat encBits := .of_tidy natBits_poly
theorem unpackL_poly' : ComputableInPolyTime unpackL encBits (encList encNat) :=
  .of_tidy unpackL_poly
theorem unpackOk_poly' : ComputableInPolyTime unpackOk encBits encBool := .of_tidy unpackOk_poly
theorem intCode_poly' : ComputableInPolyTime intCode encIntBin encNat := .of_tidy intCode_poly
theorem intDecode_poly' : ComputableInPolyTime intDecode encNat encIntBin :=
  .of_tidy intDecode_poly
theorem ratCode_poly' : ComputableInPolyTime ratCode encRat (encList encNat) :=
  .of_tidy ratCode_poly
theorem encodeRat_poly' : ComputableInPolyTime encodeRat encRat encBits := .of_tidy encodeRat_poly
theorem ratAt_poly' : ComputableInPolyTime (fun p : List ℕ × ℕ => ratAt p.1 p.2)
    (encPair (encList encNat) encUnary) encRat := .of_tidy ratAt_poly
end CorrelatedAuctionComplexity.Main.CKCodec
namespace CorrelatedAuctionComplexity.Main.MemL
open Turing.MultiTapeTM
open Encoding (encRat)
abbrev eNs : List ℕ ↪ List Bool := encList encNat
abbrev eCl : List (ℕ × ℚ) ↪ List Bool := encList (encPair encNat encRat)
theorem nsOf_poly : ComputableInPolyTime nsOf encBits eNs := .of_tidy CKCodec.unpackL_poly
@[fun_prop] theorem nsOf_poly' {α : Type} {e : α ↪ List Bool} {f : α → List Bool}
    (hf : ComputableInPolyTime f e encBits) :
    ComputableInPolyTime (fun a => nsOf (f a)) e eNs :=
  nsOf_poly.comp (f := nsOf) (g := f) hf
theorem ratAt_poly : ComputableInPolyTime (fun p : List ℕ × ℕ => ratAt p.1 p.2)
    (encPair eNs encUnary) encRat := .of_tidy CKCodec.ratAt_poly
@[fun_prop] theorem ratAt_poly' {α : Type} {e : α ↪ List Bool} {f : α → List ℕ} {i : α → ℕ}
    (hf : ComputableInPolyTime f e eNs) (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun a => ratAt (f a) (i a)) e encRat :=
  ratAt_poly.comp (f := fun p : List ℕ × ℕ => ratAt p.1 p.2) (g := fun a => (f a, i a)) (hf.prod hi)
theorem capL_poly (j : ℕ) : ComputableInPolyTime (fun ns : List ℕ => min (ns.getD j 0) ns.length)
    eNs encUnary := by
  have h : (fun ns : List ℕ => min (ns.getD j 0) ns.length) =
      fun ns : List ℕ => min ns.length (ns.getD j 0) := funext fun _ => min_comm _ _
  rw [h]
  have h1 : ComputableInPolyTime (fun ns : List ℕ => ns.length) eNs encUnary :=
    ComputableInPolyTime.length_list encNat
  have h2 : ComputableInPolyTime (fun ns : List ℕ => ns.getD j 0) eNs encNat :=
    ComputableInPolyTime.listGetDWithInput (ComputableInPolyTime.id')
      (ComputableInPolyTime.const j) 0
  exact ComputableInPolyTime.binary_min_unary' h1 h2
theorem nOf_poly : ComputableInPolyTime nOf eNs encUnary := capL_poly 0
theorem kOf_poly : ComputableInPolyTime kOf eNs encUnary := capL_poly 1
theorem mOf_poly : ComputableInPolyTime mOf eNs encUnary := capL_poly 2
@[fun_prop] theorem nOf_poly' {α : Type} {e : α ↪ List Bool} {f : α → List ℕ}
    (hf : ComputableInPolyTime f e eNs) : ComputableInPolyTime (fun a => nOf (f a)) e encUnary :=
  nOf_poly.comp (f := nOf) (g := f) hf
@[fun_prop] theorem kOf_poly' {α : Type} {e : α ↪ List Bool} {f : α → List ℕ}
    (hf : ComputableInPolyTime f e eNs) : ComputableInPolyTime (fun a => kOf (f a)) e encUnary :=
  kOf_poly.comp (f := kOf) (g := f) hf
@[fun_prop] theorem mOf_poly' {α : Type} {e : α ↪ List Bool} {f : α → List ℕ}
    (hf : ComputableInPolyTime f e eNs) : ComputableInPolyTime (fun a => mOf (f a)) e encUnary :=
  mOf_poly.comp (f := mOf) (g := f) hf
attribute [local irreducible] nOf kOf mOf
theorem bidAt_poly : ComputableInPolyTime (fun p : List ℕ × ℕ => bidAt p.1 p.2)
    (encPair eNs encUnary) encRat := by
  unfold bidAt
  fun_prop
@[fun_prop] theorem bidAt_poly' {α : Type} {e : α ↪ List Bool} {f : α → List ℕ} {i : α → ℕ}
    (hf : ComputableInPolyTime f e eNs) (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun a => bidAt (f a) (i a)) e encRat :=
  bidAt_poly.comp (f := fun p : List ℕ × ℕ => bidAt p.1 p.2) (g := fun a => (f a, i a)) (hf.prod hi)
theorem valAt_poly : ComputableInPolyTime (fun p : (List ℕ × ℕ) × ℕ => valAt p.1.1 p.1.2 p.2)
    (encPair (encPair eNs encUnary) encUnary) encRat := by
  unfold valAt
  fun_prop
@[fun_prop] theorem valAt_poly' {α : Type} {e : α ↪ List Bool} {f : α → List ℕ} {d i : α → ℕ}
    (hf : ComputableInPolyTime f e eNs) (hd : ComputableInPolyTime d e encUnary)
    (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun a => valAt (f a) (d a) (i a)) e encRat :=
  valAt_poly.comp (f := fun p : (List ℕ × ℕ) × ℕ => valAt p.1.1 p.1.2 p.2)
    (g := fun a => ((f a, d a), i a)) ((hf.prod hd).prod hi)
attribute [local irreducible] bidAt valAt
end CorrelatedAuctionComplexity.Main.MemL
namespace CorrelatedAuctionComplexity.Main.MemL
open Turing.MultiTapeTM
open Encoding (encRat)
theorem typesRaw_poly : ComputableInPolyTime
    (fun p : List ℕ × ℕ => (((List.range (mOf p.1)).map fun d => valAt p.1 d p.2).dedup))
    (encPair eNs encUnary) (encList encRat) := by
  have h : ComputableInPolyTime
      (fun p : List ℕ × ℕ => ((List.range (mOf p.1)).map fun d => valAt p.1 d p.2))
      (encPair eNs encUnary) (encList encRat) := by fun_prop
  exact ComputableInPolyTime.listDedup h
theorem typesL_poly : ComputableInPolyTime (fun p : List ℕ × ℕ => typesL p.1 p.2)
    (encPair eNs encUnary) (encList encRat) := by
  unfold typesL
  have hle : ComputableInPolyTime (fun p : (List ℕ × ℕ) × ℚ × ℚ => decide (p.2.1 ≤ p.2.2))
      (encPair (encPair eNs encUnary) (encPair encRat encRat)) encBool := by fun_prop
  exact ComputableInPolyTime.listMergeSort (le := fun _ a b => decide (a ≤ b)) typesRaw_poly hle
    (fun _ a b c h1 h2 => by simp only [decide_eq_true_eq] at h1 h2 ⊢; exact h1.trans h2)
    (fun _ a b => by simpa only [Bool.or_eq_true, decide_eq_true_eq] using le_total a b)
@[fun_prop] theorem typesL_poly' {α : Type} {e : α ↪ List Bool} {f : α → List ℕ} {i : α → ℕ}
    (hf : ComputableInPolyTime f e eNs) (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun a => typesL (f a) (i a)) e (encList encRat) :=
  typesL_poly.comp (f := fun p : List ℕ × ℕ => typesL p.1 p.2) (g := fun a => (f a, i a)) (hf.prod hi)
attribute [local irreducible] typesL
theorem clonesL_poly : ComputableInPolyTime clonesL eNs eCl := by
  unfold clonesL
  have hi : ComputableInPolyTime (fun p : (List ℕ × ℕ) × ℚ => p.1.2) 
      (encPair (encPair eNs encUnary) encRat) encNat :=
    ComputableInPolyTime.unary_to_binary.comp (f := fun n : ℕ => n) (g := fun p : (List ℕ × ℕ) × ℚ => p.1.2)
      (by fun_prop)
  have hpair : ComputableInPolyTime (fun p : (List ℕ × ℕ) × ℚ => (p.1.2, p.2))
      (encPair (encPair eNs encUnary) encRat) (encPair encNat encRat) :=
    hi.prod (by fun_prop)
  have hin : ComputableInPolyTime (fun p : List ℕ × ℕ => (typesL p.1 p.2).map fun v => (p.2, v))
      (encPair eNs encUnary) (encList (encPair encNat encRat)) :=
    ComputableInPolyTime.mapWithInput (f := fun p v => (p.2, v)) typesL_poly hpair
  exact ComputableInPolyTime.flatMapWithInput (f := fun ns i => (typesL ns i).map fun v => (i, v))
    (list := fun ns => List.range (nOf ns)) (by fun_prop) hin
@[fun_prop] theorem clonesL_poly' {α : Type} {e : α ↪ List Bool} {f : α → List ℕ}
    (hf : ComputableInPolyTime f e eNs) : ComputableInPolyTime (fun a => clonesL (f a)) e eCl :=
  clonesL_poly.comp (f := clonesL) (g := f) hf
attribute [local irreducible] clonesL
theorem dimL_poly : ComputableInPolyTime dimL eNs encUnary := by
  unfold dimL
  have h : ComputableInPolyTime (fun ns : List ℕ => (clonesL ns).length) eNs encUnary :=
    (ComputableInPolyTime.length_list (encPair encNat encRat)).comp clonesL_poly
  fun_prop
theorem dimOf_poly : ComputableInPolyTime dimOf encBits encUnary := by
  unfold dimOf
  exact dimL_poly.comp nsOf_poly
end CorrelatedAuctionComplexity.Main.MemL
namespace CorrelatedAuctionComplexity.Main.CKA
open CorrelatedAuctionComplexity.Main.MemL
def chkC (ε : ℚ) (ns : List ℕ) (cl : List (ℕ × ℚ)) (σ U : List ℚ) (c : ℕ) : Bool :=
  decide (((List.range (kOf ns)).map fun a => σ.getD (c * kOf ns + a) 0).sum = 1) &&
  (List.range (kOf ns)).all fun a =>
    decide (0 ≤ σ.getD (c * kOf ns + a) 0) &&
    (!decide ((cl.getD c (0, 0)).2 < bidAt ns a) || decide (σ.getD (c * kOf ns + a) 0 = 0)) &&
    decide (U.getD (c * kOf ns + a) 0 - ε ≤ ((List.range (kOf ns)).map fun a' =>
      σ.getD (c * kOf ns + a') 0 * U.getD (c * kOf ns + a') 0).sum)
def chk (ε : ℚ) (ns : List ℕ) (σ : List ℚ) : Bool :=
  (List.range (clonesL ns).length).all (chkC ε ns (clonesL ns) σ (UL ns (clonesL ns) σ))
theorem ord_nodup (S : Finset ℚ) : (ordered S).Nodup := Finset.sort_nodup _ _
theorem ord_len (S : Finset ℚ) : (ordered S).length = S.card := by
  simp [ordered, Finset.length_sort]
theorem ord_mem (S : Finset ℚ) (b : {q // q ∈ S}) : b ∈ ordered S := by
  simp [ordered, Finset.mem_sort]
theorem sum_ord (S : Finset ℚ) (f : {q // q ∈ S} → ℝ) : ∑ b, f b = ((ordered S).map f).sum := by
  rw [← List.sum_toFinset f (ord_nodup S)]
  congr 1
  ext b; simp [ord_mem]
theorem mem_clonesA {n : ℕ} (A : DFPA (Fin n)) (i : Fin n) (v : A.TypeAt i) :
    (i.val, v.val) ∈ clonesA A := by
  simp only [clonesA, List.mem_flatMap, List.mem_map]
  exact ⟨i, List.mem_finRange i, v, ord_mem _ v, rfl⟩
theorem of_mem_clonesA {n : ℕ} (A : DFPA (Fin n)) (x : ℕ × ℚ) (hx : x ∈ clonesA A) :
    ∃ i : Fin n, ∃ v : A.TypeAt i, x = (i.val, v.val) := by
  simp only [clonesA, List.mem_flatMap, List.mem_map] at hx
  obtain ⟨i, _, v, _, rfl⟩ := hx
  exact ⟨i, v, rfl⟩
theorem nodup_clonesA {n : ℕ} (A : DFPA (Fin n)) : (clonesA A).Nodup := by
  unfold clonesA
  rw [List.nodup_flatMap]
  refine ⟨fun i _ => (ord_nodup _).map (fun a b h => Subtype.ext (by simpa using congrArg Prod.snd h)), ?_⟩
  refine (List.nodup_finRange n).pairwise_of_forall_ne (fun i _ j _ hij => ?_)
  intro x hx hy
  simp only [List.mem_map] at hx hy
  obtain ⟨v, _, rfl⟩ := hx
  obtain ⟨w, _, h⟩ := hy
  exact hij (Fin.ext (by simpa using (congrArg Prod.fst h).symm))
theorem pOfL_eval {n : ℕ} (A : DFPA (Fin n)) (σ : List ℚ) (c : ℕ) (hc : c < (clonesA A).length)
    (i : Fin n) (v : A.TypeAt i) (hcv : (clonesA A)[c] = (i.val, v.val)) (a : ℕ)
    (ha : a < (ordered A.bids).length) :
    pOfL A σ i v ((ordered A.bids)[a]) = σ.getD (c * A.bids.card + a) 0 := by
  unfold pOfL
  rw [← hcv, List.Nodup.idxOf_getElem (nodup_clonesA A), List.Nodup.idxOf_getElem (ord_nodup _)]
theorem UL_getD (ns : List ℕ) (cl : List (ℕ × ℚ)) (σ : List ℚ) (c a : ℕ) (hc : c < cl.length)
    (ha : a < kOf ns) :
    (UL ns cl σ).getD (c * kOf ns + a) 0 =
      uQ ns cl σ (cl.getD c (0, 0)).1 (cl.getD c (0, 0)).2 (bidAt ns a) := by
  have hx : c * kOf ns + a < cl.length * kOf ns := by nlinarith
  have h1 : (c * kOf ns + a) / kOf ns = c := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega)]; simp [Nat.div_eq_of_lt ha]
  have h2 : (c * kOf ns + a) % kOf ns = a := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right]; exact Nat.mod_eq_of_lt ha
  simp [UL, List.getD_eq_getElem?_getD, hx, h1, h2]
theorem sum_bid_eq {S : Finset ℚ} (K : ℕ) (hK : (ordered S).length = K) (g : {q // q ∈ S} → ℝ)
    (h : ℕ → ℚ) (hgh : ∀ a (ha : a < (ordered S).length), g ((ordered S)[a]) = h a) :
    ∑ b, g b = ((((List.range K).map h).sum : ℚ) : ℝ) := by
  rw [sum_ord, Rat.cast_list_sum, List.map_map]
  congr 1
  apply List.ext_getElem (by simp [hK])
  intro a h1 h2
  simp [hgh a (by simpa using h1)]
theorem core (ε : ℚ) (s : List Bool) (n : ℕ) (A : DFPA (Fin n))
    (hdec : decodeD s = some ⟨n, A⟩) (hwf : A.WellFormed 1)
    (σ : List ℚ) (hlen : σ.length = dimL (nsOf s)) :
    chk ε (nsOf s) σ = true ↔ A.IsMBNE (ε : ℝ) (A.realProfile (pOfL A σ)) := by
  obtain ⟨-, hK, -, hbid, -, hcl⟩ := decode_bridge s n A hdec hwf
  have hKo : (ordered A.bids).length = kOf (nsOf s) := by rw [ord_len, hK]
  have hbidv : ∀ a (ha : a < (ordered A.bids).length),
      ((ordered A.bids)[a]).val = bidAt (nsOf s) a := by
    intro a ha
    have := List.getElem_of_eq hbid (i := a) (by simp; omega)
    simpa using this.symm
  have hpe : ∀ c (hc : c < (clonesL (nsOf s)).length) (i : Fin n) (v : A.TypeAt i),
      (clonesL (nsOf s))[c] = (i.val, v.val) → ∀ a (ha : a < (ordered A.bids).length),
      A.realProfile (pOfL A σ) i v ((ordered A.bids)[a]) =
        ((σ.getD (c * kOf (nsOf s) + a) 0 : ℚ) : ℝ) := by
    intro c hc i v hcv a ha
    have hc' : c < (clonesA A).length := by rw [← hcl]; exact hc
    have hcv' : (clonesA A)[c] = (i.val, v.val) := by simp only [← hcl]; exact hcv
    simp only [DFPA.realProfile]
    rw [pOfL_eval A σ c hc' i v hcv' a ha, hK]
  have hpu : A.Legal (A.realProfile (pOfL A σ)) →
      ∀ c (hc : c < (clonesL (nsOf s)).length) (i : Fin n) (v : A.TypeAt i),
      (clonesL (nsOf s))[c] = (i.val, v.val) → ∀ a (ha : a < (ordered A.bids).length),
      A.pureUtility (A.realProfile (pOfL A σ)) i v ((ordered A.bids)[a]) =
        (((UL (nsOf s) (clonesL (nsOf s)) σ).getD (c * kOf (nsOf s) + a) 0 : ℚ) : ℝ) := by
    intro hleg c hc i v hcv a ha
    rw [← uQ_eq s n A hdec hwf σ hlen hleg i v, UL_getD _ _ _ c a hc (by omega)]
    have : (clonesL (nsOf s)).getD c (0, 0) = (i.val, v.val) := by
      rw [List.getD_eq_getElem _ _ hc]; exact hcv
    rw [this, hbidv a ha]
  constructor
  · intro hchk
    unfold chk at hchk
    rw [List.all_eq_true] at hchk
    have hcl1 : ∀ (i : Fin n) (v : A.TypeAt i), ∃ c, ∃ hc : c < (clonesL (nsOf s)).length,
        (clonesL (nsOf s))[c] = (i.val, v.val) ∧
        chkC ε (nsOf s) (clonesL (nsOf s)) σ (UL (nsOf s) (clonesL (nsOf s)) σ) c = true := by
      intro i v
      have hm : (i.val, v.val) ∈ clonesL (nsOf s) := by rw [hcl]; exact mem_clonesA A i v
      refine ⟨_, List.idxOf_lt_length_of_mem hm, List.getElem_idxOf _, hchk _ ?_⟩
      simpa using List.idxOf_lt_length_of_mem hm
    have hbix : ∀ b : A.Bid, ∃ a, ∃ ha : a < (ordered A.bids).length, (ordered A.bids)[a] = b :=
      fun b => ⟨_, List.idxOf_lt_length_of_mem (ord_mem _ b), List.getElem_idxOf _⟩
    have hleg : A.Legal (A.realProfile (pOfL A σ)) := by
      intro i v
      obtain ⟨c, hc, hcv, hC⟩ := hcl1 i v
      have hgd : (clonesL (nsOf s)).getD c (0, 0) = (i.val, v.val) := by
        rw [List.getD_eq_getElem _ _ hc]; exact hcv
      simp only [chkC, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
        hgd, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hC
      obtain ⟨hsum, hall⟩ := hC
      refine ⟨⟨fun b => ?_, ?_⟩, fun b hb => ?_⟩
      · obtain ⟨a, ha, rfl⟩ := hbix b
        rw [hpe c hc i v hcv a ha]
        exact_mod_cast (hall a (by omega)).1.1
      · rw [sum_bid_eq (kOf (nsOf s)) hKo _ (fun a => σ.getD (c * kOf (nsOf s) + a) 0)
          (fun a ha => hpe c hc i v hcv a ha), hsum]
        simp
      · obtain ⟨a, ha, rfl⟩ := hbix b
        rw [hpe c hc i v hcv a ha]
        rw [hbidv a ha] at hb
        rcases (hall a (by omega)).1.2 with h | h
        · exact absurd hb h
        · rw [h]; simp
    refine ⟨hleg, fun i v b => ?_⟩
    obtain ⟨c, hc, hcv, hC⟩ := hcl1 i v
    obtain ⟨a, ha, rfl⟩ := hbix b
    simp only [chkC, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hC
    have hineq := (hC.2 a (by omega)).2
    unfold DFPA.utility
    rw [hpu hleg c hc i v hcv a ha,
      sum_bid_eq (kOf (nsOf s)) hKo _ (fun a => σ.getD (c * kOf (nsOf s) + a) 0 *
        (UL (nsOf s) (clonesL (nsOf s)) σ).getD (c * kOf (nsOf s) + a) 0)
        (fun a ha => by rw [hpe c hc i v hcv a ha, hpu hleg c hc i v hcv a ha]; push_cast; ring)]
    exact_mod_cast hineq
  · rintro ⟨hleg, hne⟩
    unfold chk
    rw [List.all_eq_true]
    intro c hcr
    have hc : c < (clonesL (nsOf s)).length := by simpa using hcr
    have hmem : (clonesL (nsOf s))[c] ∈ clonesA A := by rw [← hcl]; exact List.getElem_mem hc
    obtain ⟨i, v, hcv⟩ := of_mem_clonesA A _ hmem
    have hgd : (clonesL (nsOf s)).getD c (0, 0) = (i.val, v.val) := by
      rw [List.getD_eq_getElem _ _ hc]; exact hcv
    obtain ⟨⟨hnn, hs1⟩, hover⟩ := hleg i v
    simp only [chkC, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
      hgd, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
    refine ⟨?_, fun a ha => ⟨⟨?_, ?_⟩, ?_⟩⟩
    · have := sum_bid_eq (kOf (nsOf s)) hKo _ (fun a => σ.getD (c * kOf (nsOf s) + a) 0)
        (fun a ha => hpe c hc i v hcv a ha)
      rw [hs1] at this
      exact_mod_cast this.symm
    · have := hnn ((ordered A.bids)[a]'(by omega))
      rw [hpe c hc i v hcv a (by omega)] at this
      exact_mod_cast this
    · by_cases hlt : v.val < bidAt (nsOf s) a
      · right
        have := hover ((ordered A.bids)[a]'(by omega)) (by rw [hbidv a (by omega)]; exact hlt)
        rw [hpe c hc i v hcv a (by omega)] at this
        exact_mod_cast this
      · left; exact hlt
    · have := hne i v ((ordered A.bids)[a]'(by omega))
      unfold DFPA.utility at this
      rw [hpu hleg c hc i v hcv a (by omega),
        sum_bid_eq (kOf (nsOf s)) hKo _ (fun a => σ.getD (c * kOf (nsOf s) + a) 0 *
          (UL (nsOf s) (clonesL (nsOf s)) σ).getD (c * kOf (nsOf s) + a) 0)
          (fun a ha => by
            rw [hpe c hc i v hcv a ha, hpu hleg c hc i v hcv a ha]; push_cast; ring)] at this
      exact_mod_cast this
end CorrelatedAuctionComplexity.Main.CKA
namespace CorrelatedAuctionComplexity.Main.CKA
open CorrelatedAuctionComplexity.Main.MemL
theorem len_flat (L : List ℚ) : (L.flatMap ratCode).length = 2 * L.length := by
  induction L with
  | nil => simp
  | cons q L ih => simp [ratCode, ih]; ring
theorem ratAt_flat (L : List ℚ) (k : ℕ) (hk : k < L.length) :
    ratAt (L.flatMap ratCode) (2 * k) = L[k] := by
  have hL : L = L.take k ++ L[k] :: L.drop (k + 1) := by simp
  have h2 : ((L.take k).flatMap ratCode).length = 2 * k := by
    rw [len_flat, List.length_take, min_eq_left hk.le]
  conv_lhs => rw [hL]
  rw [List.flatMap_append, List.flatMap_cons, ← List.append_assoc, ← h2]
  exact CKCodec.ratAt_append_ratCode _ _ _
def sigOf (s t : Bits) : List ℚ :=
  (List.range ((clonesL (nsOf s)).length * kOf (nsOf s))).map fun k => ratAt (nsOf t) (2 * k)
theorem sigOf_length (s t : Bits) : (sigOf s t).length = dimL (nsOf s) := by
  simp [sigOf, dimL]
theorem encode_of_decodeDProfile {n : ℕ} (A : DFPA (Fin n)) (t : Bits) (p : A.RatProfile)
    (h : decodeDProfile A t = some p) : encodeDProfile A p = t := by
  simp only [decodeDProfile, Option.bind_eq_bind] at h
  cases hu : unpack t with
  | none => simp [hu] at h
  | some ms =>
    simp only [hu, Option.bind_some] at h
    split_ifs at h with h1 h2
    simp only [Option.pure_def, Option.some.injEq] at h
    subst h
    exact h2
def profL {n : ℕ} (A : DFPA (Fin n)) (p : A.RatProfile) : List ℚ :=
  (List.finRange n).flatMap fun i => (ordered (A.types i)).flatMap fun v =>
    (ordered A.bids).map (p i v)
theorem encodeDProfile_eq {n : ℕ} (A : DFPA (Fin n)) (p : A.RatProfile) :
    encodeDProfile A p = pack ((profL A p).flatMap ratCode) := by
  simp [encodeDProfile, profL, List.flatMap_assoc, List.flatMap_map]
theorem profL_length {n : ℕ} (A : DFPA (Fin n)) (p : A.RatProfile) :
    (profL A p).length = (clonesA A).length * A.bids.card := by
  simp [profL, clonesA, List.length_flatMap, List.sum_map_mul_right, ord_len]
def checker (vchk : Bits → Bool) (ε : ℚ) (p : Bits × Bits) : Bool :=
  decide (p.2.length ≤ witnessBound p.1 ε) && vchk p.1 &&
    decide (pack ((sigOf p.1 p.2).flatMap ratCode) = p.2) && chk ε (nsOf p.1) (sigOf p.1 p.2)
theorem checker_spec (vchk : Bits → Bool) (ε : ℚ)
    (hv : ∀ s, vchk s = true ↔ ∃ (n : ℕ) (A : DFPA (Fin n)), decodeD s = some ⟨n, A⟩ ∧ A.WellFormed 1)
    (s t : Bits) : checker vchk ε (s, t) = true ↔ (dAuctionSearch ε).answer s t := by
  simp only [checker, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨hlen, hvs⟩, hpk⟩, hchk⟩
    obtain ⟨n, A, hdec, hwf⟩ := (hv s).1 hvs
    have hdp := decode_profile s n A hdec hwf (sigOf s t) (sigOf_length s t)
    rw [hpk] at hdp
    exact ⟨hlen, n, A, pOfL A (sigOf s t), hdec, hwf, fun h => absurd h (by decide), hdp,
      (core ε s n A hdec hwf (sigOf s t) (sigOf_length s t)).1 hchk⟩
  · rintro ⟨hlen, n, A, p, hdec, hwf, -, hdp, hmb⟩
    obtain ⟨-, hK, -, -, -, hcl⟩ := decode_bridge s n A hdec hwf
    have ht := encode_of_decodeDProfile A t p hdp
    rw [encodeDProfile_eq] at ht
    have hσ : sigOf s t = profL A p := by
      have hnt : nsOf t = (profL A p).flatMap ratCode := by
        rw [← ht]; simp [nsOf, CKCodec.unpack_pack]
      apply List.ext_getElem
      · rw [sigOf_length, profL_length, dimL, hcl, hK]
      · intro k h1 h2
        simp only [sigOf, List.getElem_map, List.getElem_range, hnt]
        exact ratAt_flat _ k h2
    have hpk : pack ((sigOf s t).flatMap ratCode) = t := by rw [hσ]; exact ht
    have hdp' := decode_profile s n A hdec hwf (sigOf s t) (sigOf_length s t)
    rw [hpk, hdp] at hdp'
    have hp : p = pOfL A (sigOf s t) := Option.some.inj hdp'
    subst hp
    exact ⟨⟨⟨hlen, (hv s).2 ⟨n, A, hdec, hwf⟩⟩, hpk⟩,
      (core ε s n A hdec hwf (sigOf s t) (sigOf_length s t)).2 hmb⟩
end CorrelatedAuctionComplexity.Main.CKA
namespace CorrelatedAuctionComplexity.Main.CKA
open CorrelatedAuctionComplexity.Main.MemL Turing.MultiTapeTM
open Encoding (encRat)
abbrev Dt := ((List ℕ × List (ℕ × ℚ)) × List ℚ) × List ℚ
abbrev eD : Dt ↪ List Bool := encPair (encPair (encPair eNs eCl) (encList encRat)) (encList encRat)
theorem getDq {α : Type} {e : α ↪ List Bool} {l : α → List ℚ} {j : α → ℕ}
    (hl : ComputableInPolyTime l e (encList encRat)) (hj : ComputableInPolyTime j e encUnary) :
    ComputableInPolyTime (fun x => (l x).getD (j x) 0) e encRat :=
  ComputableInPolyTime.listGetDWithInput hl hj 0
theorem rowSum_poly {α : Type} {e : α ↪ List Bool} {K : α → ℕ} {f : α × ℕ → ℚ}
    (hK : ComputableInPolyTime K e encUnary) (hf : ComputableInPolyTime f (encPair e encUnary) encRat) :
    ComputableInPolyTime (fun x => ((List.range (K x)).map fun a => f (x, a)).sum) e encRat := by
  have h := ComputableInPolyTime.mapWithInput (f := fun x a => f (x, a))
    (ComputableInPolyTime.unary_range' hK) hf
  exact ComputableInPolyTime.rat_sum' h
theorem chkC_poly (ε : ℚ) : ComputableInPolyTime
    (fun q : Dt × ℕ => chkC ε q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2 q.2) (encPair eD encUnary) encBool := by
  unfold chkC
  have hns : ComputableInPolyTime (fun q : Dt × ℕ => q.1.1.1.1) (encPair eD encUnary) eNs := by fun_prop
  have hcl : ComputableInPolyTime (fun q : Dt × ℕ => q.1.1.1.2) (encPair eD encUnary) eCl := by fun_prop
  have hσ : ComputableInPolyTime (fun q : Dt × ℕ => q.1.1.2) (encPair eD encUnary) (encList encRat) := by
    fun_prop
  have hU : ComputableInPolyTime (fun q : Dt × ℕ => q.1.2) (encPair eD encUnary) (encList encRat) := by
    fun_prop
  have hc : ComputableInPolyTime (fun q : Dt × ℕ => q.2) (encPair eD encUnary) encUnary := by fun_prop
  have hK : ComputableInPolyTime (fun q : Dt × ℕ => kOf q.1.1.1.1) (encPair eD encUnary) encUnary :=
    kOf_poly' hns
  have hrow1 : ComputableInPolyTime (fun q : Dt × ℕ =>
      ((List.range (kOf q.1.1.1.1)).map fun a => q.1.1.2.getD (q.2 * kOf q.1.1.1.1 + a) 0).sum)
      (encPair eD encUnary) encRat := by
    refine rowSum_poly (f := fun p : (Dt × ℕ) × ℕ => p.1.1.1.2.getD (p.1.2 * kOf p.1.1.1.1.1 + p.2) 0)
      hK ?_
    have hns' : ComputableInPolyTime (fun p : (Dt × ℕ) × ℕ => p.1.1.1.1.1)
        (encPair (encPair eD encUnary) encUnary) eNs := by fun_prop
    have hK' := kOf_poly' hns'
    exact getDq (by fun_prop) (by fun_prop)
  have hall : ComputableInPolyTime (fun q : Dt × ℕ => (List.range (kOf q.1.1.1.1)).all fun a =>
      decide (0 ≤ q.1.1.2.getD (q.2 * kOf q.1.1.1.1 + a) 0) &&
      (!decide ((q.1.1.1.2.getD q.2 (0, 0)).2 < bidAt q.1.1.1.1 a) ||
        decide (q.1.1.2.getD (q.2 * kOf q.1.1.1.1 + a) 0 = 0)) &&
      decide (q.1.2.getD (q.2 * kOf q.1.1.1.1 + a) 0 - ε ≤ ((List.range (kOf q.1.1.1.1)).map fun a' =>
        q.1.1.2.getD (q.2 * kOf q.1.1.1.1 + a') 0 * q.1.2.getD (q.2 * kOf q.1.1.1.1 + a') 0).sum))
      (encPair eD encUnary) encBool := by
    refine ComputableInPolyTime.allWithInput (ComputableInPolyTime.unary_range' hK) ?_
    have hns' : ComputableInPolyTime (fun p : (Dt × ℕ) × ℕ => p.1.1.1.1.1)
        (encPair (encPair eD encUnary) encUnary) eNs := by fun_prop
    have hK' := kOf_poly' hns'
    have hcl' : ComputableInPolyTime (fun p : (Dt × ℕ) × ℕ => p.1.1.1.1.2)
        (encPair (encPair eD encUnary) encUnary) eCl := by fun_prop
    have hσ' : ComputableInPolyTime (fun p : (Dt × ℕ) × ℕ => p.1.1.1.2)
        (encPair (encPair eD encUnary) encUnary) (encList encRat) := by fun_prop
    have hU' : ComputableInPolyTime (fun p : (Dt × ℕ) × ℕ => p.1.1.2)
        (encPair (encPair eD encUnary) encUnary) (encList encRat) := by fun_prop
    have hidx : ComputableInPolyTime (fun p : (Dt × ℕ) × ℕ => p.1.2 * kOf p.1.1.1.1.1 + p.2)
        (encPair (encPair eD encUnary) encUnary) encUnary := by fun_prop
    have hσx := getDq hσ' hidx
    have hUx := getDq hU' hidx
    have hclc : ComputableInPolyTime (fun p : (Dt × ℕ) × ℕ => (p.1.1.1.1.2.getD p.1.2 (0, 0)).2)
        (encPair (encPair eD encUnary) encUnary) encRat := by
      have := ComputableInPolyTime.listGetDWithInput hcl' (index := fun p : (Dt × ℕ) × ℕ => p.1.2)
        (by fun_prop) (0, 0)
      fun_prop
    have hbid : ComputableInPolyTime (fun p : (Dt × ℕ) × ℕ => bidAt p.1.1.1.1.1 p.2)
        (encPair (encPair eD encUnary) encUnary) encRat := bidAt_poly' hns' (by fun_prop)
    have hrow : ComputableInPolyTime (fun p : (Dt × ℕ) × ℕ => ((List.range (kOf p.1.1.1.1.1)).map
        fun a' => p.1.1.1.2.getD (p.1.2 * kOf p.1.1.1.1.1 + a') 0 *
          p.1.1.2.getD (p.1.2 * kOf p.1.1.1.1.1 + a') 0).sum)
        (encPair (encPair eD encUnary) encUnary) encRat := by
      refine rowSum_poly (f := fun r : ((Dt × ℕ) × ℕ) × ℕ =>
        r.1.1.1.1.2.getD (r.1.1.2 * kOf r.1.1.1.1.1.1 + r.2) 0 *
          r.1.1.1.2.getD (r.1.1.2 * kOf r.1.1.1.1.1.1 + r.2) 0) hK' ?_
      have hns'' : ComputableInPolyTime (fun r : ((Dt × ℕ) × ℕ) × ℕ => r.1.1.1.1.1.1)
          (encPair (encPair (encPair eD encUnary) encUnary) encUnary) eNs := by fun_prop
      have hK'' := kOf_poly' hns''
      have hidx' : ComputableInPolyTime (fun r : ((Dt × ℕ) × ℕ) × ℕ => r.1.1.2 * kOf r.1.1.1.1.1.1 + r.2)
          (encPair (encPair (encPair eD encUnary) encUnary) encUnary) encUnary := by fun_prop
      exact ComputableInPolyTime.rat_mul' (getDq (by fun_prop) hidx') (getDq (by fun_prop) hidx')
    have h0 : ComputableInPolyTime (fun _ : (Dt × ℕ) × ℕ => (0 : ℚ))
        (encPair (encPair eD encUnary) encUnary) encRat := .const _
    have hε : ComputableInPolyTime (fun _ : (Dt × ℕ) × ℕ => ε)
        (encPair (encPair eD encUnary) encUnary) encRat := .const _
    have t1 := ComputableInPolyTime.rat_le' h0 hσx
    have t2 := ComputableInPolyTime.rat_lt' hclc hbid
    have t3 : ComputableInPolyTime (fun p : (Dt × ℕ) × ℕ =>
        decide (p.1.1.1.2.getD (p.1.2 * kOf p.1.1.1.1.1 + p.2) 0 = 0))
        (encPair (encPair eD encUnary) encUnary) encBool :=
      ComputableInPolyTime.decide_eq' hσx h0
    have t4 := ComputableInPolyTime.rat_le' (ComputableInPolyTime.rat_sub' hUx hε) hrow
    fun_prop
  have h1 : ComputableInPolyTime (fun _ : Dt × ℕ => (1 : ℚ)) (encPair eD encUnary) encRat := .const _
  have t0 : ComputableInPolyTime (fun q : Dt × ℕ =>
      decide (((List.range (kOf q.1.1.1.1)).map fun a => q.1.1.2.getD (q.2 * kOf q.1.1.1.1 + a) 0).sum = 1))
      (encPair eD encUnary) encBool := ComputableInPolyTime.decide_eq' hrow1 h1
  fun_prop
def datOf (p : List ℕ × List ℚ) : Dt :=
  (((p.1, clonesL p.1), p.2), UL p.1 (clonesL p.1) p.2)
theorem datOf_poly : ComputableInPolyTime datOf (encPair eNs (encList encRat)) eD := by
  unfold datOf
  have hcl : ComputableInPolyTime (fun p : List ℕ × List ℚ => clonesL p.1)
      (encPair eNs (encList encRat)) eCl := clonesL_poly' (by fun_prop)
  have hU : ComputableInPolyTime (fun p : List ℕ × List ℚ => UL p.1 (clonesL p.1) p.2)
      (encPair eNs (encList encRat)) (encList encRat) :=
    UL_poly.comp (f := fun p : (List ℕ × List (ℕ × ℚ)) × List ℚ => UL p.1.1 p.1.2 p.2)
      (g := fun p : List ℕ × List ℚ => ((p.1, clonesL p.1), p.2)) (by fun_prop)
  fun_prop
theorem chk_poly (ε : ℚ) : ComputableInPolyTime (fun p : List ℕ × List ℚ => chk ε p.1 p.2)
    (encPair eNs (encList encRat)) encBool := by
  have h : (fun p : List ℕ × List ℚ => chk ε p.1 p.2) = fun p =>
      (List.range (datOf p).1.1.2.length).all fun c =>
        chkC ε (datOf p).1.1.1 (datOf p).1.1.2 (datOf p).1.2 (datOf p).2 c := by
    funext p; rfl
  rw [h]
  have hd := datOf_poly
  have hlen : ComputableInPolyTime (fun p : List ℕ × List ℚ => (datOf p).1.1.2.length)
      (encPair eNs (encList encRat)) encUnary := by fun_prop
  refine ComputableInPolyTime.allWithInput (ComputableInPolyTime.unary_range' hlen) ?_
  have hc := chkC_poly ε
  exact hc.comp (f := fun q : Dt × ℕ => chkC ε q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2 q.2)
    (g := fun q : (List ℕ × List ℚ) × ℕ => (datOf q.1, q.2))
    ((hd.comp (f := datOf) (g := fun q : (List ℕ × List ℚ) × ℕ => q.1)
      (ComputableInPolyTime.fst (encPair eNs (encList encRat)) encUnary)).prod
      (ComputableInPolyTime.snd (encPair eNs (encList encRat)) encUnary))
theorem sigOf_poly : ComputableInPolyTime (fun p : Bits × Bits => sigOf p.1 p.2)
    (encPair encBits encBits) (encList encRat) := by
  unfold sigOf
  have hs : ComputableInPolyTime (fun p : Bits × Bits => nsOf p.1) (encPair encBits encBits) eNs := by
    fun_prop
  have hcl := clonesL_poly' hs
  have hK := kOf_poly' hs
  have hn : ComputableInPolyTime (fun p : Bits × Bits => (clonesL (nsOf p.1)).length * kOf (nsOf p.1))
      (encPair encBits encBits) encUnary := by fun_prop
  refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.unary_range' hn) ?_
  have ht : ComputableInPolyTime (fun q : (Bits × Bits) × ℕ => nsOf q.1.2)
      (encPair (encPair encBits encBits) encUnary) eNs := by fun_prop
  exact ratAt_poly' ht (by fun_prop)
theorem checker_poly (vchk : Bits → Bool) (hv : ComputableInPolyTime vchk encBits encBool) (ε : ℚ) :
    ComputableInPolyTime (checker vchk ε) (encPair encBits encBits) encBool := by
  unfold checker witnessBound
  have hσ := sigOf_poly
  have hs : ComputableInPolyTime (fun p : Bits × Bits => nsOf p.1) (encPair encBits encBits) eNs := by
    fun_prop
  have hc : ComputableInPolyTime (fun p : Bits × Bits => chk ε (nsOf p.1) (sigOf p.1 p.2))
      (encPair encBits encBits) encBool :=
    (chk_poly ε).comp (f := fun p : List ℕ × List ℚ => chk ε p.1 p.2)
      (g := fun p : Bits × Bits => (nsOf p.1, sigOf p.1 p.2)) (hs.prod hσ)
  have hfl : ComputableInPolyTime (fun p : Bits × Bits => (sigOf p.1 p.2).flatMap ratCode)
      (encPair encBits encBits) (encList encNat) := by
    refine ComputableInPolyTime.flatMapWithInput (f := fun _ q => ratCode q) hσ ?_
    exact CKCodec.ratCode_poly'.comp (f := ratCode) (g := fun q : (Bits × Bits) × ℚ => q.2) (by fun_prop)
  have hpk : ComputableInPolyTime (fun p : Bits × Bits => pack ((sigOf p.1 p.2).flatMap ratCode))
      (encPair encBits encBits) encBits := CKCodec.pack_poly'.comp (f := pack) hfl
  have he : ComputableInPolyTime (fun p : Bits × Bits => decide (pack ((sigOf p.1 p.2).flatMap ratCode) = p.2))
      (encPair encBits encBits) encBool := ComputableInPolyTime.decide_eq' hpk (by fun_prop)
  have hvv : ComputableInPolyTime (fun p : Bits × Bits => vchk p.1) (encPair encBits encBits) encBool :=
    hv.comp (f := vchk) (g := fun p : Bits × Bits => p.1) (by fun_prop)
  have hl1 : ComputableInPolyTime (fun p : Bits × Bits => p.1.length) (encPair encBits encBits) encUnary :=
    (ComputableTidilyInPolyTime.length_bits).computableInPolyTime.comp (f := fun x : Bits => x.length)
      (g := fun p : Bits × Bits => p.1) (by fun_prop)
  have hl2 : ComputableInPolyTime (fun p : Bits × Bits => p.2.length) (encPair encBits encBits) encUnary :=
    (ComputableTidilyInPolyTime.length_bits).computableInPolyTime.comp (f := fun x : Bits => x.length)
      (g := fun p : Bits × Bits => p.2) (by fun_prop)
  have hw : ComputableInPolyTime (fun p : Bits × Bits => (p.1.length + (encodeRat ε).length + 2) ^ 6)
      (encPair encBits encBits) encUnary := by
    have hp := ComputableInPolyTime.unary_pow 6
    have hC : ComputableInPolyTime (fun _ : Bits × Bits => (encodeRat ε).length + 2)
        (encPair encBits encBits) encUnary := .const _
    have ha : ComputableInPolyTime (fun p : Bits × Bits => p.1.length + ((encodeRat ε).length + 2))
        (encPair encBits encBits) encUnary := ComputableInPolyTime.unary_add' hl1 hC
    have := hp.comp (f := fun n : ℕ => n ^ 6) ha
    simpa only [Nat.add_assoc, Function.comp_def] using this
  have hle := ComputableInPolyTime.unary_le' hl2 hw
  exact ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.bool_and' hle hvv) he) hc
end CorrelatedAuctionComplexity.Main.CKA
open CorrelatedAuctionComplexity.Main CorrelatedAuctionComplexity.Main.CKA
theorem solution (ε : ℚ) (hε : 0 < ε) :
    CookPvsNP.checkLang (CorrelatedAuctionComplexity.Main.dAuctionSearch ε).answer ∈
      CookPvsNP.P (Option (Bool ⊕ Bool)) := by
  obtain ⟨vchk, hvp, hvs⟩ := MemL.valid_check
  exact NetworkEquilibriumCLS.checkLang_mem_P_of_clib _ (checker vchk ε) (checker_poly vchk hvp ε)
    (fun x y => checker_spec vchk ε hvs x y)
