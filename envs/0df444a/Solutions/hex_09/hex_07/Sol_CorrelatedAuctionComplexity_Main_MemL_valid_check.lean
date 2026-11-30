-- Prove2me | solution 1 for CorrelatedAuctionComplexity.Main.MemL.valid_check
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T16:32:18.01522+00:00
-- url     : https://prove2.me/submissions/8a063c55-7af6-41bd-98b2-d22276488963

import Definitions.hex_ea.hex_86.Def_CorrelatedAuctionComplexity_Main_SearchProblems
import Definitions.hex_f6.hex_56.Def_LinearChoresCLS_LinearNashCodec
import Definitions.hex_83.hex_39.Def_BuhaiPapers_Background_PolyTime_Rat
import Definitions.hex_67.hex_82.Def_BuhaiPapers_Background_PolyTime_Lists
set_option autoImplicit false
namespace CorrelatedAuctionComplexity.Main.Codec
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
end CorrelatedAuctionComplexity.Main.Codec
set_option autoImplicit false
namespace CorrelatedAuctionComplexity.Main.VD
open Turing.MultiTapeTM
open Encoding (encRat)
open CorrelatedAuctionComplexity.Main.Codec
abbrev eNs : List ℕ ↪ List Bool := encList encNat
def nC (ns : List ℕ) : ℕ := min (ns.getD 0 0) ns.length
def bC (ns : List ℕ) : ℕ := min (ns.getD 1 0) ns.length
def mC (ns : List ℕ) : ℕ := min (ns.getD 2 0) ns.length
def blP (ns : List ℕ) (b : ℕ) : List ℚ := (List.range b).map fun j => ratAt ns (3 + 2 * j)
def vAt (ns : List ℕ) (n b d i : ℕ) : ℚ := ratAt ns (3 + 2 * b + d * (2 * n + 2) + 2 * i)
def atomCode (ns : List ℕ) (n b d : ℕ) : List ℕ :=
  ((List.range n).flatMap fun i => ratCode (vAt ns n b d i)) ++ ratCode (vAt ns n b d n)
def reencP (ns : List ℕ) (n b m : ℕ) : List ℕ :=
  [n, (blP ns b).dedup.length, m] ++
    (((blP ns b).dedup.mergeSort (fun x y => decide (x ≤ y))).flatMap ratCode) ++
    (List.range m).flatMap (fun d => atomCode ns n b d)
def valsP (ns : List ℕ) (n b m : ℕ) : List (List ℚ) :=
  (List.range m).map fun d => (List.range n).map fun i => vAt ns n b d i
def massesP (ns : List ℕ) (n b m : ℕ) : List ℚ :=
  (List.range m).map fun d => vAt ns n b d n
def wfP (ns : List ℕ) (n b m : ℕ) : Bool :=
  decide (0 < n) && decide ((0 : ℚ) ∈ blP ns b) &&
    (blP ns b).all (fun q => decide (0 ≤ q) && decide (q ≤ 1)) &&
    decide ((valsP ns n b m).dedup.length = (valsP ns n b m).length) &&
    (massesP ns n b m).all (fun q => decide (0 < q)) &&
    (valsP ns n b m).all (fun l => l.all fun q => decide (0 ≤ q) && decide (q ≤ 1)) &&
    decide ((massesP ns n b m).sum = 1)
def guardP (ns : List ℕ) : Bool :=
  decide (ns.getD 0 0 ≤ ns.length) && decide (ns.getD 1 0 ≤ ns.length) &&
    decide (ns.getD 2 0 ≤ ns.length) &&
    decide (ns.length = 3 + 2 * bC ns + mC ns * (2 * nC ns + 2))
def vchkL (ns : List ℕ) : Bool :=
  guardP ns && decide (reencP ns (nC ns) (bC ns) (mC ns) = ns) && wfP ns (nC ns) (bC ns) (mC ns)
def vchk (s : List Bool) : Bool := unpackOk s && vchkL (unpackL s)
section Poly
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
theorem nC_poly : ComputableInPolyTime nC eNs encUnary := capL_poly 0
theorem bC_poly : ComputableInPolyTime bC eNs encUnary := capL_poly 1
theorem mC_poly : ComputableInPolyTime mC eNs encUnary := capL_poly 2
theorem ratAt_polyP : ComputableInPolyTime (fun p : List ℕ × ℕ => ratAt p.1 p.2)
    (encPair eNs encUnary) encRat := ratAt_poly'
@[fun_prop] theorem ratAt_poly'' {α : Type} {e : α ↪ List Bool} {f : α → List ℕ} {i : α → ℕ}
    (hf : ComputableInPolyTime f e eNs) (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun a => ratAt (f a) (i a)) e encRat :=
  ratAt_polyP.comp (f := fun p : List ℕ × ℕ => ratAt p.1 p.2) (g := fun a => (f a, i a)) (hf.prod hi)
@[fun_prop] theorem ratCode_poly'' {α : Type} {e : α ↪ List Bool} {f : α → ℚ}
    (hf : ComputableInPolyTime f e encRat) :
    ComputableInPolyTime (fun a => ratCode (f a)) e eNs :=
  ratCode_poly'.comp (f := ratCode) (g := f) hf
@[fun_prop] theorem nC_poly' {α : Type} {e : α ↪ List Bool} {f : α → List ℕ}
    (hf : ComputableInPolyTime f e eNs) : ComputableInPolyTime (fun a => nC (f a)) e encUnary :=
  nC_poly.comp (f := nC) (g := f) hf
@[fun_prop] theorem bC_poly' {α : Type} {e : α ↪ List Bool} {f : α → List ℕ}
    (hf : ComputableInPolyTime f e eNs) : ComputableInPolyTime (fun a => bC (f a)) e encUnary :=
  bC_poly.comp (f := bC) (g := f) hf
@[fun_prop] theorem mC_poly' {α : Type} {e : α ↪ List Bool} {f : α → List ℕ}
    (hf : ComputableInPolyTime f e eNs) : ComputableInPolyTime (fun a => mC (f a)) e encUnary :=
  mC_poly.comp (f := mC) (g := f) hf
attribute [local irreducible] nC bC mC
abbrev eIn : List ℕ × ℕ × ℕ × ℕ ↪ List Bool := encPair eNs (encPair encUnary (encPair encUnary encUnary))
theorem vAt_poly : ComputableInPolyTime (fun p : (List ℕ × ℕ × ℕ × ℕ) × ℕ × ℕ =>
    vAt p.1.1 p.1.2.1 p.1.2.2.1 p.2.1 p.2.2) (encPair eIn (encPair encUnary encUnary)) encRat := by
  unfold vAt
  fun_prop
@[fun_prop] theorem vAt_poly' {α : Type} {e : α ↪ List Bool} {f : α → List ℕ} {n b d i : α → ℕ}
    (hf : ComputableInPolyTime f e eNs) (hn : ComputableInPolyTime n e encUnary)
    (hb : ComputableInPolyTime b e encUnary) (hd : ComputableInPolyTime d e encUnary)
    (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun a => vAt (f a) (n a) (b a) (d a) (i a)) e encRat :=
  vAt_poly.comp (f := fun p : (List ℕ × ℕ × ℕ × ℕ) × ℕ × ℕ =>
    vAt p.1.1 p.1.2.1 p.1.2.2.1 p.2.1 p.2.2)
    (g := fun a => ((f a, n a, b a, 0), d a, i a))
    ((hf.prod (hn.prod (hb.prod (ComputableInPolyTime.const 0)))).prod (hd.prod hi))
attribute [local irreducible] vAt
theorem blF_poly : ComputableInPolyTime (fun ns => blP ns (bC ns)) eNs (encList encRat) := by
  unfold blP
  fun_prop
theorem blD_poly : ComputableInPolyTime (fun ns => (blP ns (bC ns)).dedup) eNs (encList encRat) :=
  ComputableInPolyTime.listDedup blF_poly
theorem blS_poly : ComputableInPolyTime
    (fun ns => (blP ns (bC ns)).dedup.mergeSort (fun x y => decide (x ≤ y))) eNs (encList encRat) := by
  have hle : ComputableInPolyTime (fun p : List ℕ × ℚ × ℚ => decide (p.2.1 ≤ p.2.2))
      (encPair eNs (encPair encRat encRat)) encBool := by fun_prop
  exact ComputableInPolyTime.listMergeSort (le := fun _ a b => decide (a ≤ b)) blD_poly hle
    (fun _ a b c h1 h2 => by simp only [decide_eq_true_eq] at h1 h2 ⊢; exact h1.trans h2)
    (fun _ a b => by simpa only [Bool.or_eq_true, decide_eq_true_eq] using le_total a b)
theorem atomCode_poly : ComputableInPolyTime
    (fun p : List ℕ × ℕ => atomCode p.1 (nC p.1) (bC p.1) p.2) (encPair eNs encUnary) eNs := by
  unfold atomCode
  have h1 : ComputableInPolyTime (fun p : List ℕ × ℕ =>
      (List.range (nC p.1)).flatMap fun i => ratCode (vAt p.1 (nC p.1) (bC p.1) p.2 i))
      (encPair eNs encUnary) eNs := by
    refine ComputableInPolyTime.flatMapWithInput
      (f := fun (p : List ℕ × ℕ) (i : ℕ) => ratCode (vAt p.1 (nC p.1) (bC p.1) p.2 i))
      (list := fun (p : List ℕ × ℕ) => List.range (nC p.1)) (by fun_prop) (by fun_prop)
  have h2 : ComputableInPolyTime (fun p : List ℕ × ℕ => ratCode (vAt p.1 (nC p.1) (bC p.1) p.2 (nC p.1)))
      (encPair eNs encUnary) eNs := by fun_prop
  exact ComputableInPolyTime.listAppend' h1 h2
theorem reenc_poly : ComputableInPolyTime (fun ns => reencP ns (nC ns) (bC ns) (mC ns)) eNs eNs := by
  unfold reencP
  have hb : ComputableInPolyTime (fun ns => ((blP ns (bC ns)).dedup.mergeSort
      (fun x y => decide (x ≤ y))).flatMap ratCode) eNs eNs :=
    ComputableInPolyTime.flatMapWithInput (f := fun _ q => ratCode q) blS_poly (by fun_prop)
  have ha : ComputableInPolyTime (fun ns => (List.range (mC ns)).flatMap (fun d => atomCode ns (nC ns) (bC ns) d))
      eNs eNs :=
    ComputableInPolyTime.flatMapWithInput (f := fun ns d => atomCode ns (nC ns) (bC ns) d)
      (list := fun ns => List.range (mC ns)) (by fun_prop) atomCode_poly
  have hl : ComputableInPolyTime (fun ns => (blP ns (bC ns)).dedup.length) eNs encNat :=
    ComputableInPolyTime.unary_to_binary.comp ((ComputableInPolyTime.length_list encRat).comp blD_poly)
  have hn : ComputableInPolyTime (fun ns => nC ns) eNs encNat :=
    ComputableInPolyTime.unary_to_binary.comp nC_poly
  have hm : ComputableInPolyTime (fun ns => mC ns) eNs encNat :=
    ComputableInPolyTime.unary_to_binary.comp mC_poly
  have h3 : ComputableInPolyTime (fun ns => [nC ns, (blP ns (bC ns)).dedup.length, mC ns]) eNs eNs :=
    ComputableInPolyTime.cons' hn (ComputableInPolyTime.cons' hl
      (ComputableInPolyTime.cons' hm (ComputableInPolyTime.const [])))
  exact ComputableInPolyTime.listAppend' (ComputableInPolyTime.listAppend' h3 hb) ha
theorem valsF_poly : ComputableInPolyTime (fun ns => valsP ns (nC ns) (bC ns) (mC ns)) eNs
    (encList (encList encRat)) := by
  unfold valsP
  have hin : ComputableInPolyTime (fun p : List ℕ × ℕ =>
      (List.range (nC p.1)).map fun i => vAt p.1 (nC p.1) (bC p.1) p.2 i)
      (encPair eNs encUnary) (encList encRat) := by
    refine ComputableInPolyTime.mapWithInput
      (f := fun (p : List ℕ × ℕ) (i : ℕ) => vAt p.1 (nC p.1) (bC p.1) p.2 i)
      (list := fun (p : List ℕ × ℕ) => List.range (nC p.1)) (by fun_prop) (by fun_prop)
  exact ComputableInPolyTime.mapWithInput
    (f := fun (ns : List ℕ) (d : ℕ) => (List.range (nC ns)).map fun i => vAt ns (nC ns) (bC ns) d i)
    (list := fun ns => List.range (mC ns)) (by fun_prop) hin
theorem massesF_poly : ComputableInPolyTime (fun ns => massesP ns (nC ns) (bC ns) (mC ns)) eNs
    (encList encRat) := by
  unfold massesP
  fun_prop
theorem wfF_poly : ComputableInPolyTime (fun ns => wfP ns (nC ns) (bC ns) (mC ns)) eNs encBool := by
  unfold wfP
  have h1 := blF_poly
  have h2 := valsF_poly
  have h3 := massesF_poly
  have h4 : ComputableInPolyTime (fun ns => (valsP ns (nC ns) (bC ns) (mC ns)).dedup) eNs
      (encList (encList encRat)) := ComputableInPolyTime.listDedup valsF_poly
  have h5 : ComputableInPolyTime (fun ns => (massesP ns (nC ns) (bC ns) (mC ns)).sum) eNs encRat :=
    ComputableInPolyTime.rat_sum' massesF_poly
  have h6 : ComputableInPolyTime (fun ns => (valsP ns (nC ns) (bC ns) (mC ns)).all
      (fun l => l.all fun q => decide (0 ≤ q) && decide (q ≤ 1))) eNs encBool := by
    refine ComputableInPolyTime.allWithInput (test := fun _ l => l.all fun q => decide (0 ≤ q) && decide (q ≤ 1))
      h2 ?_
    exact ComputableInPolyTime.allWithInput
      (test := fun _ q => decide (0 ≤ q) && decide (q ≤ 1))
      (list := fun p : List ℕ × List ℚ => p.2) (by fun_prop) (by fun_prop)
  have h7 : ComputableInPolyTime (fun ns => (blP ns (bC ns)).all
      (fun q => decide (0 ≤ q) && decide (q ≤ 1))) eNs encBool :=
    ComputableInPolyTime.allWithInput (test := fun _ q => decide (0 ≤ q) && decide (q ≤ 1)) h1
      (by fun_prop)
  have h8 : ComputableInPolyTime (fun ns => (massesP ns (nC ns) (bC ns) (mC ns)).all
      (fun q => decide (0 < q))) eNs encBool :=
    ComputableInPolyTime.allWithInput (test := fun _ q => decide (0 < q)) h3 (by fun_prop)
  have h9 : ComputableInPolyTime (fun ns => decide ((0 : ℚ) ∈ blP ns (bC ns))) eNs encBool :=
    ComputableInPolyTime.decide_mem h1 (ComputableInPolyTime.const _)
  have h10 : ComputableInPolyTime (fun ns => decide (0 < nC ns)) eNs encBool := by fun_prop
  have h11 : ComputableInPolyTime (fun ns => decide ((valsP ns (nC ns) (bC ns) (mC ns)).dedup.length =
      (valsP ns (nC ns) (bC ns) (mC ns)).length)) eNs encBool := by
    have := (ComputableInPolyTime.length_list (encList encRat)).comp h4
    have := (ComputableInPolyTime.length_list (encList encRat)).comp h2
    fun_prop
  have h12 : ComputableInPolyTime (fun ns => decide ((massesP ns (nC ns) (bC ns) (mC ns)).sum = 1))
      eNs encBool := by fun_prop
  fun_prop
theorem guard_poly : ComputableInPolyTime guardP eNs encBool := by
  unfold guardP
  have h1 : ComputableInPolyTime (fun ns : List ℕ => ns.length) eNs encUnary :=
    ComputableInPolyTime.length_list encNat
  have h1b : ComputableInPolyTime (fun ns : List ℕ => ns.length) eNs encNat :=
    ComputableInPolyTime.unary_to_binary.comp h1
  have hg : ∀ j : ℕ, ComputableInPolyTime (fun ns : List ℕ => ns.getD j 0) eNs encNat := fun j =>
    ComputableInPolyTime.listGetDWithInput (ComputableInPolyTime.id')
      (ComputableInPolyTime.const j) 0
  have := hg 0
  have := hg 1
  have := hg 2
  fun_prop
theorem vchkL_poly : ComputableInPolyTime vchkL eNs encBool := by
  unfold vchkL
  have := guard_poly
  have := wfF_poly
  have := reenc_poly
  fun_prop
theorem vchk_poly : ComputableInPolyTime vchk encBits encBool := by
  unfold vchk
  have := vchkL_poly
  have := unpackOk_poly'
  have := unpackL_poly'
  fun_prop
end Poly
def mkA (ns : List ℕ) (n b m : ℕ) : DFPA (Fin n) where
  bids := (blP ns b).toFinset
  prior := (List.range m).map fun d => { value := fun i => vAt ns n b d i.val, mass := vAt ns n b d n }
theorem map_val_finRange (n : ℕ) : (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_getElem <;> simp
theorem flatMap_finRange {β : Type} (n : ℕ) (g : ℕ → List β) :
    (List.finRange n).flatMap (fun i => g i.val) = (List.range n).flatMap g := by
  rw [← map_val_finRange, List.flatMap_map]
theorem sort_toFinset_eq (l : List ℚ) :
    l.toFinset.sort (· ≤ ·) = l.dedup.mergeSort (fun x y => decide (x ≤ y)) := by
  rw [← Finset.sort_val, List.toFinset_val, Multiset.coe_sort]
theorem encodeD_mkA (ns : List ℕ) (n b m : ℕ) :
    encodeD (mkA ns n b m) = pack (reencP ns n b m) := by
  unfold encodeD reencP
  congr 1
  simp only [mkA, List.card_toFinset, List.length_map, List.length_range, sort_toFinset_eq,
    List.flatMap_map]
  congr 1
  apply List.flatMap_congr
  intro d _
  unfold atomCode
  rw [flatMap_finRange n (fun i => ratCode (vAt ns n b d i))]
theorem dedup_length_iff {α : Type} [DecidableEq α] (l : List α) :
    l.dedup.length = l.length ↔ l.Nodup := by
  constructor
  · intro h
    have := (List.dedup_sublist l).eq_of_length h
    rw [← this]; exact List.nodup_dedup l
  · intro h; rw [List.dedup_eq_self.2 h]
theorem wf_mkA (ns : List ℕ) (n b m : ℕ) :
    (mkA ns n b m).WellFormed 1 ↔ wfP ns n b m = true := by
  have hv : ((mkA ns n b m).prior.map PriorAtom.value).Nodup ↔ (valsP ns n b m).Nodup := by
    have he : valsP ns n b m = ((mkA ns n b m).prior.map PriorAtom.value).map List.ofFn := by
      simp only [valsP, mkA, List.map_map]
      apply List.map_congr_left
      intro d _
      simp only [Function.comp_apply, List.ofFn_eq_map]
      rw [← map_val_finRange, List.map_map]
      rfl
    rw [he, List.nodup_map_iff List.ofFn_injective]
  unfold DFPA.WellFormed
  rw [hv, ← dedup_length_iff]
  simp only [wfP, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Fin.pos_iff_nonempty,
    mkA, List.mem_toFinset, valsP, massesP, List.map_map, List.mem_map, List.mem_range,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, Function.comp_def]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, decide_eq_true h4⟩, fun d hd => (h5 d hd).1⟩, ?_⟩, decide_eq_true h6⟩
    intro d hd i hi
    exact (h5 d hd).2 ⟨i, hi⟩
  · rintro ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h7⟩, h6⟩
    exact ⟨h1, h2, h3, of_decide_eq_true h4, fun d hd => ⟨h5 d hd, fun i => h7 d hd i.val i.isLt⟩,
      of_decide_eq_true h6⟩
theorem decodeD_of_unpack (s : Bits) (ns : List ℕ) (hu : unpack s = some ns) :
    decodeD s = if (ns.getD 0 0 ≤ ns.length ∧ ns.getD 1 0 ≤ ns.length ∧ ns.getD 2 0 ≤ ns.length ∧
        ns.length = 3 + 2 * ns.getD 1 0 + ns.getD 2 0 * (2 * ns.getD 0 0 + 2)) then
      (if encodeD (mkA ns (ns.getD 0 0) (ns.getD 1 0) (ns.getD 2 0)) = s then
        some ⟨_, mkA ns (ns.getD 0 0) (ns.getD 1 0) (ns.getD 2 0)⟩ else none) else none := by
  unfold decodeD
  rw [hu]
  rfl
theorem vchk_iff (s : List Bool) : vchk s = true ↔
    ∃ (n : ℕ) (A : DFPA (Fin n)), decodeD s = some ⟨n, A⟩ ∧ A.WellFormed 1 := by
  constructor
  · intro h
    simp only [vchk, vchkL, Bool.and_eq_true] at h
    obtain ⟨hok, ⟨hg, hre⟩, hwf⟩ := h
    have hu := unpack_eq_some_of_ok s hok
    simp only [guardP, Bool.and_eq_true, decide_eq_true_eq] at hg
    obtain ⟨⟨⟨g0, g1⟩, g2⟩, g3⟩ := hg
    have hn : nC (unpackL s) = (unpackL s).getD 0 0 := min_eq_left g0
    have hb : bC (unpackL s) = (unpackL s).getD 1 0 := min_eq_left g1
    have hm : mC (unpackL s) = (unpackL s).getD 2 0 := min_eq_left g2
    rw [hn, hb, hm] at hre hwf
    rw [hb, hm, hn] at g3
    refine ⟨_, mkA (unpackL s) _ _ _, ?_, (wf_mkA _ _ _ _).2 hwf⟩
    rw [decodeD_of_unpack s _ hu, if_pos ⟨g0, g1, g2, g3⟩, if_pos]
    rw [encodeD_mkA, of_decide_eq_true hre, pack_unpackL_of_ok hok]
  · rintro ⟨n, A, hd, hwf⟩
    cases hu : unpack s with
    | none =>
      unfold decodeD at hd
      rw [hu] at hd
      exact absurd hd (by simp)
    | some ns =>
      rw [decodeD_of_unpack s ns hu] at hd
      split_ifs at hd with hg he
      obtain ⟨h1, h2⟩ := Sigma.mk.inj (Option.some.inj hd)
      subst h1
      have h3 := eq_of_heq h2
      subst h3
      have hok : unpackOk s = true := by simp [unpackOk, hu]
      have hL : unpackL s = ns := by simp [unpackL, hu]
      obtain ⟨g0, g1, g2, g3⟩ := hg
      have hn : nC ns = ns.getD 0 0 := min_eq_left g0
      have hb : bC ns = ns.getD 1 0 := min_eq_left g1
      have hm : mC ns = ns.getD 2 0 := min_eq_left g2
      have hre : reencP ns (ns.getD 0 0) (ns.getD 1 0) (ns.getD 2 0) = ns := by
        apply pack_injective
        rw [← encodeD_mkA, he, ← pack_of_unpack hu]
      simp only [vchk, vchkL, hok, hL, hn, hb, hm, Bool.true_and, Bool.and_eq_true]
      refine ⟨⟨?_, decide_eq_true hre⟩, (wf_mkA _ _ _ _).1 hwf⟩
      simp only [guardP, hn, hb, hm, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨⟨g0, g1⟩, g2⟩, g3⟩
theorem valid_check_sol : ∃ vchk : List Bool → Bool, ComputableInPolyTime vchk encBits encBool ∧
    ∀ s, vchk s = true ↔ ∃ (n : ℕ) (A : DFPA (Fin n)), decodeD s = some ⟨n, A⟩ ∧ A.WellFormed 1 :=
  ⟨vchk, vchk_poly, vchk_iff⟩
end CorrelatedAuctionComplexity.Main.VD
open CorrelatedAuctionComplexity.Main Turing.MultiTapeTM in
theorem solution : ∃ vchk : List Bool → Bool, ComputableInPolyTime vchk encBits encBool ∧
    ∀ s, vchk s = true ↔ ∃ (n : ℕ) (A : DFPA (Fin n)), decodeD s = some ⟨n, A⟩ ∧ A.WellFormed 1 :=
  CorrelatedAuctionComplexity.Main.VD.valid_check_sol
