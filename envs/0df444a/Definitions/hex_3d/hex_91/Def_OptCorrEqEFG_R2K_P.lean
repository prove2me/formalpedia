-- Prove2me | Definitions.hex_3d.hex_91.Def_OptCorrEqEFG_R2K_P
-- name    : OptCorrEqEFG_R2K_P
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-18T06:23:24.804481+00:00
-- url     : https://prove2.me/theorems/3d9175ea-04cb-5abc-9125-04e12911893e
-- title:
--   ETR ≤ bilinear feasibility: parser and gate semantics
-- statement:
--   Proof library for the polynomial-time reduction from the existential theory of the reals to bilinear feasibility on two simplices, given the Basu–Roy ball bound. It proves that the parser accepts exactly the codes of sentences, recovering the record list of the syntax tree, and that encoding is injective. It also proves that a sentence is true iff its gate system is solvable: atoms use $e=b-a$ and $e=z^2(b-a)-1$, conjunction uses $e_1^2+e_2^2$, disjunction uses $e_1e_2$, and negation exchanges the two values.
-- source:
--   Schaefer and Stefankovic, Fixed points, Nash equilibria, and the existential theory of the reals, Theory Comput. Syst. 60 (2017), Lemma 3.2; Berthelsen and Hansen, arXiv:2001.05196, Proposition 2 and Lemma 1, pp. 6-8; used for Theorem 2 of Cheval et al., arXiv:2507.11509v2

import Definitions.hex_3e.hex_cb.Def_OptCorrEqEFG_R2K_A
section PK_Sol2_PSEM
set_option autoImplicit false
namespace OptCorrEqEFG.R2.PSEM
open ApproxPolySatCH.Main ApproxPolySatCH.Main.Supplement OptCorrEqEFG.R2
theorem ofBits_bits (n : ℕ) : Turing.MultiTapeTM.ofBits n.bits = n := by
  induction n using Nat.binaryRec' with
  | zero => rfl
  | bit b n h ih =>
    rw [Nat.bits_append_bit n b h]
    simp only [Turing.MultiTapeTM.ofBits, List.foldr_cons] at ih ⊢
    rw [ih]
theorem bits_last (n : ℕ) (hn : n ≠ 0) : n.bits.getLast? = some true := by
  induction n using Nat.binaryRec' with
  | zero => exact absurd rfl hn
  | bit b n h ih =>
    rw [Nat.bits_append_bit n b h]
    by_cases h0 : n = 0
    · subst h0
      have : b = true := h rfl
      subst this; simp
    · rw [List.getLast?_cons, ih h0]; rfl
theorem idxOf_rep (m : ℕ) (r : Bits) : (List.replicate m true ++ false :: r).idxOf false = m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.replicate_succ, List.cons_append, List.idxOf_cons]
    simp [ih]
theorem enc_eq (n : ℕ) (r : Bits) :
    encodeNat n ++ r = List.replicate n.bits.length true ++ false :: (n.bits ++ r) := by
  simp [encodeNat]
theorem rdLen_enc (n : ℕ) (r : Bits) : rdLen (encodeNat n ++ r) = n.bits.length := by
  rw [rdLen, enc_eq, idxOf_rep]
theorem rdVal_enc (n : ℕ) (r : Bits) : rdVal (encodeNat n ++ r) = n := by
  rw [rdVal, rdLen_enc, enc_eq]
  have : (List.replicate n.bits.length true ++ false :: (n.bits ++ r)).drop (n.bits.length + 1)
      = n.bits ++ r := by
    rw [show List.replicate n.bits.length true ++ false :: (n.bits ++ r) =
      (List.replicate n.bits.length true ++ [false]) ++ (n.bits ++ r) by simp]
    exact List.drop_left' (by simp)
  rw [this, List.take_left' rfl, ofBits_bits]
theorem rdRest_enc (n : ℕ) (r : Bits) : rdRest (encodeNat n ++ r) = r := by
  rw [rdRest, rdLen_enc, enc_eq]
  have h1 : 2 * n.bits.length + 1 = (List.replicate n.bits.length true ++ [false] ++ n.bits).length := by
    simp; omega
  rw [h1]
  have : List.replicate n.bits.length true ++ false :: (n.bits ++ r) =
      (List.replicate n.bits.length true ++ [false] ++ n.bits) ++ r := by simp
  rw [this, List.drop_left]
theorem rdOk_enc (n : ℕ) (r : Bits) : rdOk (encodeNat n ++ r) = true := by
  simp only [rdOk, rdLen_enc, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq]
  refine ⟨by rw [enc_eq]; simp; omega, ?_⟩
  by_cases hn : n = 0
  · left; subst hn; simp
  · right
    have hl := bits_last n hn
    have hne : n.bits ≠ [] := by intro h; rw [h] at hl; simp at hl
    obtain ⟨m, hm⟩ : ∃ m, n.bits.length = m + 1 := ⟨n.bits.length - 1, by
      have := List.length_pos_of_ne_nil hne; omega⟩
    rw [enc_eq, List.getD_eq_getElem?_getD, hm]
    rw [List.getElem?_append_right (by simp)]
    simp only [List.length_replicate]
    rw [show 2 * (m + 1) - (m + 1) = (m + 1) by omega, List.getElem?_cons_succ,
      List.getElem?_append_left (by omega)]
    rw [List.getLast?_eq_getElem?, hm] at hl
    simp only [Nat.add_sub_cancel] at hl
    rw [hl]; rfl
theorem enc_len_pos (n : ℕ) : 0 < (encodeNat n).length := by simp [encodeNat]
theorem rdOk_sound (l : Bits) (h : rdOk l = true) : l = encodeNat (rdVal l) ++ rdRest l := by
  simp only [rdOk, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨hlen, hlast⟩ := h
  set m := rdLen l with hm
  have hm' : l.idxOf false = m := rfl
  have hlt : m < l.length := by omega
  have hpre : l.take m = List.replicate m true := by
    apply List.eq_replicate_iff.2
    refine ⟨by simp; omega, fun b hb => ?_⟩
    cases b
    · exfalso
      have hmem : false ∈ l := List.mem_of_mem_take hb
      have := (List.mem_take_iff_idxOf_lt hmem).1 hb
      omega
    · rfl
  have hfalse : l[m]'hlt = false := by
    have := List.idxOf_lt_length_iff.1 (by rw [hm']; exact hlt)
    have h2 := List.getElem_idxOf (by rw [hm']; exact hlt)
    simpa [hm'] using h2
  set body := (l.drop (m + 1)).take m with hbody
  have hbl : body.length = m := by simp [hbody]; omega
  have hbits : (rdVal l).bits = body := by
    rw [rdVal, ← hm, ← hbody, Turing.MultiTapeTM.bits_ofBits, List.rdropWhile_eq_self_iff]
    intro hne
    rcases hlast with h0 | h1
    · exact absurd (List.eq_nil_of_length_eq_zero (by omega)) hne
    · have hm0 : 0 < m := by have := List.length_pos_of_ne_nil hne; omega
      have : body.getLast hne = l[2 * m]'(by omega) := by
        rw [List.getLast_eq_getElem]
        simp only [hbody, List.getElem_take, List.getElem_drop]
        congr 1
        simp only [List.length_take, List.length_drop]
        omega
      rw [this]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)] at h1
      simp only [Option.getD_some] at h1
      simp [h1]
  have hsplit : l = l.take m ++ l[m] :: (body ++ l.drop (2 * m + 1)) := by
    have e2 : l.drop (2 * m + 1) = (l.drop (m + 1)).drop m := by
      rw [List.drop_drop]; congr 1; omega
    rw [e2, hbody, List.take_append_drop, ← List.drop_eq_getElem_cons hlt, List.take_append_drop]
  rw [rdRest, ← hm, encodeNat, hbits, hbl]
  conv_lhs => rw [hsplit, hpre, hfalse]
  simp
theorem rdVal_enc0 (n : ℕ) : rdVal (encodeNat n) = n := by simpa using rdVal_enc n []
theorem rdRest_enc0 (n : ℕ) : rdRest (encodeNat n) = [] := by simpa using rdRest_enc n []
theorem rdOk_enc0 (n : ℕ) : rdOk (encodeNat n) = true := by simpa using rdOk_enc n []
def Good (w : Bits) (nv : ℕ) (t : Task) : Prop :=
  if t.2.2 then ∃ φ : RealFormula nv, (w.drop t.1).take t.2.1 = φ.encode
  else ∃ τ : RealTerm nv, (w.drop t.1).take t.2.1 = τ.encode
theorem seg_sub (w : Bits) (p len : ℕ) (u v r : Bits) (hle : p + len ≤ w.length)
    (h : (w.drop p).take len = u ++ (v ++ r)) : (w.drop (p + u.length)).take v.length = v := by
  have hlen := congrArg List.length h
  simp only [List.length_take, List.length_drop, List.length_append] at hlen
  have e : (((w.drop p).take len).drop u.length).take v.length =
      (w.drop (p + u.length)).take v.length := by
    rw [List.drop_take, List.take_take, List.drop_drop]; congr 1; omega
  rw [← e, h]; simp
def nodeStep (w : Bits) (nv p len : ℕ) (fml : Bool) (rest : List Task) (acc : List Rec) (ok : Bool)
    (l : Bits) : PState :=
  let tag := rdVal l
  let r1 := rdRest l
  let la := rdVal r1
  let r2 := rdRest r1
  let r3 := r2.drop la
  let lb := rdVal r3
  let r4 := rdRest r3
  let pa := offOf p l r2
  let pb := offOf p l r4
  let okIn := decide (p + len ≤ w.length) && rdOk l
  if !fml && decide (tag ≤ 1) then
    (rest, acc ++ [(p, false, tag, 0, 0)], ok && okIn && r1.isEmpty)
  else if !fml && tag == 2 then
    (rest, acc ++ [(p, false, 2, la, 0)], ok && okIn && rdOk r1 && r2.isEmpty && decide (la < nv))
  else if fml && tag == 2 then
    (((pa, la, true) : Task) :: rest, acc ++ [(p, true, 2, pa, 0)],
      ok && okIn && rdOk r1 && r2.length == la)
  else if decide (tag ≤ 4) then
    let kid := fml && decide (3 ≤ tag)
    (((pa, la, kid) : Task) :: ((pb, lb, kid) : Task) :: rest, acc ++ [(p, fml, tag, pa, pb)],
      ok && okIn && rdOk r1 && decide (la ≤ r2.length) && rdOk r3 && r4.length == lb)
  else (rest, acc, false)
theorem step_cons (w : Bits) (nv p len : ℕ) (fml : Bool) (rest : List Task) (acc : List Rec) (ok : Bool) :
    step w nv ((p, len, fml) :: rest, acc, ok) = nodeStep w nv p len fml rest acc ok ((w.drop p).take len) :=
  rfl
theorem bin_decomp (w : Bits) (p len : ℕ) (l : Bits) (hl : (w.drop p).take len = l)
    (hle : p + len ≤ w.length) (h1 : rdOk l = true) (h2 : rdOk (rdRest l) = true)
    (h3 : rdVal (rdRest l) ≤ (rdRest (rdRest l)).length)
    (h4 : rdOk ((rdRest (rdRest l)).drop (rdVal (rdRest l))) = true)
    (h5 : (rdRest ((rdRest (rdRest l)).drop (rdVal (rdRest l)))).length =
      rdVal ((rdRest (rdRest l)).drop (rdVal (rdRest l)))) :
    ∃ A B : Bits, l = encodeNat (rdVal l) ++ (encodeNat A.length ++ (A ++ (encodeNat B.length ++ B))) ∧
      (w.drop (offOf p l (rdRest (rdRest l)))).take (rdVal (rdRest l)) = A ∧
      (w.drop (offOf p l (rdRest ((rdRest (rdRest l)).drop (rdVal (rdRest l)))))).take
        (rdVal ((rdRest (rdRest l)).drop (rdVal (rdRest l)))) = B := by
  set tag := rdVal l
  set r1 := rdRest l
  set la := rdVal r1
  set r2 := rdRest r1
  set r3 := r2.drop la
  set lb := rdVal r3
  set r4 := rdRest r3
  have d1 : l = encodeNat tag ++ r1 := rdOk_sound l h1
  have d2 : r1 = encodeNat la ++ r2 := rdOk_sound r1 h2
  set A := r2.take la with hAd
  have d3 : r2 = A ++ r3 := (List.take_append_drop la r2).symm
  have d4 : r3 = encodeNat lb ++ r4 := rdOk_sound r3 h4
  have hA : A.length = la := by simp [hAd]; omega
  have hfull : (w.drop p).take len = (encodeNat tag ++ encodeNat la) ++ (A ++ (encodeNat lb ++ r4)) := by
    rw [hl, d1, d2, d3, d4]; simp
  have hlen1 : l.length = (encodeNat tag).length + (encodeNat la).length + A.length +
      (encodeNat lb).length + r4.length := by
    rw [d1, d2, d3, d4]; simp; omega
  refine ⟨A, r4, ?_, ?_, ?_⟩
  · conv_lhs => rw [d1, d2, d3, d4]
    rw [hA, h5]
  · have := seg_sub w p len (encodeNat tag ++ encodeNat la) A (encodeNat lb ++ r4) hle hfull
    have ho : offOf p l r2 = p + (encodeNat tag ++ encodeNat la).length := by
      simp only [offOf, List.length_append]
      rw [d3, d4]; simp only [List.length_append]; omega
    rw [hA] at this; rw [ho]; exact this
  · have hfull' : (w.drop p).take len = (encodeNat tag ++ encodeNat la ++ A ++ encodeNat lb) ++ (r4 ++ []) := by
      rw [hfull]; simp
    have := seg_sub w p len _ r4 [] hle hfull'
    have ho : offOf p l r4 = p + (encodeNat tag ++ encodeNat la ++ A ++ encodeNat lb).length := by
      simp only [offOf, List.length_append]; omega
    rw [h5] at this; rw [ho]; exact this
theorem neg_decomp (w : Bits) (p len : ℕ) (l : Bits) (hl : (w.drop p).take len = l)
    (hle : p + len ≤ w.length) (h1 : rdOk l = true) (h2 : rdOk (rdRest l) = true)
    (h3 : (rdRest (rdRest l)).length = rdVal (rdRest l)) :
    ∃ A : Bits, l = encodeNat (rdVal l) ++ (encodeNat A.length ++ A) ∧
      (w.drop (offOf p l (rdRest (rdRest l)))).take (rdVal (rdRest l)) = A := by
  set tag := rdVal l
  set r1 := rdRest l
  set la := rdVal r1
  set r2 := rdRest r1
  have d1 : l = encodeNat tag ++ r1 := rdOk_sound l h1
  have d2 : r1 = encodeNat la ++ r2 := rdOk_sound r1 h2
  have hfull : (w.drop p).take len = (encodeNat tag ++ encodeNat la) ++ (r2 ++ []) := by
    rw [hl, d1, d2]; simp
  refine ⟨r2, ?_, ?_⟩
  · conv_lhs => rw [d1, d2]
    rw [h3]
  · have := seg_sub w p len _ r2 [] hle hfull
    have ho : offOf p l r2 = p + (encodeNat tag ++ encodeNat la).length := by
      simp only [offOf, List.length_append]
      rw [d1, d2]; simp; omega
    rw [h3] at this; rw [ho]; exact this
section
variable (w : Bits) (nv p len : ℕ) (fml : Bool) (rest : List Task) (acc : List Rec) (ok : Bool) (l : Bits)
theorem ns_leaf (hf : fml = false) (h1 : rdVal l ≤ 1) : nodeStep w nv p len fml rest acc ok l =
    (rest, acc ++ [(p, false, rdVal l, 0, 0)], ok && (decide (p + len ≤ w.length) && rdOk l) && (rdRest l).isEmpty) := by
  subst hf; simp [nodeStep, h1]
theorem ns_var (hf : fml = false) (h2 : rdVal l = 2) : nodeStep w nv p len fml rest acc ok l =
    (rest, acc ++ [(p, false, 2, rdVal (rdRest l), 0)], ok && (decide (p + len ≤ w.length) && rdOk l) &&
      rdOk (rdRest l) && (rdRest (rdRest l)).isEmpty && decide (rdVal (rdRest l) < nv)) := by
  subst hf; simp [nodeStep, h2]
theorem ns_neg (hf : fml = true) (h2 : rdVal l = 2) : nodeStep w nv p len fml rest acc ok l =
    ((offOf p l (rdRest (rdRest l)), rdVal (rdRest l), true) :: rest,
      acc ++ [(p, true, 2, offOf p l (rdRest (rdRest l)), 0)],
      ok && (decide (p + len ≤ w.length) && rdOk l) && rdOk (rdRest l) &&
        ((rdRest (rdRest l)).length == rdVal (rdRest l))) := by
  subst hf; simp [nodeStep, h2]
theorem ns_bin (hc : ¬ (fml = false ∧ rdVal l ≤ 1)) (h2 : rdVal l ≠ 2) (h4 : rdVal l ≤ 4) :
    nodeStep w nv p len fml rest acc ok l =
    ((offOf p l (rdRest (rdRest l)), rdVal (rdRest l), fml && decide (3 ≤ rdVal l)) ::
      (offOf p l (rdRest ((rdRest (rdRest l)).drop (rdVal (rdRest l)))),
        rdVal ((rdRest (rdRest l)).drop (rdVal (rdRest l))), fml && decide (3 ≤ rdVal l)) :: rest,
      acc ++ [(p, fml, rdVal l, offOf p l (rdRest (rdRest l)),
        offOf p l (rdRest ((rdRest (rdRest l)).drop (rdVal (rdRest l)))))],
      ok && (decide (p + len ≤ w.length) && rdOk l) && rdOk (rdRest l) &&
        decide (rdVal (rdRest l) ≤ (rdRest (rdRest l)).length) &&
        rdOk ((rdRest (rdRest l)).drop (rdVal (rdRest l))) &&
        ((rdRest ((rdRest (rdRest l)).drop (rdVal (rdRest l)))).length ==
          rdVal ((rdRest (rdRest l)).drop (rdVal (rdRest l))))) := by
  cases fml
  · have : ¬ rdVal l ≤ 1 := fun h => hc ⟨rfl, h⟩
    simp [nodeStep, this, h2, h4]
  · simp [nodeStep, h2, h4]
theorem ns_bad (h4 : ¬ rdVal l ≤ 4) : nodeStep w nv p len fml rest acc ok l = (rest, acc, false) := by
  have h1 : ¬ rdVal l ≤ 1 := by omega
  have h2 : rdVal l ≠ 2 := by omega
  cases fml <;> simp [nodeStep, h1, h2, h4]
end
theorem step_sound (w : Bits) (nv p len : ℕ) (fml : Bool) (rest : List Task) (acc : List Rec) (ok : Bool)
    (h : (step w nv ((p, len, fml) :: rest, acc, ok)).2.2 = true) :
    ok = true ∧ ∃ new : List Task, (step w nv ((p, len, fml) :: rest, acc, ok)).1 = new ++ rest ∧
      ((∀ t' ∈ new, Good w nv t') → Good w nv (p, len, fml)) := by
  rw [step_cons] at h ⊢
  simp only [Good]
  generalize hl : List.take len (List.drop p w) = l at h ⊢
  by_cases c4 : rdVal l ≤ 4
  swap
  · rw [ns_bad w nv p len fml rest acc ok l c4] at h; simp at h
  by_cases c1 : fml = false ∧ rdVal l ≤ 1
  · obtain ⟨rfl, c1⟩ := c1
    rw [ns_leaf w nv p len false rest acc ok l rfl c1] at h ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at h
    obtain ⟨⟨hok, hle, h1⟩, he⟩ := h
    refine ⟨hok, [], by simp, fun _ => ?_⟩
    simp only [Bool.false_eq_true, if_false]
    have d := rdOk_sound l h1
    rw [he, List.append_nil] at d
    interval_cases hv : rdVal l
    · exact ⟨.zero, by rw [d]; rfl⟩
    · exact ⟨.one, by rw [d]; rfl⟩
  by_cases c2 : rdVal l = 2
  · cases fml
    · rw [ns_var w nv p len false rest acc ok l rfl c2] at h ⊢
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at h
      obtain ⟨⟨⟨⟨hok, hle, h1⟩, h2⟩, he⟩, hnv⟩ := h
      refine ⟨hok, [], by simp, fun _ => ?_⟩
      simp only [Bool.false_eq_true, if_false]
      have d := rdOk_sound l h1
      have d2 := rdOk_sound (rdRest l) h2
      rw [he, List.append_nil] at d2
      rw [c2, d2] at d
      exact ⟨.var ⟨_, hnv⟩, d⟩
    · rw [ns_neg w nv p len true rest acc ok l rfl c2] at h ⊢
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      obtain ⟨⟨⟨hok, hle, h1⟩, h2⟩, h3⟩ := h
      refine ⟨hok, [_], rfl, fun hc => ?_⟩
      obtain ⟨A, hA', hA⟩ := neg_decomp w p len l hl hle h1 h2 h3
      have gA := hc _ (List.mem_cons_self ..)
      simp only [if_true] at gA ⊢
      obtain ⟨TA, hTA⟩ := gA
      rw [hA] at hTA; subst hTA
      rw [c2] at hA'
      exact ⟨.neg TA, by rw [hA']; rfl⟩
  · rw [ns_bin w nv p len fml rest acc ok l c1 c2 c4] at h ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨hok, hle, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := h
    refine ⟨hok, [_, _], rfl, fun hc => ?_⟩
    obtain ⟨A, B, hAB, hA, hB⟩ := bin_decomp w p len l hl hle h1 h2 h3 h4 h5
    have gA := hc _ (List.mem_cons_self ..)
    have gB := hc _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    cases fml
    · simp only [Bool.false_and, Bool.false_eq_true, if_false] at gA gB ⊢
      obtain ⟨TA, hTA⟩ := gA
      obtain ⟨TB, hTB⟩ := gB
      rw [hA] at hTA; rw [hB] at hTB
      subst hTA hTB
      have : rdVal l = 3 ∨ rdVal l = 4 := by
        have : ¬ rdVal l ≤ 1 := fun h => c1 ⟨rfl, h⟩
        omega
      rcases this with h34 | h34 <;> rw [h34] at hAB
      · exact ⟨.add TA TB, by rw [hAB]; simp [RealTerm.encode, frame]⟩
      · exact ⟨.mul TA TB, by rw [hAB]; simp [RealTerm.encode, frame]⟩
    · simp only [Bool.true_and, if_true] at gA gB ⊢
      by_cases c3 : 3 ≤ rdVal l
      · simp only [c3, decide_true, if_true] at gA gB
        obtain ⟨TA, hTA⟩ := gA
        obtain ⟨TB, hTB⟩ := gB
        rw [hA] at hTA; rw [hB] at hTB
        subst hTA hTB
        have : rdVal l = 3 ∨ rdVal l = 4 := by omega
        rcases this with h34 | h34 <;> rw [h34] at hAB
        · exact ⟨.conj TA TB, by rw [hAB]; simp [RealFormula.encode, frame]⟩
        · exact ⟨.disj TA TB, by rw [hAB]; simp [RealFormula.encode, frame]⟩
      · simp only [c3, decide_false, Bool.false_eq_true, if_false] at gA gB
        obtain ⟨TA, hTA⟩ := gA
        obtain ⟨TB, hTB⟩ := gB
        rw [hA] at hTA; rw [hB] at hTB
        subst hTA hTB
        have : rdVal l = 0 ∨ rdVal l = 1 := by omega
        rcases this with h34 | h34 <;> rw [h34] at hAB
        · exact ⟨.equal TA TB, by rw [hAB]; simp [RealFormula.encode, frame]⟩
        · exact ⟨.less TA TB, by rw [hAB]; simp [RealFormula.encode, frame]⟩
theorem step_bin (w : Bits) (nv p len : ℕ) (fml : Bool) (rest : List Task) (acc : List Rec) (ok : Bool)
    (tag : ℕ) (A B : Bits)
    (hseg : (w.drop p).take len = encodeNat tag ++ (encodeNat A.length ++ (A ++ (encodeNat B.length ++ B))))
    (hle : p + len ≤ w.length)
    (hk : (fml = false ∧ (tag = 3 ∨ tag = 4)) ∨ (fml = true ∧ (tag = 0 ∨ tag = 1 ∨ tag = 3 ∨ tag = 4))) :
    step w nv ((p, len, fml) :: rest, acc, ok) =
      ((p + (encodeNat tag).length + (encodeNat A.length).length, A.length, fml && decide (3 ≤ tag)) ::
        (p + (encodeNat tag).length + (encodeNat A.length).length + A.length + (encodeNat B.length).length,
          B.length, fml && decide (3 ≤ tag)) :: rest,
       acc ++ [(p, fml, tag, p + (encodeNat tag).length + (encodeNat A.length).length,
          p + (encodeNat tag).length + (encodeNat A.length).length + A.length + (encodeNat B.length).length)],
       ok) := by
  have hoffA : offOf p (encodeNat tag ++ (encodeNat A.length ++ (A ++ (encodeNat B.length ++ B))))
      (A ++ (encodeNat B.length ++ B)) = p + (encodeNat tag).length + (encodeNat A.length).length := by
    simp only [offOf, List.length_append]; omega
  have hoffB : offOf p (encodeNat tag ++ (encodeNat A.length ++ (A ++ (encodeNat B.length ++ B)))) B
      = p + (encodeNat tag).length + (encodeNat A.length).length + A.length + (encodeNat B.length).length := by
    simp only [offOf, List.length_append]; omega
  rcases hk with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl | rfl | rfl⟩ <;>
  · simp only [step, hseg, rdVal_enc, rdRest_enc, rdOk_enc, List.drop_left, hoffA, hoffB, hle,
      reduceCtorEq, if_false, List.headD_cons, List.tail_cons]
    simp
theorem step_nil (w : Bits) (nv : ℕ) (acc : List Rec) (ok : Bool) : step w nv ([], acc, ok) = ([], acc, ok) := by
  simp [step]
theorem iter_nil (w : Bits) (nv : ℕ) (acc : List Rec) (ok : Bool) (f : ℕ) :
    (step w nv)^[f] ([], acc, ok) = ([], acc, ok) :=
  Function.iterate_fixed (step_nil w nv acc ok) f
theorem run_sound (w : Bits) (nv : ℕ) : ∀ (f : ℕ) (ts : List Task) (acc : List Rec) (ok : Bool),
    ((step w nv)^[f] (ts, acc, ok)).1 = [] → ((step w nv)^[f] (ts, acc, ok)).2.2 = true →
    ok = true ∧ ∀ t ∈ ts, Good w nv t := by
  intro f
  induction f with
  | zero =>
    intro ts acc ok h1 h2
    simp only [Function.iterate_zero, id] at h1 h2
    subst h1; exact ⟨h2, by simp⟩
  | succ f ih =>
    intro ts acc ok h1 h2
    rw [Function.iterate_succ_apply] at h1 h2
    cases ts with
    | nil =>
      rw [step_nil] at h1 h2
      exact ⟨(ih _ _ _ h1 h2).1, by simp⟩
    | cons t rest =>
      obtain ⟨p, len, fml⟩ := t
      set s1 := step w nv ((p, len, fml) :: rest, acc, ok) with hs1
      have e : s1 = (s1.1, s1.2.1, s1.2.2) := rfl
      rw [e] at h1 h2
      obtain ⟨hok1, hall⟩ := ih _ _ _ h1 h2
      obtain ⟨hok, new, hnew, himp⟩ := step_sound w nv p len fml rest acc ok hok1
      rw [← hs1] at hnew
      rw [hnew] at hall
      refine ⟨hok, ?_⟩
      intro t ht
      rcases List.mem_cons.1 ht with rfl | ht
      · exact himp (fun t' h' => hall t' (List.mem_append_left _ h'))
      · exact hall t (List.mem_append_right _ ht)
def GoodR (w : Bits) (nv : ℕ) (t : Task) (rs : List Rec) : Prop :=
  t.1 + t.2.1 ≤ w.length ∧
    (if t.2.2 then ∃ φ : RealFormula nv, (w.drop t.1).take t.2.1 = φ.encode ∧ rs = fmlRecs t.1 φ
     else ∃ τ : RealTerm nv, (w.drop t.1).take t.2.1 = τ.encode ∧ rs = termRecs t.1 τ)
theorem child_seg (w : Bits) (p len : ℕ) (u v r : Bits) (hle : p + len ≤ w.length)
    (h : (w.drop p).take len = u ++ (v ++ r)) :
    p + u.length + v.length ≤ w.length ∧ (w.drop (p + u.length)).take v.length = v := by
  refine ⟨?_, seg_sub w p len u v r hle h⟩
  have hlen := congrArg List.length h
  simp only [List.length_take, List.length_drop, List.length_append] at hlen
  omega
theorem step_leaf (w : Bits) (nv p len : ℕ) (rest : List Task) (acc : List Rec) (ok : Bool) (tag : ℕ)
    (hseg : (w.drop p).take len = encodeNat tag) (hle : p + len ≤ w.length) (ht : tag ≤ 1) :
    step w nv ((p, len, false) :: rest, acc, ok) = (rest, acc ++ [(p, false, tag, 0, 0)], ok) := by
  rw [step_cons, hseg, ns_leaf w nv p len false rest acc ok _ rfl (by rw [rdVal_enc0]; exact ht)]
  simp [rdVal_enc0, rdRest_enc0, rdOk_enc0, hle]
theorem step_var (w : Bits) (nv p len : ℕ) (rest : List Task) (acc : List Rec) (ok : Bool) (i : ℕ)
    (hseg : (w.drop p).take len = encodeNat 2 ++ encodeNat i) (hle : p + len ≤ w.length) (hi : i < nv) :
    step w nv ((p, len, false) :: rest, acc, ok) = (rest, acc ++ [(p, false, 2, i, 0)], ok) := by
  rw [step_cons, hseg, ns_var w nv p len false rest acc ok _ rfl (by rw [rdVal_enc])]
  simp [rdVal_enc, rdRest_enc, rdOk_enc, rdVal_enc0, rdRest_enc0, rdOk_enc0, hle, hi]
theorem step_neg (w : Bits) (nv p len : ℕ) (rest : List Task) (acc : List Rec) (ok : Bool) (A : Bits)
    (hseg : (w.drop p).take len = encodeNat 2 ++ (encodeNat A.length ++ A)) (hle : p + len ≤ w.length) :
    step w nv ((p, len, true) :: rest, acc, ok) =
      ((p + (encodeNat 2).length + (encodeNat A.length).length, A.length, true) :: rest,
        acc ++ [(p, true, 2, p + (encodeNat 2).length + (encodeNat A.length).length, 0)], ok) := by
  have ho : offOf p (encodeNat 2 ++ (encodeNat A.length ++ A)) A =
      p + (encodeNat 2).length + (encodeNat A.length).length := by
    simp only [offOf, List.length_append]; omega
  rw [step_cons, hseg, ns_neg w nv p len true rest acc ok _ rfl (by rw [rdVal_enc])]
  simp [rdVal_enc, rdRest_enc, rdOk_enc, hle, ho]
theorem bin_node (w : Bits) (nv p len : ℕ) (fml : Bool) (tag : ℕ) (A B : Bits) (rs rsA rsB : List Rec)
    (hs : (w.drop p).take len = encodeNat tag ++ (encodeNat A.length ++ (A ++ (encodeNat B.length ++ B))))
    (hle : p + len ≤ w.length)
    (hk : (fml = false ∧ (tag = 3 ∨ tag = 4)) ∨ (fml = true ∧ (tag = 0 ∨ tag = 1 ∨ tag = 3 ∨ tag = 4)))
    (hrs : rs = (p, fml, tag, p + (encodeNat tag).length + (encodeNat A.length).length,
      p + (encodeNat tag).length + (encodeNat A.length).length + A.length + (encodeNat B.length).length) ::
      (rsA ++ rsB))
    (gA : GoodR w nv (p + (encodeNat tag).length + (encodeNat A.length).length, A.length,
      fml && decide (3 ≤ tag)) rsA)
    (gB : GoodR w nv (p + (encodeNat tag).length + (encodeNat A.length).length + A.length +
      (encodeNat B.length).length, B.length, fml && decide (3 ≤ tag)) rsB) :
    ∃ (r0 : Rec) (ch : List (Task × List Rec)), rs = r0 :: (ch.map Prod.snd).flatten ∧
      (∀ c ∈ ch, GoodR w nv c.1 c.2) ∧
      ∀ rest acc ok, step w nv ((p, len, fml) :: rest, acc, ok) = (ch.map Prod.fst ++ rest, acc ++ [r0], ok) := by
  refine ⟨(p, fml, tag, p + (encodeNat tag).length + (encodeNat A.length).length,
      p + (encodeNat tag).length + (encodeNat A.length).length + A.length + (encodeNat B.length).length),
    [((p + (encodeNat tag).length + (encodeNat A.length).length, A.length, fml && decide (3 ≤ tag)), rsA),
     ((p + (encodeNat tag).length + (encodeNat A.length).length + A.length + (encodeNat B.length).length,
       B.length, fml && decide (3 ≤ tag)), rsB)], by rw [hrs]; simp, ?_, fun rest acc ok => ?_⟩
  · intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact gA
    · exact gB
  · rw [step_bin w nv p len fml rest acc ok tag A B hs hle hk]
    simp
theorem kids (w : Bits) (p len : ℕ) (tag : ℕ) (A B : Bits)
    (hs : (w.drop p).take len = encodeNat tag ++ (encodeNat A.length ++ (A ++ (encodeNat B.length ++ B))))
    (hle : p + len ≤ w.length) :
    (p + (encodeNat tag).length + (encodeNat A.length).length + A.length ≤ w.length ∧
      (w.drop (p + (encodeNat tag).length + (encodeNat A.length).length)).take A.length = A) ∧
    (p + (encodeNat tag).length + (encodeNat A.length).length + A.length + (encodeNat B.length).length +
      B.length ≤ w.length ∧
      (w.drop (p + (encodeNat tag).length + (encodeNat A.length).length + A.length +
        (encodeNat B.length).length)).take B.length = B) := by
  obtain ⟨hA1, hA2⟩ := child_seg w p len (encodeNat tag ++ encodeNat A.length) A (encodeNat B.length ++ B) hle (by rw [hs]; simp)
  obtain ⟨hB1, hB2⟩ := child_seg w p len (encodeNat tag ++ encodeNat A.length ++ A ++
    encodeNat B.length) B [] hle (by rw [hs]; simp)
  simp only [List.length_append, ← Nat.add_assoc] at hA1 hA2 hB1 hB2
  exact ⟨⟨hA1, hA2⟩, ⟨hB1, hB2⟩⟩
theorem node_step (w : Bits) (nv : ℕ) (t : Task) (rs : List Rec) (hg : GoodR w nv t rs) :
    ∃ (r0 : Rec) (ch : List (Task × List Rec)), rs = r0 :: (ch.map Prod.snd).flatten ∧
      (∀ c ∈ ch, GoodR w nv c.1 c.2) ∧
      ∀ rest acc ok, step w nv (t :: rest, acc, ok) = (ch.map Prod.fst ++ rest, acc ++ [r0], ok) := by
  obtain ⟨p, len, fml⟩ := t
  obtain ⟨hle, hg⟩ := hg
  simp only at hle hg
  cases fml
  · simp only [Bool.false_eq_true, if_false] at hg
    obtain ⟨τ, hseg, rfl⟩ := hg
    cases τ with
    | zero =>
      exact ⟨(p, false, 0, 0, 0), [], by simp [termRecs], by simp, fun rest acc ok => by
        rw [step_leaf w nv p len rest acc ok 0 (by rw [hseg]; rfl) hle (by omega)]; simp⟩
    | one =>
      exact ⟨(p, false, 1, 0, 0), [], by simp [termRecs], by simp, fun rest acc ok => by
        rw [step_leaf w nv p len rest acc ok 1 (by rw [hseg]; rfl) hle (by omega)]; simp⟩
    | var i =>
      exact ⟨(p, false, 2, i.val, 0), [], by simp [termRecs], by simp, fun rest acc ok => by
        rw [step_var w nv p len rest acc ok i.val (by rw [hseg]; rfl) hle i.isLt]; simp⟩
    | add a b =>
      have hs : (w.drop p).take len = encodeNat 3 ++ (encodeNat a.encode.length ++ (a.encode ++
          (encodeNat b.encode.length ++ b.encode))) := by rw [hseg]; simp [RealTerm.encode, frame]
      obtain ⟨⟨hA1, hA2⟩, ⟨hB1, hB2⟩⟩ := kids w p len 3 _ _ hs hle
      exact bin_node w nv p len false 3 _ _ _ _ _ hs hle (Or.inl ⟨rfl, Or.inl rfl⟩) rfl
        ⟨hA1, by simp only [Bool.false_and, Bool.false_eq_true, if_false]; exact ⟨a, hA2, rfl⟩⟩
        ⟨hB1, by simp only [Bool.false_and, Bool.false_eq_true, if_false]; exact ⟨b, hB2, rfl⟩⟩
    | mul a b =>
      have hs : (w.drop p).take len = encodeNat 4 ++ (encodeNat a.encode.length ++ (a.encode ++
          (encodeNat b.encode.length ++ b.encode))) := by rw [hseg]; simp [RealTerm.encode, frame]
      obtain ⟨⟨hA1, hA2⟩, ⟨hB1, hB2⟩⟩ := kids w p len 4 _ _ hs hle
      exact bin_node w nv p len false 4 _ _ _ _ _ hs hle (Or.inl ⟨rfl, Or.inr rfl⟩) rfl
        ⟨hA1, by simp only [Bool.false_and, Bool.false_eq_true, if_false]; exact ⟨a, hA2, rfl⟩⟩
        ⟨hB1, by simp only [Bool.false_and, Bool.false_eq_true, if_false]; exact ⟨b, hB2, rfl⟩⟩
  · simp only [if_true] at hg
    obtain ⟨φ, hseg, rfl⟩ := hg
    cases φ with
    | equal a b =>
      have hs : (w.drop p).take len = encodeNat 0 ++ (encodeNat a.encode.length ++ (a.encode ++
          (encodeNat b.encode.length ++ b.encode))) := by rw [hseg]; simp [RealFormula.encode, frame]
      obtain ⟨⟨hA1, hA2⟩, ⟨hB1, hB2⟩⟩ := kids w p len 0 _ _ hs hle
      exact bin_node w nv p len true 0 _ _ _ _ _ hs hle (Or.inr ⟨rfl, Or.inl rfl⟩) rfl
        ⟨hA1, by simp only [Bool.true_and]; simp; exact ⟨a, hA2, rfl⟩⟩
        ⟨hB1, by simp only [Bool.true_and]; simp; exact ⟨b, hB2, rfl⟩⟩
    | less a b =>
      have hs : (w.drop p).take len = encodeNat 1 ++ (encodeNat a.encode.length ++ (a.encode ++
          (encodeNat b.encode.length ++ b.encode))) := by rw [hseg]; simp [RealFormula.encode, frame]
      obtain ⟨⟨hA1, hA2⟩, ⟨hB1, hB2⟩⟩ := kids w p len 1 _ _ hs hle
      exact bin_node w nv p len true 1 _ _ _ _ _ hs hle (Or.inr ⟨rfl, Or.inr (Or.inl rfl)⟩) rfl
        ⟨hA1, by simp only [Bool.true_and]; simp; exact ⟨a, hA2, rfl⟩⟩
        ⟨hB1, by simp only [Bool.true_and]; simp; exact ⟨b, hB2, rfl⟩⟩
    | conj a b =>
      have hs : (w.drop p).take len = encodeNat 3 ++ (encodeNat a.encode.length ++ (a.encode ++
          (encodeNat b.encode.length ++ b.encode))) := by rw [hseg]; simp [RealFormula.encode, frame]
      obtain ⟨⟨hA1, hA2⟩, ⟨hB1, hB2⟩⟩ := kids w p len 3 _ _ hs hle
      exact bin_node w nv p len true 3 _ _ _ _ _ hs hle (Or.inr ⟨rfl, Or.inr (Or.inr (Or.inl rfl))⟩) rfl
        ⟨hA1, by simp only [Bool.true_and]; simp; exact ⟨a, hA2, rfl⟩⟩
        ⟨hB1, by simp only [Bool.true_and]; simp; exact ⟨b, hB2, rfl⟩⟩
    | disj a b =>
      have hs : (w.drop p).take len = encodeNat 4 ++ (encodeNat a.encode.length ++ (a.encode ++
          (encodeNat b.encode.length ++ b.encode))) := by rw [hseg]; simp [RealFormula.encode, frame]
      obtain ⟨⟨hA1, hA2⟩, ⟨hB1, hB2⟩⟩ := kids w p len 4 _ _ hs hle
      exact bin_node w nv p len true 4 _ _ _ _ _ hs hle (Or.inr ⟨rfl, Or.inr (Or.inr (Or.inr rfl))⟩) rfl
        ⟨hA1, by simp only [Bool.true_and]; simp; exact ⟨a, hA2, rfl⟩⟩
        ⟨hB1, by simp only [Bool.true_and]; simp; exact ⟨b, hB2, rfl⟩⟩
    | neg a =>
      have hs : (w.drop p).take len = encodeNat 2 ++ (encodeNat a.encode.length ++ a.encode) := by
        rw [hseg]; simp [RealFormula.encode, frame]
      obtain ⟨hA1, hA2⟩ := child_seg w p len (encodeNat 2 ++ encodeNat a.encode.length) a.encode [] hle
        (by rw [hs]; simp)
      simp only [List.length_append, ← Nat.add_assoc] at hA1 hA2
      refine ⟨(p, true, 2, p + (encodeNat 2).length + (encodeNat a.encode.length).length, 0),
        [((p + (encodeNat 2).length + (encodeNat a.encode.length).length, a.encode.length, true),
          fmlRecs (p + (encodeNat 2).length + (encodeNat a.encode.length).length) a)],
        by simp [fmlRecs], ?_, fun rest acc ok => ?_⟩
      · intro c hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        subst hc
        exact ⟨hA1, by simp only [if_true]; exact ⟨a, hA2, rfl⟩⟩
      · rw [step_neg w nv p len rest acc ok a.encode hs hle]
        simp
theorem node_rs_pos (w : Bits) (nv : ℕ) (t : Task) (rs : List Rec) (hg : GoodR w nv t rs) : 1 ≤ rs.length := by
  obtain ⟨r0, ch, hrs, -, -⟩ := node_step w nv t rs hg
  rw [hrs]; simp
theorem run_complete (w : Bits) (nv : ℕ) : ∀ (f : ℕ) (items : List (Task × List Rec)) (acc : List Rec) (ok : Bool),
    (∀ it ∈ items, GoodR w nv it.1 it.2) → (items.map (fun it => it.2.length)).sum ≤ f →
    (step w nv)^[f] (items.map Prod.fst, acc, ok) = ([], acc ++ (items.map Prod.snd).flatten, ok) := by
  intro f
  induction f with
  | zero =>
    intro items acc ok hg hs
    cases items with
    | nil => simp
    | cons it its =>
      have := node_rs_pos w nv it.1 it.2 (hg it (List.mem_cons_self ..))
      simp only [List.map_cons, List.sum_cons] at hs; omega
  | succ f ih =>
    intro items acc ok hg hs
    cases items with
    | nil => simp [iter_nil]
    | cons it its =>
      obtain ⟨t, rs⟩ := it
      obtain ⟨r0, ch, hrs, hch, hstep⟩ := node_step w nv t rs (hg _ (List.mem_cons_self ..))
      rw [Function.iterate_succ_apply, List.map_cons, hstep, ← List.map_append]
      have hlen : rs.length = 1 + (ch.map (fun c => c.2.length)).sum := by
        rw [hrs]; simp [List.length_flatten, Function.comp_def]; omega
      rw [ih (ch ++ its) (acc ++ [r0]) ok ?_ ?_]
      · subst hrs; simp
      · intro c hc
        rcases List.mem_append.1 hc with hc | hc
        · exact hch c hc
        · exact hg c (List.mem_cons_of_mem _ hc)
      · simp only [List.map_cons, List.sum_cons, List.map_append, List.sum_append] at hs ⊢
        omega
theorem termRecs_len {n : ℕ} : ∀ (p : ℕ) (τ : RealTerm n), (termRecs p τ).length ≤ τ.encode.length
  | p, .zero => by simp [termRecs, RealTerm.encode, encodeNat]
  | p, .one => by simp [termRecs, RealTerm.encode, encodeNat]
  | p, .var i => by simp [termRecs, RealTerm.encode, encodeNat] <;> omega
  | p, .add a b => by
    have h1 := termRecs_len (p + (encodeNat 3).length + (encodeNat a.encode.length).length) a
    have h2 := termRecs_len (p + (encodeNat 3).length + (encodeNat a.encode.length).length + a.encode.length +
      (encodeNat b.encode.length).length) b
    have h3 := enc_len_pos 3
    simp only [termRecs, RealTerm.encode, frame, List.length_cons, List.length_append] at h1 h2 ⊢
    omega
  | p, .mul a b => by
    have h1 := termRecs_len (p + (encodeNat 4).length + (encodeNat a.encode.length).length) a
    have h2 := termRecs_len (p + (encodeNat 4).length + (encodeNat a.encode.length).length + a.encode.length +
      (encodeNat b.encode.length).length) b
    have h3 := enc_len_pos 4
    simp only [termRecs, RealTerm.encode, frame, List.length_cons, List.length_append] at h1 h2 ⊢
    omega
theorem fmlRecs_len {n : ℕ} : ∀ (p : ℕ) (φ : RealFormula n), (fmlRecs p φ).length ≤ φ.encode.length
  | p, .equal a b => by
    have h1 := termRecs_len (p + (encodeNat 0).length + (encodeNat a.encode.length).length) a
    have h2 := termRecs_len (p + (encodeNat 0).length + (encodeNat a.encode.length).length + a.encode.length +
      (encodeNat b.encode.length).length) b
    have h3 := enc_len_pos 0
    simp only [fmlRecs, RealFormula.encode, frame, List.length_cons, List.length_append] at h1 h2 ⊢
    omega
  | p, .less a b => by
    have h1 := termRecs_len (p + (encodeNat 1).length + (encodeNat a.encode.length).length) a
    have h2 := termRecs_len (p + (encodeNat 1).length + (encodeNat a.encode.length).length + a.encode.length +
      (encodeNat b.encode.length).length) b
    have h3 := enc_len_pos 1
    simp only [fmlRecs, RealFormula.encode, frame, List.length_cons, List.length_append] at h1 h2 ⊢
    omega
  | p, .neg a => by
    have h1 := fmlRecs_len (p + (encodeNat 2).length + (encodeNat a.encode.length).length) a
    have h3 := enc_len_pos 2
    simp only [fmlRecs, RealFormula.encode, frame, List.length_cons, List.length_append] at h1 ⊢
    omega
  | p, .conj a b => by
    have h1 := fmlRecs_len (p + (encodeNat 3).length + (encodeNat a.encode.length).length) a
    have h2 := fmlRecs_len (p + (encodeNat 3).length + (encodeNat a.encode.length).length + a.encode.length +
      (encodeNat b.encode.length).length) b
    have h3 := enc_len_pos 3
    simp only [fmlRecs, RealFormula.encode, frame, List.length_cons, List.length_append] at h1 h2 ⊢
    omega
  | p, .disj a b => by
    have h1 := fmlRecs_len (p + (encodeNat 4).length + (encodeNat a.encode.length).length) a
    have h2 := fmlRecs_len (p + (encodeNat 4).length + (encodeNat a.encode.length).length + a.encode.length +
      (encodeNat b.encode.length).length) b
    have h3 := enc_len_pos 4
    simp only [fmlRecs, RealFormula.encode, frame, List.length_cons, List.length_append] at h1 h2 ⊢
    omega
theorem sent_enc (s : RealSentence) :
    s.encode = encodeNat s.numVars ++ (encodeNat s.body.encode.length ++ s.body.encode) := by
  simp [RealSentence.encode, frame]
theorem parse_encode' (s : RealSentence) :
    valid s.encode = true ∧ recs s.encode = sentRecs s ∧ rootOff s.encode = sentRoot s := by
  have hw := sent_enc s
  have hroot : rootOff s.encode = sentRoot s := by
    simp only [rootOff, hw, rdRest_enc, sentRoot, List.length_append]; omega
  have hrun : run s.encode = ([], sentRecs s, true) := by
    have hinit : initState s.encode = ([(sentRoot s, s.body.encode.length, true)], [], true) := by
      simp only [initState, hroot]
      rw [hw]; simp [rdVal_enc, rdRest_enc, rdOk_enc]
    have hnv : rdVal s.encode = s.numVars := by rw [hw, rdVal_enc]
    simp only [run, hinit, hnv]
    have := run_complete s.encode s.numVars (s.encode.length + 1)
      [((sentRoot s, s.body.encode.length, true), sentRecs s)] [] true ?_ ?_
    · simpa using this
    · intro it hit
      simp only [List.mem_singleton] at hit
      subst hit
      refine ⟨?_, ?_⟩
      · simp [hw, sentRoot] <;> omega
      · simp only [if_true]
        refine ⟨s.body, ?_, rfl⟩
        rw [hw]; simp [sentRoot]
    · have := fmlRecs_len (sentRoot s) s.body
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, sentRecs]
      rw [hw]; simp; omega
  refine ⟨?_, ?_, hroot⟩
  · simp [valid, hrun]
  · simp [recs, hrun]
theorem valid_sound' (w : Bits) (h : valid w = true) : ∃ s : RealSentence, w = s.encode := by
  simp only [valid, Bool.and_eq_true, List.isEmpty_iff] at h
  obtain ⟨h1, h2⟩ := h
  obtain ⟨hok, hall⟩ := run_sound w (rdVal w) (w.length + 1) _ _ _ h1 h2
  have hg := hall _ (List.mem_singleton_self _)
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨o1, o2⟩, o3⟩ := hok
  simp only [Good, if_true] at hg
  obtain ⟨φ, hφ⟩ := hg
  have d1 := rdOk_sound w o1
  have d2 := rdOk_sound (rdRest w) o2
  set r2 := rdRest (rdRest w) with hr2
  have hw : w = (encodeNat (rdVal w) ++ encodeNat (rdVal (rdRest w))) ++ r2 := by
    conv_lhs => rw [d1, d2]
    simp
  have hlen : w.length = (encodeNat (rdVal w)).length + (encodeNat (rdVal (rdRest w))).length + r2.length := by
    conv_lhs => rw [hw]
    simp only [List.length_append]
  have hro : rootOff w = (encodeNat (rdVal w) ++ encodeNat (rdVal (rdRest w))).length := by
    show w.length - r2.length = _
    simp only [List.length_append]; omega
  have hdrop : w.drop (rootOff w) = r2 := by
    have := List.drop_left (l₁ := encodeNat (rdVal w) ++ encodeNat (rdVal (rdRest w))) (l₂ := r2)
    rw [← hw] at this
    rw [hro]; exact this
  rw [hdrop, ← o3, List.take_length] at hφ
  refine ⟨⟨rdVal w, φ⟩, ?_⟩
  calc w = (encodeNat (rdVal w) ++ encodeNat (rdVal (rdRest w))) ++ r2 := hw
    _ = _ := by rw [sent_enc]; simp only [← hφ, o3, List.append_assoc]
theorem enc_prefix {n m : ℕ} {r s : Bits} (h : encodeNat n ++ r = encodeNat m ++ s) : n = m ∧ r = s := by
  refine ⟨?_, ?_⟩
  · have := congrArg rdVal h; rwa [rdVal_enc, rdVal_enc] at this
  · have := congrArg rdRest h; rwa [rdRest_enc, rdRest_enc] at this
theorem frame2 {a b c d : Bits}
    (h : encodeNat a.length ++ (a ++ (encodeNat b.length ++ b)) = encodeNat c.length ++ (c ++ (encodeNat d.length ++ d))) :
    a = c ∧ b = d := by
  obtain ⟨h1, h2⟩ := enc_prefix h
  obtain ⟨h3, h4⟩ := List.append_inj h2 h1
  obtain ⟨-, h5⟩ := enc_prefix h4
  exact ⟨h3, h5⟩
theorem frame1 {a c : Bits} (h : encodeNat a.length ++ a = encodeNat c.length ++ c) : a = c :=
  (enc_prefix h).2
theorem term_inj {n : ℕ} : ∀ (a b : RealTerm n), a.encode = b.encode → a = b := by
  intro a
  induction a with
  | zero => intro b h; cases b <;> simp only [RealTerm.encode] at h <;>
      first | rfl | (have := congrArg rdVal h; simp [rdVal_enc, rdVal_enc0] at this)
  | one => intro b h; cases b <;> simp only [RealTerm.encode] at h <;>
      first | rfl | (have := congrArg rdVal h; simp [rdVal_enc, rdVal_enc0] at this)
  | var i =>
    intro b h; cases b <;> simp only [RealTerm.encode] at h <;>
      first | (have := congrArg rdVal h; simp [rdVal_enc, rdVal_enc0, List.append_assoc] at this; done) | skip
    rename_i j
    have := (enc_prefix h).2
    have := congrArg rdVal this; simp [rdVal_enc0] at this
    exact congrArg _ (Fin.ext this)
  | add a1 a2 ih1 ih2 =>
    intro b h; cases b <;> simp only [RealTerm.encode, frame, List.append_assoc] at h <;>
      first | (have := congrArg rdVal h; simp [rdVal_enc, rdVal_enc0] at this; done) | skip
    rename_i b1 b2
    obtain ⟨e1, e2⟩ := frame2 (enc_prefix h).2
    rw [ih1 _ e1, ih2 _ e2]
  | mul a1 a2 ih1 ih2 =>
    intro b h; cases b <;> simp only [RealTerm.encode, frame, List.append_assoc] at h <;>
      first | (have := congrArg rdVal h; simp [rdVal_enc, rdVal_enc0] at this; done) | skip
    rename_i b1 b2
    obtain ⟨e1, e2⟩ := frame2 (enc_prefix h).2
    rw [ih1 _ e1, ih2 _ e2]
theorem fml_inj {n : ℕ} : ∀ (a b : RealFormula n), a.encode = b.encode → a = b := by
  intro a
  induction a with
  | equal a1 a2 =>
    intro b h; cases b <;> simp only [RealFormula.encode, frame, List.append_assoc] at h <;>
      first | (have := congrArg rdVal h; simp [rdVal_enc, rdVal_enc0] at this; done) | skip
    obtain ⟨e1, e2⟩ := frame2 (enc_prefix h).2
    rw [term_inj _ _ e1, term_inj _ _ e2]
  | less a1 a2 =>
    intro b h; cases b <;> simp only [RealFormula.encode, frame, List.append_assoc] at h <;>
      first | (have := congrArg rdVal h; simp [rdVal_enc, rdVal_enc0] at this; done) | skip
    obtain ⟨e1, e2⟩ := frame2 (enc_prefix h).2
    rw [term_inj _ _ e1, term_inj _ _ e2]
  | neg a1 ih =>
    intro b h; cases b <;> simp only [RealFormula.encode, frame, List.append_assoc] at h <;>
      first | (have := congrArg rdVal h; simp [rdVal_enc, rdVal_enc0] at this; done) | skip
    rw [ih _ (frame1 (enc_prefix h).2)]
  | conj a1 a2 ih1 ih2 =>
    intro b h; cases b <;> simp only [RealFormula.encode, frame, List.append_assoc] at h <;>
      first | (have := congrArg rdVal h; simp [rdVal_enc, rdVal_enc0] at this; done) | skip
    obtain ⟨e1, e2⟩ := frame2 (enc_prefix h).2
    rw [ih1 _ e1, ih2 _ e2]
  | disj a1 a2 ih1 ih2 =>
    intro b h; cases b <;> simp only [RealFormula.encode, frame, List.append_assoc] at h <;>
      first | (have := congrArg rdVal h; simp [rdVal_enc, rdVal_enc0] at this; done) | skip
    obtain ⟨e1, e2⟩ := frame2 (enc_prefix h).2
    rw [ih1 _ e1, ih2 _ e2]
theorem encode_inj' (s s' : RealSentence) (h : s.encode = s'.encode) : s = s' := by
  rw [sent_enc, sent_enc] at h
  obtain ⟨hn, h2⟩ := enc_prefix h
  obtain ⟨n, φ⟩ := s
  obtain ⟨n', φ'⟩ := s'
  simp only at hn h2
  subst hn
  rw [fml_inj φ φ' (frame1 h2)]
end OptCorrEqEFG.R2.PSEM
namespace OptCorrEqEFG.R2
open ApproxPolySatCH.Main ApproxPolySatCH.Main.Supplement
theorem valid_sound (w : Bits) (h : valid w = true) : ∃ s : RealSentence, w = s.encode :=
  PSEM.valid_sound' w h
theorem parse_encode (s : RealSentence) :
    valid s.encode = true ∧ recs s.encode = sentRecs s ∧ rootOff s.encode = sentRoot s :=
  PSEM.parse_encode' s
theorem encode_inj (s s' : RealSentence) (h : s.encode = s'.encode) : s = s' :=
  PSEM.encode_inj' s s' h
end OptCorrEqEFG.R2

end PK_Sol2_PSEM

section PK_Sol2_GSEM
set_option autoImplicit false
namespace OptCorrEqEFG.R2.GSEM
open ApproxPolySatCH.Main ApproxPolySatCH.Main.Supplement OptCorrEqEFG.R2
noncomputable section
theorem E_pos (k : ℕ) : 1 ≤ (encodeNat k).length := by simp [encodeNat]; omega
theorem tlen_pos {n : ℕ} (t : RealTerm n) : 1 ≤ t.encode.length := by
  cases t <;> simp [RealTerm.encode, encodeNat] <;> omega
theorem flen_pos {n : ℕ} (t : RealFormula n) : 1 ≤ t.encode.length := by
  cases t <;> simp [RealFormula.encode, encodeNat] <;> omega
theorem len_bin_t {n : ℕ} (k : ℕ) (a b : RealTerm n) :
    (encodeNat k ++ frame a.encode ++ frame b.encode).length = (encodeNat k).length +
      (encodeNat a.encode.length).length + a.encode.length + (encodeNat b.encode.length).length +
      b.encode.length := by
  simp only [frame, List.length_append]; omega
theorem len_bin_f {n : ℕ} (k : ℕ) (a b : RealFormula n) :
    (encodeNat k ++ frame a.encode ++ frame b.encode).length = (encodeNat k).length +
      (encodeNat a.encode.length).length + a.encode.length + (encodeNat b.encode.length).length +
      b.encode.length := by
  simp only [frame, List.length_append]; omega
theorem len_un_f {n : ℕ} (k : ℕ) (a : RealFormula n) :
    (encodeNat k ++ frame a.encode).length = (encodeNat k).length +
      (encodeNat a.encode.length).length + a.encode.length := by
  simp only [frame, List.length_append]; omega
theorem holds0 (Y : ℕ → ℝ) (a b c : ℕ) : Gate.Holds Y (0, a, b, c) ↔ Y a = 1 := by simp [Gate.Holds]
theorem holds1 (Y : ℕ → ℝ) (a b c : ℕ) : Gate.Holds Y (1, a, b, c) ↔ Y a = Y b + Y c := by
  simp [Gate.Holds]
theorem holds2 (Y : ℕ → ℝ) (a b c : ℕ) : Gate.Holds Y (2, a, b, c) ↔ Y a = Y b * Y c := by
  simp [Gate.Holds]
def setNode (d : ℕ → ℝ) (p : ℕ) (f : ℕ → ℝ) : ℕ → ℝ :=
  fun v => if 16 * p + 2 ≤ v ∧ v < 16 * p + 18 then f (v - (16 * p + 2)) else d v
theorem setNode_out {d : ℕ → ℝ} {p : ℕ} {f : ℕ → ℝ} {v : ℕ} (h : v < 16 * p + 2 ∨ 16 * p + 18 ≤ v) :
    setNode d p f v = d v := by
  unfold setNode; rw [if_neg]; omega
theorem setNode_slot (d : ℕ → ℝ) (p : ℕ) (f : ℕ → ℝ) {j : ℕ} (hj : j < 16) :
    setNode d p f (slot p j) = f j := by
  unfold setNode slot; rw [if_pos (by omega)]; congr 1; omega
def Agree (Y f : ℕ → ℝ) (lo hi : ℕ) : Prop := ∀ v, lo ≤ v → v < hi → Y v = f v
def Frame (F : (ℕ → ℝ) → ℕ → ℝ) (lo hi : ℕ) : Prop := ∀ e v, (v < lo ∨ hi ≤ v) → F e v = e v
theorem frame_leaf (p L : ℕ) (hL : 1 ≤ L) (f : ℕ → ℝ) :
    Frame (fun d => setNode d p f) (16 * p + 2) (16 * (p + L) + 2) := by
  intro e v hv; exact setNode_out (by omega)
theorem frame_un (Fa : (ℕ → ℝ) → ℕ → ℝ) (p pa la L : ℕ) (f : ℕ → ℝ)
    (hfa : Frame Fa (16 * pa + 2) (16 * (pa + la) + 2)) (hpa : p ≤ pa) (hLa : pa + la ≤ p + L)
    (hL : 1 ≤ L) : Frame (fun d => setNode (Fa d) p f) (16 * p + 2) (16 * (p + L) + 2) := by
  intro e v hv; dsimp only; rw [setNode_out (by omega)]; exact hfa e v (by omega)
theorem frame_bin (Fa Fb : (ℕ → ℝ) → ℕ → ℝ) (p pa la pb lb L : ℕ) (f : ℕ → ℝ)
    (hfa : Frame Fa (16 * pa + 2) (16 * (pa + la) + 2)) (hfb : Frame Fb (16 * pb + 2) (16 * (pb + lb) + 2))
    (hpa : p ≤ pa) (hpb : p ≤ pb) (hLa : pa + la ≤ p + L) (hLb : pb + lb ≤ p + L) (hL : 1 ≤ L) :
    Frame (fun d => setNode (Fb (Fa d)) p f) (16 * p + 2) (16 * (p + L) + 2) := by
  intro e v hv; dsimp only; rw [setNode_out (by omega), hfb _ v (by omega), hfa e v (by omega)]
theorem agree_own (Y e : ℕ → ℝ) (p L : ℕ) (f : ℕ → ℝ) (hL : 1 ≤ L)
    (h : Agree Y (setNode e p f) (16 * p + 2) (16 * (p + L) + 2)) (j : ℕ) (hj : j < 16) :
    Y (slot p j) = f j := by
  rw [h _ (by unfold slot; omega) (by unfold slot; omega), setNode_slot _ _ _ hj]
theorem agree_un (Y e : ℕ → ℝ) (Fa : (ℕ → ℝ) → ℕ → ℝ) (p pa la L : ℕ) (f : ℕ → ℝ)
    (h : Agree Y (setNode (Fa e) p f) (16 * p + 2) (16 * (p + L) + 2)) (hpa : p < pa)
    (hLa : pa + la ≤ p + L) : Agree Y (Fa e) (16 * pa + 2) (16 * (pa + la) + 2) := by
  intro v h1 h2; rw [h v (by omega) (by omega), setNode_out (by omega)]
theorem agree_bin (Y d : ℕ → ℝ) (Fa Fb : (ℕ → ℝ) → ℕ → ℝ) (p pa la pb lb L : ℕ) (f : ℕ → ℝ)
    (hfb : Frame Fb (16 * pb + 2) (16 * (pb + lb) + 2))
    (h : Agree Y (setNode (Fb (Fa d)) p f) (16 * p + 2) (16 * (p + L) + 2))
    (hpa : p < pa) (hab : pa + la ≤ pb) (hL : pb + lb ≤ p + L) :
    Agree Y (Fa d) (16 * pa + 2) (16 * (pa + la) + 2) ∧
      Agree Y (Fb (Fa d)) (16 * pb + 2) (16 * (pb + lb) + 2) := by
  constructor
  · intro v h1 h2; rw [h v (by omega) (by omega), setNode_out (by omega), hfb _ v (by omega)]
  · intro v h1 h2; rw [h v (by omega) (by omega), setNode_out (by omega)]
def tY {n : ℕ} (x : Fin n → ℝ) : ℕ → RealTerm n → (ℕ → ℝ) → ℕ → ℝ
  | p, .zero, d => setNode d p (fun _ => 0)
  | p, .one, d => setNode d p (fun _ => 1)
  | p, .var i, d => setNode d p (fun _ => x i)
  | p, .add a b, d =>
    setNode (tY x (p + (encodeNat 3).length + (encodeNat a.encode.length).length + a.encode.length +
      (encodeNat b.encode.length).length) b
      (tY x (p + (encodeNat 3).length + (encodeNat a.encode.length).length) a d)) p
      (fun _ => a.eval x + b.eval x)
  | p, .mul a b, d =>
    setNode (tY x (p + (encodeNat 4).length + (encodeNat a.encode.length).length + a.encode.length +
      (encodeNat b.encode.length).length) b
      (tY x (p + (encodeNat 4).length + (encodeNat a.encode.length).length) a d)) p
      (fun _ => a.eval x * b.eval x)
theorem tY_frame {n : ℕ} (x : Fin n → ℝ) (t : RealTerm n) (p : ℕ) :
    Frame (tY x p t) (16 * p + 2) (16 * (p + t.encode.length) + 2) := by
  induction t generalizing p with
  | zero => exact frame_leaf p _ (tlen_pos _) _
  | one => exact frame_leaf p _ (tlen_pos _) _
  | var i => exact frame_leaf p _ (tlen_pos _) _
  | add a b iha ihb =>
    have := E_pos 3; have := E_pos a.encode.length; have := E_pos b.encode.length
    have := tlen_pos a; have := tlen_pos b
    have hl : (RealTerm.add a b).encode.length = _ := len_bin_t 3 a b
    intro e v hv
    exact frame_bin _ _ p _ a.encode.length _ b.encode.length (RealTerm.add a b).encode.length _
      (iha _) (ihb _) (by omega) (by omega) (by omega) (by omega) (by omega) e v hv
  | mul a b iha ihb =>
    have := E_pos 4; have := E_pos a.encode.length; have := E_pos b.encode.length
    have := tlen_pos a; have := tlen_pos b
    have hl : (RealTerm.mul a b).encode.length = _ := len_bin_t 4 a b
    intro e v hv
    exact frame_bin _ _ p _ a.encode.length _ b.encode.length (RealTerm.mul a b).encode.length _
      (iha _) (ihb _) (by omega) (by omega) (by omega) (by omega) (by omega) e v hv
def VarOK {n : ℕ} (x : Fin n → ℝ) (Y : ℕ → ℝ) (l : List Rec) : Prop :=
  ∀ r ∈ l, r.2.1 = false → r.2.2.1 = 2 → ∃ i : Fin n, r.2.2.2.1 = i.val ∧ Y (slot r.1 0) = x i
def HTie {n : ℕ} (x : Fin n → ℝ) (rs : List Rec) (Y : ℕ → ℝ) : Prop :=
  ∀ (i : Fin n) (q : ℕ), (q, false, 2, i.val, 0) ∈ rs → Y (slot (firstVar rs i.val) 0) = x i
def GOK (rs : List Rec) (Y : ℕ → ℝ) (l : List Rec) : Prop := ∀ r ∈ l, ∀ g ∈ recGates rs r, g.Holds Y
theorem term_main {n : ℕ} (x : Fin n → ℝ) (rs : List Rec) (Y : ℕ → ℝ) (h0 : Y 0 = 1) (h1 : Y 1 = 0)
    (t : RealTerm n) : ∀ (p : ℕ) (d : ℕ → ℝ), (∀ r ∈ termRecs p t, r ∈ rs) →
    Agree Y (tY x p t d) (16 * p + 2) (16 * (p + t.encode.length) + 2) →
    Y (slot p 0) = t.eval x ∧ VarOK x Y (termRecs p t) ∧ (HTie x rs Y → GOK rs Y (termRecs p t)) := by
  induction t with
  | zero =>
    intro p d hsub hag
    have hv : Y (slot p 0) = 0 := agree_own Y d p _ (fun _ => 0) (tlen_pos _) hag 0 (by norm_num)
    refine ⟨hv, ?_, ?_⟩
    · intro r hr; simp only [termRecs, List.mem_singleton] at hr; subst hr; intro _ h; simp at h
    · intro _ r hr g hg; simp only [termRecs, List.mem_singleton] at hr; subst hr
      have : recGates rs (p, false, 0, 0, 0) = [(1, slot p 0, 1, 1)] := rfl
      rw [this, List.mem_singleton] at hg; subst hg; rw [holds1, hv, h1]; norm_num
  | one =>
    intro p d hsub hag
    have hv : Y (slot p 0) = 1 := agree_own Y d p _ (fun _ => 1) (tlen_pos _) hag 0 (by norm_num)
    refine ⟨hv, ?_, ?_⟩
    · intro r hr; simp only [termRecs, List.mem_singleton] at hr; subst hr; intro _ h; simp at h
    · intro _ r hr g hg; simp only [termRecs, List.mem_singleton] at hr; subst hr
      have : recGates rs (p, false, 1, 0, 0) = [(1, slot p 0, 0, 1)] := rfl
      rw [this, List.mem_singleton] at hg; subst hg; rw [holds1, hv, h1, h0]; norm_num
  | var i =>
    intro p d hsub hag
    have hv : Y (slot p 0) = x i := agree_own Y d p _ (fun _ => x i) (tlen_pos _) hag 0 (by norm_num)
    refine ⟨hv, ?_, ?_⟩
    · intro r hr; simp only [termRecs, List.mem_singleton] at hr; subst hr; intro _ _; exact ⟨i, rfl, hv⟩
    · intro ht r hr g hg; simp only [termRecs, List.mem_singleton] at hr; subst hr
      have : recGates rs (p, false, 2, i.val, 0) = [(1, slot p 0, slot (firstVar rs i.val) 0, 1)] := rfl
      rw [this, List.mem_singleton] at hg; subst hg
      rw [holds1, hv, h1, ht i p (hsub _ (by simp [termRecs]))]; ring
  | add a b iha ihb =>
    intro p d hsub hag
    obtain ⟨pa, hpa⟩ : ∃ pa, pa = p + (encodeNat 3).length + (encodeNat a.encode.length).length := ⟨_, rfl⟩
    obtain ⟨pb, hpb⟩ : ∃ pb, pb = pa + a.encode.length + (encodeNat b.encode.length).length := ⟨_, rfl⟩
    have hag' : Agree Y (setNode (tY x pb b (tY x pa a d)) p (fun _ => a.eval x + b.eval x))
        (16 * p + 2) (16 * (p + (RealTerm.add a b).encode.length) + 2) := by subst hpa hpb; exact hag
    have hrec : termRecs p (.add a b) = (p, false, 3, pa, pb) :: (termRecs pa a ++ termRecs pb b) := by
      subst hpa hpb; rfl
    rw [hrec] at hsub ⊢
    have hl : (RealTerm.add a b).encode.length = _ := len_bin_t 3 a b
    have := E_pos 3; have := E_pos a.encode.length; have := E_pos b.encode.length
    have := tlen_pos a; have := tlen_pos b
    obtain ⟨ha, hb⟩ := agree_bin Y d (tY x pa a) (tY x pb b) p pa a.encode.length pb b.encode.length _ _
      (tY_frame x b pb) hag' (by omega) (by omega) (by omega)
    obtain ⟨va, Va, Ga⟩ := iha pa d (fun r hr => hsub r (List.mem_cons_of_mem _ (List.mem_append_left _ hr))) ha
    obtain ⟨vb, Vb, Gb⟩ := ihb pb _ (fun r hr => hsub r (List.mem_cons_of_mem _ (List.mem_append_right _ hr))) hb
    have hv : Y (slot p 0) = a.eval x + b.eval x := agree_own Y _ p _ _ (by omega) hag' 0 (by norm_num)
    refine ⟨hv, ?_, ?_⟩
    · intro r hr; rcases List.mem_cons.1 hr with rfl | hr
      · intro _ h; simp at h
      · rcases List.mem_append.1 hr with hr | hr
        · exact Va r hr
        · exact Vb r hr
    · intro ht r hr; rcases List.mem_cons.1 hr with rfl | hr
      · intro g hg
        have : recGates rs (p, false, 3, pa, pb) = [(1, slot p 0, slot pa 0, slot pb 0)] := rfl
        rw [this, List.mem_singleton] at hg; subst hg; rw [holds1, hv, va, vb]
      · rcases List.mem_append.1 hr with hr | hr
        · exact Ga ht r hr
        · exact Gb ht r hr
  | mul a b iha ihb =>
    intro p d hsub hag
    obtain ⟨pa, hpa⟩ : ∃ pa, pa = p + (encodeNat 4).length + (encodeNat a.encode.length).length := ⟨_, rfl⟩
    obtain ⟨pb, hpb⟩ : ∃ pb, pb = pa + a.encode.length + (encodeNat b.encode.length).length := ⟨_, rfl⟩
    have hag' : Agree Y (setNode (tY x pb b (tY x pa a d)) p (fun _ => a.eval x * b.eval x))
        (16 * p + 2) (16 * (p + (RealTerm.mul a b).encode.length) + 2) := by subst hpa hpb; exact hag
    have hrec : termRecs p (.mul a b) = (p, false, 4, pa, pb) :: (termRecs pa a ++ termRecs pb b) := by
      subst hpa hpb; rfl
    rw [hrec] at hsub ⊢
    have hl : (RealTerm.mul a b).encode.length = _ := len_bin_t 4 a b
    have := E_pos 4; have := E_pos a.encode.length; have := E_pos b.encode.length
    have := tlen_pos a; have := tlen_pos b
    obtain ⟨ha, hb⟩ := agree_bin Y d (tY x pa a) (tY x pb b) p pa a.encode.length pb b.encode.length _ _
      (tY_frame x b pb) hag' (by omega) (by omega) (by omega)
    obtain ⟨va, Va, Ga⟩ := iha pa d (fun r hr => hsub r (List.mem_cons_of_mem _ (List.mem_append_left _ hr))) ha
    obtain ⟨vb, Vb, Gb⟩ := ihb pb _ (fun r hr => hsub r (List.mem_cons_of_mem _ (List.mem_append_right _ hr))) hb
    have hv : Y (slot p 0) = a.eval x * b.eval x := agree_own Y _ p _ _ (by omega) hag' 0 (by norm_num)
    refine ⟨hv, ?_, ?_⟩
    · intro r hr; rcases List.mem_cons.1 hr with rfl | hr
      · intro _ h; simp at h
      · rcases List.mem_append.1 hr with hr | hr
        · exact Va r hr
        · exact Vb r hr
    · intro ht r hr; rcases List.mem_cons.1 hr with rfl | hr
      · intro g hg
        have : recGates rs (p, false, 4, pa, pb) = [(2, slot p 0, slot pa 0, slot pb 0)] := rfl
        rw [this, List.mem_singleton] at hg; subst hg; rw [holds2, hv, va, vb]
      · rcases List.mem_append.1 hr with hr | hr
        · exact Ga ht r hr
        · exact Gb ht r hr
def zz (D : ℝ) : ℝ := if 0 < D then (Real.sqrt D)⁻¹ else 0
def ePN {n : ℕ} (x : Fin n → ℝ) : RealFormula n → ℝ × ℝ
  | .equal a b => (b.eval x - a.eval x, (b.eval x - a.eval x)⁻¹ * (b.eval x - a.eval x) - 1)
  | .less a b => (zz (b.eval x - a.eval x) * zz (b.eval x - a.eval x) * (b.eval x - a.eval x) - 1,
      -(b.eval x - a.eval x) - Real.sqrt (-(b.eval x - a.eval x)) * Real.sqrt (-(b.eval x - a.eval x)))
  | .neg a => ((ePN x a).2, (ePN x a).1)
  | .conj a b => ((ePN x a).1 * (ePN x a).1 + (ePN x b).1 * (ePN x b).1, (ePN x a).2 * (ePN x b).2)
  | .disj a b => ((ePN x a).1 * (ePN x b).1, (ePN x a).2 * (ePN x a).2 + (ePN x b).2 * (ePN x b).2)
theorem ePN_spec {n : ℕ} (x : Fin n → ℝ) (φ : RealFormula n) :
    (φ.Holds x → (ePN x φ).1 = 0) ∧ (¬ φ.Holds x → (ePN x φ).2 = 0) := by
  induction φ with
  | equal a b =>
    simp only [ePN, RealFormula.Holds]
    refine ⟨fun h => by rw [h]; ring, fun h => ?_⟩
    rw [inv_mul_cancel₀ (sub_ne_zero.2 (Ne.symm h))]; ring
  | less a b =>
    simp only [ePN, RealFormula.Holds]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have hD : 0 < b.eval x - a.eval x := by linarith
      simp only [zz, if_pos hD]
      rw [← mul_inv, Real.mul_self_sqrt hD.le, inv_mul_cancel₀ hD.ne']; ring
    · have : 0 ≤ -(b.eval x - a.eval x) := by linarith [not_lt.1 h]
      rw [Real.mul_self_sqrt this]; ring
  | neg a ih =>
    simp only [ePN, RealFormula.Holds]
    exact ⟨fun h => ih.2 h, fun h => ih.1 (not_not.1 h)⟩
  | conj a b iha ihb =>
    simp only [ePN, RealFormula.Holds]
    refine ⟨fun ⟨h1, h2⟩ => by rw [iha.1 h1, ihb.1 h2]; ring, fun h => ?_⟩
    by_cases h1 : a.Holds x
    · rw [ihb.2 (fun h2 => h ⟨h1, h2⟩)]; ring
    · rw [iha.2 h1]; ring
  | disj a b iha ihb =>
    simp only [ePN, RealFormula.Holds]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rcases h with h1 | h2
      · rw [iha.1 h1]; ring
      · rw [ihb.1 h2]; ring
    · rw [iha.2 (fun h1 => h (Or.inl h1)), ihb.2 (fun h2 => h (Or.inr h2))]; ring
def eqV (D : ℝ) : List ℝ := [0, D, D⁻¹ * D - 1, D, D⁻¹, D⁻¹ * D]
def ltV (D : ℝ) : List ℝ := [0, zz D * zz D * D - 1, -D - Real.sqrt (-D) * Real.sqrt (-D), D, zz D,
  zz D * zz D, zz D * zz D * D, Real.sqrt (-D), Real.sqrt (-D) * Real.sqrt (-D), -D]
def negV (u : ℝ × ℝ) : List ℝ := [0, u.2, u.1]
def conjV (u v : ℝ × ℝ) : List ℝ := [0, u.1 * u.1 + v.1 * v.1, u.2 * v.2, u.1 * u.1, v.1 * v.1]
def disjV (u v : ℝ × ℝ) : List ℝ := [0, u.1 * v.1, u.2 * u.2 + v.2 * v.2, u.2 * u.2, v.2 * v.2]
def fY {n : ℕ} (x : Fin n → ℝ) : ℕ → RealFormula n → (ℕ → ℝ) → ℕ → ℝ
  | p, .equal a b, d =>
    setNode (tY x (p + (encodeNat 0).length + (encodeNat a.encode.length).length + a.encode.length +
      (encodeNat b.encode.length).length) b
      (tY x (p + (encodeNat 0).length + (encodeNat a.encode.length).length) a d)) p
      (fun j => (eqV (b.eval x - a.eval x)).getD j 0)
  | p, .less a b, d =>
    setNode (tY x (p + (encodeNat 1).length + (encodeNat a.encode.length).length + a.encode.length +
      (encodeNat b.encode.length).length) b
      (tY x (p + (encodeNat 1).length + (encodeNat a.encode.length).length) a d)) p
      (fun j => (ltV (b.eval x - a.eval x)).getD j 0)
  | p, .neg a, d =>
    setNode (fY x (p + (encodeNat 2).length + (encodeNat a.encode.length).length) a d) p
      (fun j => (negV (ePN x a)).getD j 0)
  | p, .conj a b, d =>
    setNode (fY x (p + (encodeNat 3).length + (encodeNat a.encode.length).length + a.encode.length +
      (encodeNat b.encode.length).length) b
      (fY x (p + (encodeNat 3).length + (encodeNat a.encode.length).length) a d)) p
      (fun j => (conjV (ePN x a) (ePN x b)).getD j 0)
  | p, .disj a b, d =>
    setNode (fY x (p + (encodeNat 4).length + (encodeNat a.encode.length).length + a.encode.length +
      (encodeNat b.encode.length).length) b
      (fY x (p + (encodeNat 4).length + (encodeNat a.encode.length).length) a d)) p
      (fun j => (disjV (ePN x a) (ePN x b)).getD j 0)
theorem fY_frame {n : ℕ} (x : Fin n → ℝ) (φ : RealFormula n) (p : ℕ) :
    Frame (fY x p φ) (16 * p + 2) (16 * (p + φ.encode.length) + 2) := by
  induction φ generalizing p with
  | equal a b =>
    have := E_pos 0; have := E_pos a.encode.length; have := E_pos b.encode.length
    have := tlen_pos a; have := tlen_pos b
    have hl : (RealFormula.equal a b).encode.length = _ := len_bin_t 0 a b
    intro e v hv
    exact frame_bin _ _ p _ a.encode.length _ b.encode.length (RealFormula.equal a b).encode.length _
      (tY_frame x a _) (tY_frame x b _) (by omega) (by omega) (by omega) (by omega) (by omega) e v hv
  | less a b =>
    have := E_pos 1; have := E_pos a.encode.length; have := E_pos b.encode.length
    have := tlen_pos a; have := tlen_pos b
    have hl : (RealFormula.less a b).encode.length = _ := len_bin_t 1 a b
    intro e v hv
    exact frame_bin _ _ p _ a.encode.length _ b.encode.length (RealFormula.less a b).encode.length _
      (tY_frame x a _) (tY_frame x b _) (by omega) (by omega) (by omega) (by omega) (by omega) e v hv
  | neg a iha =>
    have := E_pos 2; have := E_pos a.encode.length; have := flen_pos a
    have hl : (RealFormula.neg a).encode.length = _ := len_un_f 2 a
    intro e v hv
    exact frame_un _ p _ a.encode.length (RealFormula.neg a).encode.length _
      (iha _) (by omega) (by omega) (by omega) e v hv
  | conj a b iha ihb =>
    have := E_pos 3; have := E_pos a.encode.length; have := E_pos b.encode.length
    have := flen_pos a; have := flen_pos b
    have hl : (RealFormula.conj a b).encode.length = _ := len_bin_f 3 a b
    intro e v hv
    exact frame_bin _ _ p _ a.encode.length _ b.encode.length (RealFormula.conj a b).encode.length _
      (iha _) (ihb _) (by omega) (by omega) (by omega) (by omega) (by omega) e v hv
  | disj a b iha ihb =>
    have := E_pos 4; have := E_pos a.encode.length; have := E_pos b.encode.length
    have := flen_pos a; have := flen_pos b
    have hl : (RealFormula.disj a b).encode.length = _ := len_bin_f 4 a b
    intro e v hv
    exact frame_bin _ _ p _ a.encode.length _ b.encode.length (RealFormula.disj a b).encode.length _
      (iha _) (ihb _) (by omega) (by omega) (by omega) (by omega) (by omega) e v hv
theorem fml_main {n : ℕ} (x : Fin n → ℝ) (rs : List Rec) (Y : ℕ → ℝ) (h0 : Y 0 = 1) (h1 : Y 1 = 0)
    (φ : RealFormula n) : ∀ (p : ℕ) (d : ℕ → ℝ), (∀ r ∈ fmlRecs p φ, r ∈ rs) →
    Agree Y (fY x p φ d) (16 * p + 2) (16 * (p + φ.encode.length) + 2) →
    (Y (slot p 1) = (ePN x φ).1 ∧ Y (slot p 2) = (ePN x φ).2) ∧ VarOK x Y (fmlRecs p φ) ∧
      (HTie x rs Y → GOK rs Y (fmlRecs p φ)) := by
  induction φ with
  | equal a b =>
    intro p d hsub hag
    obtain ⟨pa, hpa⟩ : ∃ pa, pa = p + (encodeNat 0).length + (encodeNat a.encode.length).length := ⟨_, rfl⟩
    obtain ⟨pb, hpb⟩ : ∃ pb, pb = pa + a.encode.length + (encodeNat b.encode.length).length := ⟨_, rfl⟩
    have hag' : Agree Y (setNode (tY x pb b (tY x pa a d)) p (fun j => (eqV (b.eval x - a.eval x)).getD j 0))
        (16 * p + 2) (16 * (p + (RealFormula.equal a b).encode.length) + 2) := by subst hpa hpb; exact hag
    have hrec : fmlRecs p (.equal a b) = (p, true, 0, pa, pb) :: (termRecs pa a ++ termRecs pb b) := by
      subst hpa hpb; rfl
    rw [hrec] at hsub ⊢
    have hl : (RealFormula.equal a b).encode.length = _ := len_bin_t 0 a b
    have := E_pos 0; have := E_pos a.encode.length; have := E_pos b.encode.length
    have := tlen_pos a; have := tlen_pos b
    obtain ⟨ha, hb⟩ := agree_bin Y d (tY x pa a) (tY x pb b) p pa a.encode.length pb b.encode.length _ _
      (tY_frame x b pb) hag' (by omega) (by omega) (by omega)
    obtain ⟨va, Va, Ga⟩ := term_main x rs Y h0 h1 a pa d
      (fun r hr => hsub r (List.mem_cons_of_mem _ (List.mem_append_left _ hr))) ha
    obtain ⟨vb, Vb, Gb⟩ := term_main x rs Y h0 h1 b pb _
      (fun r hr => hsub r (List.mem_cons_of_mem _ (List.mem_append_right _ hr))) hb
    have o := fun (j : ℕ) (hj : j < 16) => agree_own Y _ p _ _ (by omega) hag' j hj
    refine ⟨⟨o 1 (by norm_num), o 2 (by norm_num)⟩, ?_, ?_⟩
    · intro r hr; rcases List.mem_cons.1 hr with rfl | hr
      · intro h; simp at h
      · rcases List.mem_append.1 hr with hr | hr
        · exact Va r hr
        · exact Vb r hr
    · intro ht r hr; rcases List.mem_cons.1 hr with rfl | hr
      · intro g hg
        have : recGates rs (p, true, 0, pa, pb) = [(1, slot pb 0, slot p 3, slot pa 0), (1, slot p 1, slot p 3, 1), (2, slot p 5, slot p 4, slot p 3), (1, slot p 5, slot p 2, 0)] := rfl
        rw [this] at hg
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        have o1 : Y (slot p 1) = _ := o 1 (by norm_num)
        have o2 : Y (slot p 2) = _ := o 2 (by norm_num)
        have o3 : Y (slot p 3) = _ := o 3 (by norm_num)
        have o4 : Y (slot p 4) = _ := o 4 (by norm_num)
        have o5 : Y (slot p 5) = _ := o 5 (by norm_num)
        simp only [eqV, List.getD_cons_succ, List.getD_cons_zero] at o1 o2 o3 o4 o5
        rcases hg with rfl | rfl | rfl | rfl
        · rw [holds1, vb, o3, va]; ring
        · rw [holds1, o1, o3, h1]; ring
        · rw [holds2, o5, o4, o3]
        · rw [holds1, o5, o2, h0]; ring
      · rcases List.mem_append.1 hr with hr | hr
        · exact Ga ht r hr
        · exact Gb ht r hr
  | less a b =>
    intro p d hsub hag
    obtain ⟨pa, hpa⟩ : ∃ pa, pa = p + (encodeNat 1).length + (encodeNat a.encode.length).length := ⟨_, rfl⟩
    obtain ⟨pb, hpb⟩ : ∃ pb, pb = pa + a.encode.length + (encodeNat b.encode.length).length := ⟨_, rfl⟩
    have hag' : Agree Y (setNode (tY x pb b (tY x pa a d)) p (fun j => (ltV (b.eval x - a.eval x)).getD j 0))
        (16 * p + 2) (16 * (p + (RealFormula.less a b).encode.length) + 2) := by subst hpa hpb; exact hag
    have hrec : fmlRecs p (.less a b) = (p, true, 1, pa, pb) :: (termRecs pa a ++ termRecs pb b) := by
      subst hpa hpb; rfl
    rw [hrec] at hsub ⊢
    have hl : (RealFormula.less a b).encode.length = _ := len_bin_t 1 a b
    have := E_pos 1; have := E_pos a.encode.length; have := E_pos b.encode.length
    have := tlen_pos a; have := tlen_pos b
    obtain ⟨ha, hb⟩ := agree_bin Y d (tY x pa a) (tY x pb b) p pa a.encode.length pb b.encode.length _ _
      (tY_frame x b pb) hag' (by omega) (by omega) (by omega)
    obtain ⟨va, Va, Ga⟩ := term_main x rs Y h0 h1 a pa d
      (fun r hr => hsub r (List.mem_cons_of_mem _ (List.mem_append_left _ hr))) ha
    obtain ⟨vb, Vb, Gb⟩ := term_main x rs Y h0 h1 b pb _
      (fun r hr => hsub r (List.mem_cons_of_mem _ (List.mem_append_right _ hr))) hb
    have o := fun (j : ℕ) (hj : j < 16) => agree_own Y _ p _ _ (by omega) hag' j hj
    refine ⟨⟨o 1 (by norm_num), o 2 (by norm_num)⟩, ?_, ?_⟩
    · intro r hr; rcases List.mem_cons.1 hr with rfl | hr
      · intro h; simp at h
      · rcases List.mem_append.1 hr with hr | hr
        · exact Va r hr
        · exact Vb r hr
    · intro ht r hr; rcases List.mem_cons.1 hr with rfl | hr
      · intro g hg
        have : recGates rs (p, true, 1, pa, pb) = [(1, slot pb 0, slot p 3, slot pa 0), (2, slot p 5, slot p 4, slot p 4), (2, slot p 6, slot p 5, slot p 3), (1, slot p 6, slot p 1, 0), (2, slot p 8, slot p 7, slot p 7), (1, slot p 9, slot p 2, slot p 8), (1, 1, slot p 9, slot p 3)] := rfl
        rw [this] at hg
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        have o1 : Y (slot p 1) = _ := o 1 (by norm_num)
        have o2 : Y (slot p 2) = _ := o 2 (by norm_num)
        have o3 : Y (slot p 3) = _ := o 3 (by norm_num)
        have o4 : Y (slot p 4) = _ := o 4 (by norm_num)
        have o5 : Y (slot p 5) = _ := o 5 (by norm_num)
        have o6 : Y (slot p 6) = _ := o 6 (by norm_num)
        have o7 : Y (slot p 7) = _ := o 7 (by norm_num)
        have o8 : Y (slot p 8) = _ := o 8 (by norm_num)
        have o9 : Y (slot p 9) = _ := o 9 (by norm_num)
        simp only [ltV, List.getD_cons_succ, List.getD_cons_zero] at o1 o2 o3 o4 o5 o6 o7 o8 o9
        rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · rw [holds1, vb, o3, va]; ring
        · rw [holds2, o5, o4]
        · rw [holds2, o6, o5, o3]
        · rw [holds1, o6, o1, h0]; ring
        · rw [holds2, o8, o7]
        · rw [holds1, o9, o2, o8]; ring
        · rw [holds1, h1, o9, o3]; ring
      · rcases List.mem_append.1 hr with hr | hr
        · exact Ga ht r hr
        · exact Gb ht r hr
  | neg a iha =>
    intro p d hsub hag
    obtain ⟨pa, hpa⟩ : ∃ pa, pa = p + (encodeNat 2).length + (encodeNat a.encode.length).length := ⟨_, rfl⟩
    have hag' : Agree Y (setNode (fY x pa a d) p (fun j => (negV (ePN x a)).getD j 0))
        (16 * p + 2) (16 * (p + (RealFormula.neg a).encode.length) + 2) := by subst hpa; exact hag
    have hrec : fmlRecs p (.neg a) = (p, true, 2, pa, 0) :: fmlRecs pa a := by subst hpa; rfl
    rw [hrec] at hsub ⊢
    have hl : (RealFormula.neg a).encode.length = _ := len_un_f 2 a
    have := E_pos 2; have := E_pos a.encode.length; have := flen_pos a
    have ha := agree_un Y d (fY x pa a) p pa a.encode.length _ _ hag' (by omega) (by omega)
    obtain ⟨⟨va1, va2⟩, Va, Ga⟩ := iha pa d (fun r hr => hsub r (List.mem_cons_of_mem _ hr)) ha
    have o := fun (j : ℕ) (hj : j < 16) => agree_own Y _ p _ _ (by omega) hag' j hj
    have o1 : Y (slot p 1) = _ := o 1 (by norm_num)
    have o2 : Y (slot p 2) = _ := o 2 (by norm_num)
    simp only [negV, List.getD_cons_succ, List.getD_cons_zero] at o1 o2
    refine ⟨⟨o1, o2⟩, ?_, ?_⟩
    · intro r hr; rcases List.mem_cons.1 hr with rfl | hr
      · intro h; simp at h
      · exact Va r hr
    · intro ht r hr; rcases List.mem_cons.1 hr with rfl | hr
      · intro g hg
        have : recGates rs (p, true, 2, pa, 0) = [(1, slot p 1, slot pa 2, 1), (1, slot p 2, slot pa 1, 1)] := rfl
        rw [this] at hg
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl
        · rw [holds1, o1, va2, h1]; ring
        · rw [holds1, o2, va1, h1]; ring
      · exact Ga ht r hr
  | conj a b iha ihb =>
    intro p d hsub hag
    obtain ⟨pa, hpa⟩ : ∃ pa, pa = p + (encodeNat 3).length + (encodeNat a.encode.length).length := ⟨_, rfl⟩
    obtain ⟨pb, hpb⟩ : ∃ pb, pb = pa + a.encode.length + (encodeNat b.encode.length).length := ⟨_, rfl⟩
    have hag' : Agree Y (setNode (fY x pb b (fY x pa a d)) p (fun j => (conjV (ePN x a) (ePN x b)).getD j 0))
        (16 * p + 2) (16 * (p + (RealFormula.conj a b).encode.length) + 2) := by subst hpa hpb; exact hag
    have hrec : fmlRecs p (.conj a b) = (p, true, 3, pa, pb) :: (fmlRecs pa a ++ fmlRecs pb b) := by
      subst hpa hpb; rfl
    rw [hrec] at hsub ⊢
    have hl : (RealFormula.conj a b).encode.length = _ := len_bin_f 3 a b
    have := E_pos 3; have := E_pos a.encode.length; have := E_pos b.encode.length
    have := flen_pos a; have := flen_pos b
    obtain ⟨ha, hb⟩ := agree_bin Y d (fY x pa a) (fY x pb b) p pa a.encode.length pb b.encode.length _ _
      (fY_frame x b pb) hag' (by omega) (by omega) (by omega)
    obtain ⟨⟨va1, va2⟩, Va, Ga⟩ := iha pa d
      (fun r hr => hsub r (List.mem_cons_of_mem _ (List.mem_append_left _ hr))) ha
    obtain ⟨⟨vb1, vb2⟩, Vb, Gb⟩ := ihb pb _
      (fun r hr => hsub r (List.mem_cons_of_mem _ (List.mem_append_right _ hr))) hb
    have o := fun (j : ℕ) (hj : j < 16) => agree_own Y _ p _ _ (by omega) hag' j hj
    have o1 : Y (slot p 1) = _ := o 1 (by norm_num)
    have o2 : Y (slot p 2) = _ := o 2 (by norm_num)
    have o3 : Y (slot p 3) = _ := o 3 (by norm_num)
    have o4 : Y (slot p 4) = _ := o 4 (by norm_num)
    simp only [conjV, List.getD_cons_succ, List.getD_cons_zero] at o1 o2 o3 o4
    refine ⟨⟨o1, o2⟩, ?_, ?_⟩
    · intro r hr; rcases List.mem_cons.1 hr with rfl | hr
      · intro h; simp at h
      · rcases List.mem_append.1 hr with hr | hr
        · exact Va r hr
        · exact Vb r hr
    · intro ht r hr; rcases List.mem_cons.1 hr with rfl | hr
      · intro g hg
        have : recGates rs (p, true, 3, pa, pb) = [(2, slot p 3, slot pa 1, slot pa 1), (2, slot p 4, slot pb 1, slot pb 1), (1, slot p 1, slot p 3, slot p 4), (2, slot p 2, slot pa 2, slot pb 2)] := rfl
        rw [this] at hg
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl | rfl
        · rw [holds2, o3, va1]
        · rw [holds2, o4, vb1]
        · rw [holds1, o1, o3, o4]
        · rw [holds2, o2, va2, vb2]
      · rcases List.mem_append.1 hr with hr | hr
        · exact Ga ht r hr
        · exact Gb ht r hr
  | disj a b iha ihb =>
    intro p d hsub hag
    obtain ⟨pa, hpa⟩ : ∃ pa, pa = p + (encodeNat 4).length + (encodeNat a.encode.length).length := ⟨_, rfl⟩
    obtain ⟨pb, hpb⟩ : ∃ pb, pb = pa + a.encode.length + (encodeNat b.encode.length).length := ⟨_, rfl⟩
    have hag' : Agree Y (setNode (fY x pb b (fY x pa a d)) p (fun j => (disjV (ePN x a) (ePN x b)).getD j 0))
        (16 * p + 2) (16 * (p + (RealFormula.disj a b).encode.length) + 2) := by subst hpa hpb; exact hag
    have hrec : fmlRecs p (.disj a b) = (p, true, 4, pa, pb) :: (fmlRecs pa a ++ fmlRecs pb b) := by
      subst hpa hpb; rfl
    rw [hrec] at hsub ⊢
    have hl : (RealFormula.disj a b).encode.length = _ := len_bin_f 4 a b
    have := E_pos 4; have := E_pos a.encode.length; have := E_pos b.encode.length
    have := flen_pos a; have := flen_pos b
    obtain ⟨ha, hb⟩ := agree_bin Y d (fY x pa a) (fY x pb b) p pa a.encode.length pb b.encode.length _ _
      (fY_frame x b pb) hag' (by omega) (by omega) (by omega)
    obtain ⟨⟨va1, va2⟩, Va, Ga⟩ := iha pa d
      (fun r hr => hsub r (List.mem_cons_of_mem _ (List.mem_append_left _ hr))) ha
    obtain ⟨⟨vb1, vb2⟩, Vb, Gb⟩ := ihb pb _
      (fun r hr => hsub r (List.mem_cons_of_mem _ (List.mem_append_right _ hr))) hb
    have o := fun (j : ℕ) (hj : j < 16) => agree_own Y _ p _ _ (by omega) hag' j hj
    have o1 : Y (slot p 1) = _ := o 1 (by norm_num)
    have o2 : Y (slot p 2) = _ := o 2 (by norm_num)
    have o3 : Y (slot p 3) = _ := o 3 (by norm_num)
    have o4 : Y (slot p 4) = _ := o 4 (by norm_num)
    simp only [disjV, List.getD_cons_succ, List.getD_cons_zero] at o1 o2 o3 o4
    refine ⟨⟨o1, o2⟩, ?_, ?_⟩
    · intro r hr; rcases List.mem_cons.1 hr with rfl | hr
      · intro h; simp at h
      · rcases List.mem_append.1 hr with hr | hr
        · exact Va r hr
        · exact Vb r hr
    · intro ht r hr; rcases List.mem_cons.1 hr with rfl | hr
      · intro g hg
        have : recGates rs (p, true, 4, pa, pb) = [(2, slot p 1, slot pa 1, slot pb 1), (2, slot p 3, slot pa 2, slot pa 2), (2, slot p 4, slot pb 2, slot pb 2), (1, slot p 2, slot p 3, slot p 4)] := rfl
        rw [this] at hg
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl | rfl
        · rw [holds2, o1, va1, vb1]
        · rw [holds2, o3, va2]
        · rw [holds2, o4, vb2]
        · rw [holds1, o2, o3, o4]
      · rcases List.mem_append.1 hr with hr | hr
        · exact Ga ht r hr
        · exact Gb ht r hr
theorem gok_cons {rs : List Rec} {y : ℕ → ℝ} {r : Rec} {l : List Rec} (h : GOK rs y (r :: l)) :
    (∀ g ∈ recGates rs r, g.Holds y) ∧ GOK rs y l :=
  ⟨h r List.mem_cons_self, fun r' hr => h r' (List.mem_cons_of_mem _ hr)⟩
theorem gok_app {rs : List Rec} {y : ℕ → ℝ} {l1 l2 : List Rec} (h : GOK rs y (l1 ++ l2)) :
    GOK rs y l1 ∧ GOK rs y l2 :=
  ⟨fun r hr => h r (List.mem_append_left _ hr), fun r hr => h r (List.mem_append_right _ hr)⟩
theorem term_sound {n : ℕ} (x : Fin n → ℝ) (rs : List Rec) (y : ℕ → ℝ) (h0 : y 0 = 1) (h1 : y 1 = 0)
    (hx : ∀ i : Fin n, y (slot (firstVar rs i.val) 0) = x i) (t : RealTerm n) :
    ∀ p, GOK rs y (termRecs p t) → y (slot p 0) = t.eval x := by
  induction t with
  | zero =>
    intro p hG
    have := (gok_cons (l := []) hG).1 (1, slot p 0, 1, 1) (by simp [recGates])
    rw [holds1, h1] at this; rw [this]; simp [RealTerm.eval]
  | one =>
    intro p hG
    have := (gok_cons (l := []) hG).1 (1, slot p 0, 0, 1) (by simp [recGates])
    rw [holds1, h1, h0] at this; rw [this]; simp [RealTerm.eval]
  | var i =>
    intro p hG
    have := (gok_cons (l := []) hG).1 (1, slot p 0, slot (firstVar rs i.val) 0, 1) (by simp [recGates])
    rw [holds1, h1, hx i] at this; rw [this]; simp [RealTerm.eval]
  | add a b iha ihb =>
    intro p hG
    obtain ⟨pa, hpa⟩ : ∃ pa, pa = p + (encodeNat 3).length + (encodeNat a.encode.length).length := ⟨_, rfl⟩
    obtain ⟨pb, hpb⟩ : ∃ pb, pb = pa + a.encode.length + (encodeNat b.encode.length).length := ⟨_, rfl⟩
    have hrec : termRecs p (.add a b) = (p, false, 3, pa, pb) :: (termRecs pa a ++ termRecs pb b) := by
      subst hpa hpb; rfl
    rw [hrec] at hG
    obtain ⟨hown, hG⟩ := gok_cons hG
    obtain ⟨hGa, hGb⟩ := gok_app hG
    have : recGates rs (p, false, 3, pa, pb) = [(1, slot p 0, slot pa 0, slot pb 0)] := rfl
    rw [this] at hown
    simp only [List.forall_mem_cons, holds1, holds2] at hown
    rw [hown.1, iha pa hGa, ihb pb hGb]; rfl
  | mul a b iha ihb =>
    intro p hG
    obtain ⟨pa, hpa⟩ : ∃ pa, pa = p + (encodeNat 4).length + (encodeNat a.encode.length).length := ⟨_, rfl⟩
    obtain ⟨pb, hpb⟩ : ∃ pb, pb = pa + a.encode.length + (encodeNat b.encode.length).length := ⟨_, rfl⟩
    have hrec : termRecs p (.mul a b) = (p, false, 4, pa, pb) :: (termRecs pa a ++ termRecs pb b) := by
      subst hpa hpb; rfl
    rw [hrec] at hG
    obtain ⟨hown, hG⟩ := gok_cons hG
    obtain ⟨hGa, hGb⟩ := gok_app hG
    have : recGates rs (p, false, 4, pa, pb) = [(2, slot p 0, slot pa 0, slot pb 0)] := rfl
    rw [this] at hown
    simp only [List.forall_mem_cons, holds1, holds2] at hown
    rw [hown.1, iha pa hGa, ihb pb hGb]; rfl
theorem fml_sound {n : ℕ} (x : Fin n → ℝ) (rs : List Rec) (y : ℕ → ℝ) (h0 : y 0 = 1) (h1 : y 1 = 0)
    (hx : ∀ i : Fin n, y (slot (firstVar rs i.val) 0) = x i) (φ : RealFormula n) :
    ∀ p, GOK rs y (fmlRecs p φ) → (y (slot p 1) = 0 → φ.Holds x) ∧ (y (slot p 2) = 0 → ¬ φ.Holds x) := by
  induction φ with
  | equal a b =>
    intro p hG
    obtain ⟨pa, hpa⟩ : ∃ pa, pa = p + (encodeNat 0).length + (encodeNat a.encode.length).length := ⟨_, rfl⟩
    obtain ⟨pb, hpb⟩ : ∃ pb, pb = pa + a.encode.length + (encodeNat b.encode.length).length := ⟨_, rfl⟩
    have hrec : fmlRecs p (.equal a b) = (p, true, 0, pa, pb) :: (termRecs pa a ++ termRecs pb b) := by
      subst hpa hpb; rfl
    rw [hrec] at hG
    obtain ⟨hown, hG⟩ := gok_cons hG
    obtain ⟨hGa, hGb⟩ := gok_app hG
    have va := term_sound x rs y h0 h1 hx a pa hGa
    have vb := term_sound x rs y h0 h1 hx b pb hGb
    have : recGates rs (p, true, 0, pa, pb) = [(1, slot pb 0, slot p 3, slot pa 0), (1, slot p 1, slot p 3, 1), (2, slot p 5, slot p 4, slot p 3), (1, slot p 5, slot p 2, 0)] := rfl
    rw [this] at hown
    simp only [List.forall_mem_cons, holds1, holds2] at hown
    simp only [RealFormula.Holds]
    obtain ⟨g1, g2, g3, g4, -⟩ := hown
    rw [← va, ← vb]
    refine ⟨fun h => ?_, fun h hab => ?_⟩
    · rw [h, h1] at g2; linarith
    · have : y (slot p 3) = 0 := by linarith
      rw [this, mul_zero] at g3; rw [h, h0] at g4; linarith
  | less a b =>
    intro p hG
    obtain ⟨pa, hpa⟩ : ∃ pa, pa = p + (encodeNat 1).length + (encodeNat a.encode.length).length := ⟨_, rfl⟩
    obtain ⟨pb, hpb⟩ : ∃ pb, pb = pa + a.encode.length + (encodeNat b.encode.length).length := ⟨_, rfl⟩
    have hrec : fmlRecs p (.less a b) = (p, true, 1, pa, pb) :: (termRecs pa a ++ termRecs pb b) := by
      subst hpa hpb; rfl
    rw [hrec] at hG
    obtain ⟨hown, hG⟩ := gok_cons hG
    obtain ⟨hGa, hGb⟩ := gok_app hG
    have va := term_sound x rs y h0 h1 hx a pa hGa
    have vb := term_sound x rs y h0 h1 hx b pb hGb
    have : recGates rs (p, true, 1, pa, pb) = [(1, slot pb 0, slot p 3, slot pa 0), (2, slot p 5, slot p 4, slot p 4), (2, slot p 6, slot p 5, slot p 3), (1, slot p 6, slot p 1, 0), (2, slot p 8, slot p 7, slot p 7), (1, slot p 9, slot p 2, slot p 8), (1, 1, slot p 9, slot p 3)] := rfl
    rw [this] at hown
    simp only [List.forall_mem_cons, holds1, holds2] at hown
    simp only [RealFormula.Holds]
    obtain ⟨g1, g2, g3, g4, g5, g6, g7, -⟩ := hown
    rw [← va, ← vb]
    refine ⟨fun h => ?_, fun h hab => ?_⟩
    · rw [h, h0] at g4
      by_contra hc
      have h3 : y (slot p 3) ≤ 0 := by linarith [not_lt.1 hc]
      have : y (slot p 6) ≤ 0 := by
        rw [g3, g2]; exact mul_nonpos_of_nonneg_of_nonpos (mul_self_nonneg _) h3
      linarith
    · rw [h] at g6
      have : 0 ≤ y (slot p 8) := by rw [g5]; exact mul_self_nonneg _
      rw [h1] at g7; linarith
  | neg a iha =>
    intro p hG
    obtain ⟨pa, hpa⟩ : ∃ pa, pa = p + (encodeNat 2).length + (encodeNat a.encode.length).length := ⟨_, rfl⟩
    have hrec : fmlRecs p (.neg a) = (p, true, 2, pa, 0) :: fmlRecs pa a := by subst hpa; rfl
    rw [hrec] at hG
    obtain ⟨hown, hGa⟩ := gok_cons hG
    obtain ⟨ia1, ia2⟩ := iha pa hGa
    have : recGates rs (p, true, 2, pa, 0) = [(1, slot p 1, slot pa 2, 1), (1, slot p 2, slot pa 1, 1)] := rfl
    rw [this] at hown
    simp only [List.forall_mem_cons, holds1] at hown
    obtain ⟨g1, g2, -⟩ := hown
    simp only [RealFormula.Holds]
    refine ⟨fun h => ia2 (by rw [h, h1] at g1; linarith), fun h => not_not.2 (ia1 (by rw [h, h1] at g2; linarith))⟩
  | conj a b iha ihb =>
    intro p hG
    obtain ⟨pa, hpa⟩ : ∃ pa, pa = p + (encodeNat 3).length + (encodeNat a.encode.length).length := ⟨_, rfl⟩
    obtain ⟨pb, hpb⟩ : ∃ pb, pb = pa + a.encode.length + (encodeNat b.encode.length).length := ⟨_, rfl⟩
    have hrec : fmlRecs p (.conj a b) = (p, true, 3, pa, pb) :: (fmlRecs pa a ++ fmlRecs pb b) := by
      subst hpa hpb; rfl
    rw [hrec] at hG
    obtain ⟨hown, hG⟩ := gok_cons hG
    obtain ⟨hGa, hGb⟩ := gok_app hG
    obtain ⟨ia1, ia2⟩ := iha pa hGa
    obtain ⟨ib1, ib2⟩ := ihb pb hGb
    have : recGates rs (p, true, 3, pa, pb) = [(2, slot p 3, slot pa 1, slot pa 1),
      (2, slot p 4, slot pb 1, slot pb 1), (1, slot p 1, slot p 3, slot p 4), (2, slot p 2, slot pa 2, slot pb 2)] := rfl
    rw [this] at hown
    simp only [List.forall_mem_cons, holds1, holds2] at hown
    obtain ⟨g1, g2, g3, g4, -⟩ := hown
    simp only [RealFormula.Holds]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [h, g1, g2] at g3
      have ha : y (slot pa 1) = 0 := by nlinarith [mul_self_nonneg (y (slot pa 1)), mul_self_nonneg (y (slot pb 1))]
      have hb : y (slot pb 1) = 0 := by nlinarith [mul_self_nonneg (y (slot pa 1)), mul_self_nonneg (y (slot pb 1))]
      exact ⟨ia1 ha, ib1 hb⟩
    · rw [h] at g4
      rintro ⟨hA, hB⟩
      rcases mul_eq_zero.1 g4.symm with h' | h'
      · exact ia2 h' hA
      · exact ib2 h' hB
  | disj a b iha ihb =>
    intro p hG
    obtain ⟨pa, hpa⟩ : ∃ pa, pa = p + (encodeNat 4).length + (encodeNat a.encode.length).length := ⟨_, rfl⟩
    obtain ⟨pb, hpb⟩ : ∃ pb, pb = pa + a.encode.length + (encodeNat b.encode.length).length := ⟨_, rfl⟩
    have hrec : fmlRecs p (.disj a b) = (p, true, 4, pa, pb) :: (fmlRecs pa a ++ fmlRecs pb b) := by
      subst hpa hpb; rfl
    rw [hrec] at hG
    obtain ⟨hown, hG⟩ := gok_cons hG
    obtain ⟨hGa, hGb⟩ := gok_app hG
    obtain ⟨ia1, ia2⟩ := iha pa hGa
    obtain ⟨ib1, ib2⟩ := ihb pb hGb
    have : recGates rs (p, true, 4, pa, pb) = [(2, slot p 1, slot pa 1, slot pb 1),
      (2, slot p 3, slot pa 2, slot pa 2), (2, slot p 4, slot pb 2, slot pb 2), (1, slot p 2, slot p 3, slot p 4)] := rfl
    rw [this] at hown
    simp only [List.forall_mem_cons, holds1, holds2] at hown
    obtain ⟨g1, g2, g3, g4, -⟩ := hown
    simp only [RealFormula.Holds]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [h] at g1
      rcases mul_eq_zero.1 g1.symm with h' | h'
      · exact Or.inl (ia1 h')
      · exact Or.inr (ib1 h')
    · rw [h, g2, g3] at g4
      have ha : y (slot pa 2) = 0 := by nlinarith [mul_self_nonneg (y (slot pa 2)), mul_self_nonneg (y (slot pb 2))]
      have hb : y (slot pb 2) = 0 := by nlinarith [mul_self_nonneg (y (slot pa 2)), mul_self_nonneg (y (slot pb 2))]
      rintro (hA | hB)
      · exact ia2 ha hA
      · exact ib2 hb hB
def RecOK (M : ℕ) (r : Rec) : Prop :=
  r.1 < M ∧ ((r.2.1 = false ∧ r.2.2.1 = 2) ∨ (r.2.2.2.1 < M ∧ r.2.2.2.2 < M))
theorem recOK_mono {M M' : ℕ} {r : Rec} (h : RecOK M r) (hM : M ≤ M') : RecOK M' r := by
  obtain ⟨h1, h2 | ⟨h3, h4⟩⟩ := h
  · exact ⟨by omega, Or.inl h2⟩
  · exact ⟨by omega, Or.inr ⟨by omega, by omega⟩⟩
theorem term_off {n : ℕ} (t : RealTerm n) : ∀ p, ∀ r ∈ termRecs p t, p ≤ r.1 ∧ RecOK (p + t.encode.length) r := by
  induction t with
  | zero =>
    intro p r hr; simp only [termRecs, List.mem_singleton] at hr; subst hr
    have := tlen_pos (RealTerm.zero : RealTerm n)
    exact ⟨le_refl _, by simp; omega, Or.inr ⟨by simp; omega, by simp; omega⟩⟩
  | one =>
    intro p r hr; simp only [termRecs, List.mem_singleton] at hr; subst hr
    have := tlen_pos (RealTerm.one : RealTerm n)
    exact ⟨le_refl _, by simp; omega, Or.inr ⟨by simp; omega, by simp; omega⟩⟩
  | var i =>
    intro p r hr; simp only [termRecs, List.mem_singleton] at hr; subst hr
    have := tlen_pos (RealTerm.var i)
    exact ⟨le_refl _, by simp; omega, Or.inl ⟨rfl, rfl⟩⟩
  | add a b iha ihb =>
    intro p r hr
    obtain ⟨pa, hpa⟩ : ∃ pa, pa = p + (encodeNat 3).length + (encodeNat a.encode.length).length := ⟨_, rfl⟩
    obtain ⟨pb, hpb⟩ : ∃ pb, pb = pa + a.encode.length + (encodeNat b.encode.length).length := ⟨_, rfl⟩
    have hrec : termRecs p (.add a b) = (p, false, 3, pa, pb) :: (termRecs pa a ++ termRecs pb b) := by
      subst hpa hpb; rfl
    have hl : (RealTerm.add a b).encode.length = _ := len_bin_t 3 a b
    have := E_pos 3; have := E_pos a.encode.length; have := E_pos b.encode.length
    have := tlen_pos a; have := tlen_pos b
    rw [hrec] at hr
    rcases List.mem_cons.1 hr with rfl | hr
    · exact ⟨le_refl _, by omega, Or.inr ⟨by simp; omega, by simp; omega⟩⟩
    · rcases List.mem_append.1 hr with hr | hr
      · obtain ⟨h1, h2⟩ := iha pa r hr; exact ⟨by omega, recOK_mono h2 (by omega)⟩
      · obtain ⟨h1, h2⟩ := ihb pb r hr; exact ⟨by omega, recOK_mono h2 (by omega)⟩
  | mul a b iha ihb =>
    intro p r hr
    obtain ⟨pa, hpa⟩ : ∃ pa, pa = p + (encodeNat 4).length + (encodeNat a.encode.length).length := ⟨_, rfl⟩
    obtain ⟨pb, hpb⟩ : ∃ pb, pb = pa + a.encode.length + (encodeNat b.encode.length).length := ⟨_, rfl⟩
    have hrec : termRecs p (.mul a b) = (p, false, 4, pa, pb) :: (termRecs pa a ++ termRecs pb b) := by
      subst hpa hpb; rfl
    have hl : (RealTerm.mul a b).encode.length = _ := len_bin_t 4 a b
    have := E_pos 4; have := E_pos a.encode.length; have := E_pos b.encode.length
    have := tlen_pos a; have := tlen_pos b
    rw [hrec] at hr
    rcases List.mem_cons.1 hr with rfl | hr
    · exact ⟨le_refl _, by omega, Or.inr ⟨by simp; omega, by simp; omega⟩⟩
    · rcases List.mem_append.1 hr with hr | hr
      · obtain ⟨h1, h2⟩ := iha pa r hr; exact ⟨by omega, recOK_mono h2 (by omega)⟩
      · obtain ⟨h1, h2⟩ := ihb pb r hr; exact ⟨by omega, recOK_mono h2 (by omega)⟩
theorem fml_off {n : ℕ} (φ : RealFormula n) : ∀ p, ∀ r ∈ fmlRecs p φ, p ≤ r.1 ∧ RecOK (p + φ.encode.length) r := by
  induction φ with
  | equal a b =>
    intro p r hr
    obtain ⟨pa, hpa⟩ : ∃ pa, pa = p + (encodeNat 0).length + (encodeNat a.encode.length).length := ⟨_, rfl⟩
    obtain ⟨pb, hpb⟩ : ∃ pb, pb = pa + a.encode.length + (encodeNat b.encode.length).length := ⟨_, rfl⟩
    have hrec : fmlRecs p (.equal a b) = (p, true, 0, pa, pb) :: (termRecs pa a ++ termRecs pb b) := by
      subst hpa hpb; rfl
    have hl : (RealFormula.equal a b).encode.length = _ := len_bin_t 0 a b
    have := E_pos 0; have := E_pos a.encode.length; have := E_pos b.encode.length
    have := tlen_pos a; have := tlen_pos b
    rw [hrec] at hr
    rcases List.mem_cons.1 hr with rfl | hr
    · exact ⟨le_refl _, by omega, Or.inr ⟨by simp; omega, by simp; omega⟩⟩
    · rcases List.mem_append.1 hr with hr | hr
      · obtain ⟨h1, h2⟩ := term_off a pa r hr; exact ⟨by omega, recOK_mono h2 (by omega)⟩
      · obtain ⟨h1, h2⟩ := term_off b pb r hr; exact ⟨by omega, recOK_mono h2 (by omega)⟩
  | less a b =>
    intro p r hr
    obtain ⟨pa, hpa⟩ : ∃ pa, pa = p + (encodeNat 1).length + (encodeNat a.encode.length).length := ⟨_, rfl⟩
    obtain ⟨pb, hpb⟩ : ∃ pb, pb = pa + a.encode.length + (encodeNat b.encode.length).length := ⟨_, rfl⟩
    have hrec : fmlRecs p (.less a b) = (p, true, 1, pa, pb) :: (termRecs pa a ++ termRecs pb b) := by
      subst hpa hpb; rfl
    have hl : (RealFormula.less a b).encode.length = _ := len_bin_t 1 a b
    have := E_pos 1; have := E_pos a.encode.length; have := E_pos b.encode.length
    have := tlen_pos a; have := tlen_pos b
    rw [hrec] at hr
    rcases List.mem_cons.1 hr with rfl | hr
    · exact ⟨le_refl _, by omega, Or.inr ⟨by simp; omega, by simp; omega⟩⟩
    · rcases List.mem_append.1 hr with hr | hr
      · obtain ⟨h1, h2⟩ := term_off a pa r hr; exact ⟨by omega, recOK_mono h2 (by omega)⟩
      · obtain ⟨h1, h2⟩ := term_off b pb r hr; exact ⟨by omega, recOK_mono h2 (by omega)⟩
  | neg a iha =>
    intro p r hr
    obtain ⟨pa, hpa⟩ : ∃ pa, pa = p + (encodeNat 2).length + (encodeNat a.encode.length).length := ⟨_, rfl⟩
    have hrec : fmlRecs p (.neg a) = (p, true, 2, pa, 0) :: fmlRecs pa a := by subst hpa; rfl
    have hl : (RealFormula.neg a).encode.length = _ := len_un_f 2 a
    have := E_pos 2; have := E_pos a.encode.length; have := flen_pos a
    rw [hrec] at hr
    rcases List.mem_cons.1 hr with rfl | hr
    · exact ⟨le_refl _, by omega, Or.inr ⟨by simp; omega, by simp; omega⟩⟩
    · obtain ⟨h1, h2⟩ := iha pa r hr; exact ⟨by omega, recOK_mono h2 (by omega)⟩
  | conj a b iha ihb =>
    intro p r hr
    obtain ⟨pa, hpa⟩ : ∃ pa, pa = p + (encodeNat 3).length + (encodeNat a.encode.length).length := ⟨_, rfl⟩
    obtain ⟨pb, hpb⟩ : ∃ pb, pb = pa + a.encode.length + (encodeNat b.encode.length).length := ⟨_, rfl⟩
    have hrec : fmlRecs p (.conj a b) = (p, true, 3, pa, pb) :: (fmlRecs pa a ++ fmlRecs pb b) := by
      subst hpa hpb; rfl
    have hl : (RealFormula.conj a b).encode.length = _ := len_bin_f 3 a b
    have := E_pos 3; have := E_pos a.encode.length; have := E_pos b.encode.length
    have := flen_pos a; have := flen_pos b
    rw [hrec] at hr
    rcases List.mem_cons.1 hr with rfl | hr
    · exact ⟨le_refl _, by omega, Or.inr ⟨by simp; omega, by simp; omega⟩⟩
    · rcases List.mem_append.1 hr with hr | hr
      · obtain ⟨h1, h2⟩ := iha pa r hr; exact ⟨by omega, recOK_mono h2 (by omega)⟩
      · obtain ⟨h1, h2⟩ := ihb pb r hr; exact ⟨by omega, recOK_mono h2 (by omega)⟩
  | disj a b iha ihb =>
    intro p r hr
    obtain ⟨pa, hpa⟩ : ∃ pa, pa = p + (encodeNat 4).length + (encodeNat a.encode.length).length := ⟨_, rfl⟩
    obtain ⟨pb, hpb⟩ : ∃ pb, pb = pa + a.encode.length + (encodeNat b.encode.length).length := ⟨_, rfl⟩
    have hrec : fmlRecs p (.disj a b) = (p, true, 4, pa, pb) :: (fmlRecs pa a ++ fmlRecs pb b) := by
      subst hpa hpb; rfl
    have hl : (RealFormula.disj a b).encode.length = _ := len_bin_f 4 a b
    have := E_pos 4; have := E_pos a.encode.length; have := E_pos b.encode.length
    have := flen_pos a; have := flen_pos b
    rw [hrec] at hr
    rcases List.mem_cons.1 hr with rfl | hr
    · exact ⟨le_refl _, by omega, Or.inr ⟨by simp; omega, by simp; omega⟩⟩
    · rcases List.mem_append.1 hr with hr | hr
      · obtain ⟨h1, h2⟩ := iha pa r hr; exact ⟨by omega, recOK_mono h2 (by omega)⟩
      · obtain ⟨h1, h2⟩ := ihb pb r hr; exact ⟨by omega, recOK_mono h2 (by omega)⟩
theorem headD_lt (l : List Rec) (M : ℕ) (hM : 0 < M) (h : ∀ r ∈ l, r.1 < M) :
    (l.headD (0, false, 0, 0, 0)).1 < M := by
  cases l with
  | nil => simpa
  | cons r t => exact h r List.mem_cons_self
theorem firstVar_lt (rs : List Rec) (M : ℕ) (hM : 0 < M) (h : ∀ r ∈ rs, r.1 < M) (j : ℕ) :
    firstVar rs j < M := by
  unfold firstVar
  exact headD_lt _ M hM (fun r hr => h r (List.mem_filter.1 hr).1)
theorem headD_mem_of_mem (l : List Rec) (x : Rec) (hx : x ∈ l) : l.headD (0, false, 0, 0, 0) ∈ l := by
  cases l with
  | nil => simp at hx
  | cons r t => exact List.mem_cons_self
theorem firstVar_mem (rs : List Rec) (j q : ℕ) (h : (q, false, 2, j, 0) ∈ rs) :
    ∃ r ∈ rs, r.1 = firstVar rs j ∧ r.2.1 = false ∧ r.2.2.1 = 2 ∧ r.2.2.2.1 = j := by
  have hm : (q, false, 2, j, 0) ∈ rs.filter (fun r => !r.2.1 && r.2.2.1 == 2 && r.2.2.2.1 == j) :=
    List.mem_filter.2 ⟨h, by simp⟩
  have hh := List.mem_filter.1 (headD_mem_of_mem _ _ hm)
  refine ⟨_, hh.1, rfl, ?_⟩
  have h2 := hh.2
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h2
  exact ⟨h2.1.1, h2.1.2, h2.2⟩
theorem recGates_lt (rs : List Rec) (M : ℕ) (hfv : ∀ j, firstVar rs j < M) (r : Rec) (hr : RecOK M r) :
    ∀ g ∈ recGates rs r, g.2.1 < 16 * M + 18 ∧ g.2.2.1 < 16 * M + 18 ∧ g.2.2.2 < 16 * M + 18 := by
  obtain ⟨p, f, tag, a, b⟩ := r
  obtain ⟨hp, hab⟩ := hr
  simp only at hp hab
  have hv := hfv a
  cases f <;> rcases tag with _ | _ | _ | _ | tag <;> simp [recGates, slot] at hab ⊢ <;> omega
end
end OptCorrEqEFG.R2.GSEM
namespace OptCorrEqEFG.R2
open ApproxPolySatCH.Main ApproxPolySatCH.Main.Supplement GSEM
theorem gates_sem (s : RealSentence) : s.True ↔ GSat (gatesOf (sentRecs s) (sentRoot s)) := by
  constructor
  · rintro ⟨x, hx⟩
    let base : ℕ → ℝ := fun v => if v = 0 then 1 else 0
    let Y := fY x (sentRoot s) s.body base
    have hfr := fY_frame x s.body (sentRoot s)
    have h0 : Y 0 = 1 := by
      show fY x (sentRoot s) s.body base 0 = 1
      rw [hfr base 0 (Or.inl (by omega))]; simp [base]
    have h1 : Y 1 = 0 := by
      show fY x (sentRoot s) s.body base 1 = 0
      rw [hfr base 1 (Or.inl (by omega))]; simp [base]
    obtain ⟨⟨e1, -⟩, hV, hG⟩ := fml_main x (sentRecs s) Y h0 h1 s.body (sentRoot s) base
      (fun r hr => hr) (fun v _ _ => rfl)
    have hT : HTie x (sentRecs s) Y := by
      intro i q hq
      obtain ⟨r, hr, hr1, hf, ht, hi⟩ := firstVar_mem _ _ _ hq
      obtain ⟨i', hi', hY⟩ := hV r hr hf ht
      have : i' = i := Fin.ext (by omega)
      subst this; rw [← hr1]; exact hY
    refine ⟨Y, fun g hg => ?_⟩
    simp only [gatesOf, List.mem_append, List.mem_cons, List.mem_flatMap, List.not_mem_nil,
      or_false] at hg
    rcases hg with (rfl | rfl | rfl) | ⟨r, hr, hg⟩
    · rw [holds0, h0]
    · rw [holds1, h1]; ring
    · rw [holds1, e1, h1, (ePN_spec x s.body).1 hx]; ring
    · exact hG hT r hr g hg
  · rintro ⟨y, hy⟩
    have h0 : y 0 = 1 := (holds0 _ _ _ _).1 (hy (0, 0, 0, 0) (by simp [gatesOf]))
    have h1' := (holds1 _ _ _ _).1 (hy (1, 1, 1, 1) (by simp [gatesOf]))
    have h1 : y 1 = 0 := by linarith
    have hr := (holds1 _ _ _ _).1 (hy (1, slot (sentRoot s) 1, 1, 1) (by simp [gatesOf]))
    let x : Fin s.numVars → ℝ := fun i => y (slot (firstVar (sentRecs s) i.val) 0)
    have hG : GOK (sentRecs s) y (fmlRecs (sentRoot s) s.body) := fun r hr g hg =>
      hy g (by
        simp only [gatesOf, List.mem_append, List.mem_flatMap]
        exact Or.inr ⟨r, hr, hg⟩)
    exact ⟨x, (fml_sound x (sentRecs s) y h0 h1 (fun i => rfl) s.body (sentRoot s) hG).1
      (by rw [hr, h1]; ring)⟩
theorem gates_lt (s : RealSentence) : ∀ g ∈ gatesOf (sentRecs s) (sentRoot s),
    g.2.1 < nGate s.encode ∧ g.2.2.1 < nGate s.encode ∧ g.2.2.2 < nGate s.encode := by
  have hM : s.encode.length = sentRoot s + s.body.encode.length := by
    simp only [RealSentence.encode, sentRoot, frame, List.length_append]; omega
  have hpos := flen_pos s.body
  have hoff := fml_off s.body (sentRoot s)
  have hrs : ∀ r ∈ sentRecs s, r.1 < s.encode.length := fun r hr => by
    have := (hoff r hr).2.1; omega
  have hfv := firstVar_lt (sentRecs s) s.encode.length (by omega) hrs
  intro g hg
  simp only [gatesOf, List.mem_append, List.mem_cons, List.mem_flatMap, List.not_mem_nil,
    or_false] at hg
  rcases hg with (rfl | rfl | rfl) | ⟨r, hr, hg⟩
  · simp [nGate]
  · simp [nGate]
  · simp only [nGate, slot]; omega
  · have := recGates_lt (sentRecs s) s.encode.length hfv r
      (recOK_mono (hoff r hr).2 (by omega)) g hg
    simpa [nGate] using this
end OptCorrEqEFG.R2

end PK_Sol2_GSEM


