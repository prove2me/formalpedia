-- Prove2me | solution 1 for CircTrichotomy.lemma_C_1
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T16:48:49.123159+00:00
-- url     : https://prove2.me/submissions/070389c4-0bcf-466f-8c53-29eb772915b4

import Mathlib
import Definitions.hex_dc.hex_d5.Def_CircTrichotomy_wordToList
import Definitions.hex_0f.hex_00.Def_CircTrichotomy_IsStamp
import Definitions.hex_18.hex_ce.Def_CircTrichotomy_IsStabilityIndex
import Definitions.hex_67.hex_f1.Def_CircTrichotomy_InX

set_option autoImplicit false

open CircTrichotomy

namespace P2M_1ccb142f

variable {α S : Type} [Semigroup S]

/-- A nonempty list as a word. -/
def ofList : (l : List α) → l ≠ [] → FreeSemigroup α
  | [], h => absurd rfl h
  | a :: t, _ => ⟨a, t⟩

lemma wordToList_ofList (l : List α) (h : l ≠ []) : wordToList (ofList l h) = l := by
  cases l with
  | nil => exact absurd rfl h
  | cons a t => rfl

lemma wordToList_injective : Function.Injective (wordToList : FreeSemigroup α → List α) := by
  intro x y h
  simp only [wordToList, List.cons.injEq] at h
  exact FreeSemigroup.ext h.1 h.2

lemma length_ofList (l : List α) (h : l ≠ []) : (ofList l h).length = l.length := by
  rw [← length_wordToList, wordToList_ofList]

lemma wordToList_of (a : α) : wordToList (FreeSemigroup.of a) = [a] := rfl

lemma wordToList_setAt (x : FreeSemigroup α) (i : ℕ) (a : α) :
    wordToList (setAt x i a) = (wordToList x).set i a := by
  cases i with
  | zero => rfl
  | succ i => rfl

lemma letterAt_eq (x : FreeSemigroup α) (i : ℕ) (hi : i < x.length) :
    letterAt x i = (wordToList x)[i]'(by rw [length_wordToList]; exact hi) := by
  unfold letterAt
  rw [List.getD_eq_getElem]

lemma length_setAt (x : FreeSemigroup α) (i : ℕ) (a : α) : (setAt x i a).length = x.length := by
  rw [← length_wordToList, ← length_wordToList, wordToList_setAt, List.length_set]

lemma letterAt_setAt (x : FreeSemigroup α) (i j : ℕ) (a : α) (hj : j < x.length) :
    letterAt (setAt x i a) j = if i = j then a else letterAt x j := by
  rw [letterAt_eq _ _ (by rw [length_setAt]; exact hj), letterAt_eq _ _ hj]
  simp only [wordToList_setAt, List.getElem_set]

lemma letterAt_mul_left (x y : FreeSemigroup α) (i : ℕ) (hi : i < x.length) :
    letterAt (x * y) i = letterAt x i := by
  rw [letterAt_eq _ _ (by simp; omega), letterAt_eq _ _ hi]
  simp only [wordToList_mul]
  rw [List.getElem_append_left]

lemma letterAt_mul_right (x y : FreeSemigroup α) (i : ℕ) (hi : i < y.length) :
    letterAt (x * y) (x.length + i) = letterAt y i := by
  rw [letterAt_eq _ _ (by simp; omega), letterAt_eq _ _ hi]
  simp only [wordToList_mul]
  rw [List.getElem_append_right (by rw [length_wordToList]; omega)]
  congr 1
  rw [length_wordToList]; omega

lemma setAt_mul_left (x y : FreeSemigroup α) (i : ℕ) (hi : i < x.length) (a : α) :
    setAt (x * y) i a = setAt x i a * y := by
  apply wordToList_injective
  rw [wordToList_setAt, wordToList_mul, wordToList_mul, wordToList_setAt,
    List.set_append_left _ _ (by rw [length_wordToList]; exact hi)]

lemma setAt_mul_right (x y : FreeSemigroup α) (i : ℕ) (a : α) :
    setAt (x * y) (x.length + i) a = x * setAt y i a := by
  apply wordToList_injective
  rw [wordToList_setAt, wordToList_mul, wordToList_mul, wordToList_setAt,
    List.set_append_right _ _ (by rw [length_wordToList]; omega)]
  congr 2
  rw [length_wordToList]; omega

lemma split2 (z : FreeSemigroup α) (a : ℕ) (ha : 0 < a) (haz : a < z.length) :
    ∃ z1 z2 : FreeSemigroup α, z1.length = a ∧ z2.length = z.length - a ∧ z = z1 * z2 := by
  have hlen : (wordToList z).length = z.length := length_wordToList z
  have h1 : (wordToList z).take a ≠ [] := by
    intro h; rw [List.take_eq_nil_iff] at h
    rcases h with h | h
    · omega
    · rw [h] at hlen; simp at hlen; omega
  have h2 : (wordToList z).drop a ≠ [] := by
    intro h; rw [List.drop_eq_nil_iff] at h; omega
  refine ⟨ofList _ h1, ofList _ h2, ?_, ?_, ?_⟩
  · rw [length_ofList, List.length_take]; omega
  · rw [length_ofList, List.length_drop]; omega
  · apply wordToList_injective
    rw [wordToList_mul, wordToList_ofList, wordToList_ofList, List.take_append_drop]

lemma split3 (z : FreeSemigroup α) (p : ℕ) (hp : 0 < p) (hpz : p + 1 < z.length) :
    ∃ z1 z2 : FreeSemigroup α, z1.length = p ∧ z2.length = z.length - p - 1 ∧
      z = z1 * FreeSemigroup.of (letterAt z p) * z2 := by
  obtain ⟨z1, z', h1, h', rfl⟩ := split2 z p hp (by omega)
  obtain ⟨z0, z2, h0, h2, rfl⟩ := split2 z' 1 one_pos (by omega)
  refine ⟨z1, z2, h1, by simp at h2 ⊢; omega, ?_⟩
  have hz0 : z0 = FreeSemigroup.of z0.head := by
    obtain ⟨hd, tl⟩ := z0
    have : tl = [] := by
      simp [FreeSemigroup.length] at h0
      exact h0
    subst this; rfl
  have hletter : letterAt (z1 * (z0 * z2)) p = z0.head := by
    have e := letterAt_mul_right z1 (z0 * z2) 0 (by simp only [FreeSemigroup.length_mul]; omega)
    rw [add_zero, h1] at e
    rw [e, letterAt_mul_left _ _ 0 (by omega)]
    simp [letterAt, wordToList]
  rw [hletter, ← mul_assoc, ← hz0]

lemma phi_mk (φ : FreeSemigroup α →ₙ* S) (h : α) (t : List α) :
    φ ⟨h, t⟩ = t.foldl (fun a b => a * φ (FreeSemigroup.of b)) (φ (FreeSemigroup.of h)) := by
  conv_lhs => rw [← FreeSemigroup.lift_comp_of' φ]
  rfl

lemma tupleProd_letters (φ : FreeSemigroup α →ₙ* S) (m : ℕ) (hm : 1 ≤ m) (W : FreeSemigroup α)
    (hW : W.length = m) (a : Fin m → S)
    (ha : ∀ t : Fin m, a t = φ (FreeSemigroup.of (letterAt W t))) :
    FanInSemigroup.tupleProd hm a = φ W := by
  obtain ⟨h, t⟩ := W
  have hm' : m = t.length + 1 := by rw [← hW]; rfl
  subst hm'
  have hofn : List.ofFn a = (h :: t).map (fun b => φ (FreeSemigroup.of b)) := by
    apply List.ext_getElem
    · simp
    · intro n h1 h2
      rw [List.getElem_ofFn, List.getElem_map, ha]
      congr 2
      unfold letterAt
      rw [List.getD_eq_getElem]
      rfl
  unfold FanInSemigroup.tupleProd FanInSemigroup.wordProd
  rw [hofn, phi_mk]
  simp only [List.map_cons, List.tail_cons]
  rw [List.foldl_map]
  congr 1
  rw [ha]
  rfl

lemma lenImage_add_iff (φ : FreeSemigroup α →ₙ* S) (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (y : S) :
    y ∈ lenImage φ (a + b) ↔ ∃ y1 ∈ lenImage φ a, ∃ y2 ∈ lenImage φ b, y = y1 * y2 := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨z1, z2, h1, h2, rfl⟩ := split2 z a ha (by omega)
    exact ⟨φ z1, ⟨z1, h1, rfl⟩, φ z2, ⟨z2, by omega, rfl⟩, map_mul φ z1 z2⟩
  · rintro ⟨_, ⟨z1, h1, rfl⟩, _, ⟨z2, h2, rfl⟩, rfl⟩
    exact ⟨z1 * z2, by simp [h1, h2], map_mul φ z1 z2⟩


/-- Word extensionality via letters. -/
lemma word_ext (x y : FreeSemigroup α) (hlen : x.length = y.length)
    (h : ∀ q < x.length, letterAt x q = letterAt y q) : x = y := by
  apply wordToList_injective
  apply List.ext_getElem
  · rw [length_wordToList, length_wordToList, hlen]
  · intro n h1 h2
    have hn : n < x.length := by rwa [length_wordToList] at h1
    have e := h n hn
    rw [letterAt_eq _ _ hn, letterAt_eq _ _ (hlen ▸ hn)] at e
    exact e

lemma setAt_letterAt_self (x : FreeSemigroup α) (q : ℕ) (hq : q < x.length) :
    setAt x q (letterAt x q) = x := by
  apply word_ext _ _ (length_setAt _ _ _)
  intro r hr
  rw [length_setAt] at hr
  rw [letterAt_setAt _ _ _ _ hr]
  split_ifs with h
  · subst h; rfl
  · rfl

/-- Hybrid words: the first `t` letters of `Q`, the rest from `P`. -/
def hyb (P Q : FreeSemigroup α) : ℕ → FreeSemigroup α
  | 0 => P
  | t + 1 => setAt (hyb P Q t) t (letterAt Q t)

lemma length_hyb (P Q : FreeSemigroup α) (t : ℕ) : (hyb P Q t).length = P.length := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [hyb, length_setAt, ih]

lemma letterAt_hyb (P Q : FreeSemigroup α) (t q : ℕ) (hq : q < P.length) :
    letterAt (hyb P Q t) q = if q < t then letterAt Q q else letterAt P q := by
  induction t with
  | zero => simp [hyb]
  | succ t ih =>
    simp only [hyb]
    rw [letterAt_setAt _ _ _ _ (by rw [length_hyb]; exact hq), ih]
    by_cases h : t = q
    · subst h; simp
    · rw [if_neg h]
      by_cases h' : q < t
      · rw [if_pos h', if_pos (by omega)]
      · rw [if_neg h', if_neg (by omega)]

lemma hyb_end (P Q : FreeSemigroup α) (hPQ : P.length = Q.length) :
    hyb P Q P.length = Q := by
  apply word_ext _ _ (by rw [length_hyb, hPQ])
  intro q hq
  rw [length_hyb] at hq
  rw [letterAt_hyb _ _ _ _ hq, if_pos hq]

lemma hybrid (G : FreeSemigroup α → S) (P Q X Y : FreeSemigroup α) (hPQ : P.length = Q.length)
    (hlet : ∀ q < P.length, letterAt P q = letterAt Q q ∨
      (letterAt P q = letterAt X q ∧ letterAt Q q = letterAt Y q))
    (hne : G P ≠ G Q) :
    ∃ V : FreeSemigroup α, V.length = P.length ∧ ∃ q < P.length,
      G (setAt V q (letterAt X q)) ≠ G (setAt V q (letterAt Y q)) := by
  have hex : ∃ t < P.length, G (hyb P Q t) ≠ G (hyb P Q (t + 1)) := by
    by_contra hcon
    push_neg at hcon
    have hall : ∀ t ≤ P.length, G (hyb P Q t) = G P := by
      intro t ht
      induction t with
      | zero => rfl
      | succ t ih => rw [← hcon t (by omega), ih (by omega)]
    apply hne
    rw [← hall P.length le_rfl, hyb_end P Q hPQ]
  obtain ⟨t, ht, hne'⟩ := hex
  have hHt : letterAt (hyb P Q t) t = letterAt P t := by
    rw [letterAt_hyb _ _ _ _ ht, if_neg (lt_irrefl t)]
  have hself : setAt (hyb P Q t) t (letterAt P t) = hyb P Q t := by
    rw [← hHt, setAt_letterAt_self _ _ (by rw [length_hyb]; exact ht)]
  rcases hlet t ht with h | ⟨hx, hy⟩
  · exfalso
    apply hne'
    show G (hyb P Q t) = G (setAt (hyb P Q t) t (letterAt Q t))
    rw [← h, hself]
  · refine ⟨hyb P Q t, length_hyb P Q t, t, ht, ?_⟩
    rw [← hx, hself, ← hy]
    exact hne'

lemma wordToList_foldl (a : FreeSemigroup α) (l : List (FreeSemigroup α)) :
    wordToList (l.foldl (· * ·) a) = wordToList a ++ l.flatMap wordToList := by
  induction l generalizing a with
  | nil => simp
  | cons b l ih =>
    rw [List.foldl_cons, ih, wordToList_mul, List.flatMap_cons, List.append_assoc]

lemma wordToList_tupleProd (m : ℕ) (hm : 1 ≤ m) (z : Fin m → FreeSemigroup α) :
    wordToList (FanInSemigroup.tupleProd hm z) = (List.ofFn z).flatMap wordToList := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  unfold FanInSemigroup.tupleProd FanInSemigroup.wordProd
  rw [wordToList_foldl, List.ofFn_succ, List.flatMap_cons, List.tail_cons]
  rfl

lemma getElem?_flatMap_uniform (ℓ : ℕ) (hℓ : 0 < ℓ) :
    ∀ (L : List (FreeSemigroup α)), (∀ b ∈ L, b.length = ℓ) → ∀ q : ℕ,
      (L.flatMap wordToList)[q]? = (L[q / ℓ]?).bind (fun b => (wordToList b)[q % ℓ]?) := by
  intro L
  induction L with
  | nil => intro _ q; simp
  | cons b L ih =>
    intro hL q
    have hb : (wordToList b).length = ℓ := by rw [length_wordToList]; exact hL b (by simp)
    rw [List.flatMap_cons]
    by_cases hq : q < ℓ
    · rw [List.getElem?_append_left (by rw [hb]; exact hq), Nat.div_eq_of_lt hq,
        Nat.mod_eq_of_lt hq]
      simp
    · push_neg at hq
      rw [List.getElem?_append_right (by rw [hb]; exact hq), hb,
        ih (fun c hc => hL c (by simp [hc])) (q - ℓ)]
      have h1 : q / ℓ = (q - ℓ) / ℓ + 1 := by
        rw [← Nat.add_div_right _ hℓ, Nat.sub_add_cancel hq]
      have h2 : q % ℓ = (q - ℓ) % ℓ := by
        conv_lhs => rw [← Nat.sub_add_cancel hq]
        exact Nat.add_mod_right _ _
      rw [h1, h2]
      simp

lemma length_tupleProd (m : ℕ) (hm : 1 ≤ m) (ℓ : ℕ) (z : Fin m → FreeSemigroup α)
    (hz : ∀ j, (z j).length = ℓ) : (FanInSemigroup.tupleProd hm z).length = m * ℓ := by
  rw [← length_wordToList, wordToList_tupleProd, List.length_flatMap, List.map_ofFn,
    List.sum_ofFn]
  simp [length_wordToList, hz]

lemma letterAt_tupleProd (m : ℕ) (hm : 1 ≤ m) (ℓ : ℕ) (hℓ : 0 < ℓ) (z : Fin m → FreeSemigroup α)
    (hz : ∀ j, (z j).length = ℓ) (q : ℕ) (hq : q < m * ℓ) :
    letterAt (FanInSemigroup.tupleProd hm z) q =
      letterAt (z ⟨q / ℓ, (Nat.div_lt_iff_lt_mul hℓ).mpr hq⟩) (q % ℓ) := by
  have h1 := getElem?_flatMap_uniform ℓ hℓ (List.ofFn z) (by
    intro b hb; rw [List.mem_ofFn] at hb; obtain ⟨j, rfl⟩ := hb; exact hz j) q
  rw [← wordToList_tupleProd m hm z, List.getElem?_ofFn,
    dif_pos ((Nat.div_lt_iff_lt_mul hℓ).mpr hq), Option.bind_some] at h1
  have hlt : q % ℓ < (wordToList (z ⟨q / ℓ, (Nat.div_lt_iff_lt_mul hℓ).mpr hq⟩)).length := by
    rw [length_wordToList, hz]; exact Nat.mod_lt _ hℓ
  unfold letterAt
  rw [List.getD_eq_getElem?_getD, h1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt,
    Option.getD_some, Option.getD_some]

lemma map_wordProd {T : Type} [Semigroup T] (φ : T →ₙ* S) (a : T) (l : List T) :
    φ (FanInSemigroup.wordProd a l) = FanInSemigroup.wordProd (φ a) (l.map φ) := by
  induction l generalizing a with
  | nil => rfl
  | cons b l ih =>
    simp only [FanInSemigroup.wordProd, List.foldl_cons, List.map_cons] at ih ⊢
    rw [ih, map_mul]

lemma map_ppow (φ : FreeSemigroup α →ₙ* S) (W : FreeSemigroup α) (M : ℕ+) :
    φ (FanInSemigroup.ppow W M) = FanInSemigroup.ppow (φ W) M := by
  unfold FanInSemigroup.ppow
  rw [map_wordProd, List.map_replicate]

lemma map_tupleProd (φ : FreeSemigroup α →ₙ* S) (m : ℕ) (hm : 1 ≤ m)
    (z : Fin m → FreeSemigroup α) :
    φ (FanInSemigroup.tupleProd hm z) = FanInSemigroup.tupleProd hm (fun j => φ (z j)) := by
  unfold FanInSemigroup.tupleProd
  rw [map_wordProd, List.map_tail, List.map_ofFn]
  rfl

lemma length_ppow (W : FreeSemigroup α) (M : ℕ+) :
    (FanInSemigroup.ppow W M).length = (M : ℕ) * W.length := by
  unfold FanInSemigroup.ppow FanInSemigroup.wordProd
  have key : ∀ (a : FreeSemigroup α) (k : ℕ),
      (List.foldl (· * ·) a (List.replicate k W)).length = a.length + k * W.length := by
    intro a k
    induction k generalizing a with
    | zero => simp
    | succ k ih => rw [List.replicate_succ, List.foldl_cons, ih, FreeSemigroup.length_mul]; ring
  rw [key]
  have h := PNat.natPred_add_one M
  rw [← h]; ring

lemma coe_foldl_replicate (a x : S) (k : ℕ) :
    ((List.foldl (· * ·) a (List.replicate k x) : S) : WithOne S) =
      (a : WithOne S) * (x : WithOne S) ^ k := by
  induction k generalizing a with
  | zero => simp
  | succ k ih => rw [List.replicate_succ, List.foldl_cons, ih, WithOne.coe_mul, pow_succ', mul_assoc]

lemma coe_ppow (x : S) (M : ℕ+) :
    ((FanInSemigroup.ppow x M : S) : WithOne S) = (x : WithOne S) ^ (M : ℕ) := by
  unfold FanInSemigroup.ppow FanInSemigroup.wordProd
  rw [coe_foldl_replicate, ← pow_succ', PNat.natPred_add_one]

lemma pow_idem {M : Type} [Monoid M] (e : M) (he : e * e = e) (c : ℕ) (hc : 1 ≤ c) :
    e ^ c = e := by
  induction c with
  | zero => omega
  | succ c ih =>
    rcases Nat.eq_zero_or_pos c with rfl | hc'
    · simp
    · rw [pow_succ, ih hc', he]

lemma lenImage_shift_gen (φ : FreeSemigroup α →ₙ* S) (A B : ℕ) (hA : 1 ≤ A) (hB : 1 ≤ B)
    (h : lenImage φ A = lenImage φ B) (t : ℕ) : lenImage φ (A + t) = lenImage φ (B + t) := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simpa using h
  · ext y
    rw [lenImage_add_iff φ A t (by omega) ht, lenImage_add_iff φ B t (by omega) ht, h]

lemma exists_stab (φ : FreeSemigroup α →ₙ* S) [Finite S] : ∃ s, IsStabilityIndex φ s := by
  have hex : ∃ s, 1 ≤ s ∧ lenImage φ s = lenImage φ (2 * s) := by
    have key : ∀ a b : ℕ, a < b → lenImage φ (a + 1) = lenImage φ (b + 1) →
        ∃ s, 1 ≤ s ∧ lenImage φ s = lenImage φ (2 * s) := by
      intro a b hab heq
      have hper : ∀ n t, lenImage φ (a + 1 + t + n * (b - a)) = lenImage φ (a + 1 + t) := by
        intro n
        induction n with
        | zero => intro t; simp
        | succ n ih =>
          intro t
          have h1 := lenImage_shift_gen φ (a + 1) (b + 1) (by omega) (by omega) heq
            (t + n * (b - a))
          have e1 : a + 1 + t + (n + 1) * (b - a) = b + 1 + (t + n * (b - a)) := by
            rw [add_mul, one_mul]; omega
          have e2 : a + 1 + (t + n * (b - a)) = a + 1 + t + n * (b - a) := by ring
          rw [e1, ← h1, e2, ih]
      have hp : 1 ≤ b - a := by omega
      have hle : a + 1 ≤ (a + 1) * (b - a) := by nlinarith
      refine ⟨(a + 1) * (b - a), by nlinarith, ?_⟩
      have h := hper (a + 1) ((a + 1) * (b - a) - (a + 1))
      have e1 : a + 1 + ((a + 1) * (b - a) - (a + 1)) + (a + 1) * (b - a) =
          2 * ((a + 1) * (b - a)) := by omega
      have e2 : a + 1 + ((a + 1) * (b - a) - (a + 1)) = (a + 1) * (b - a) := by omega
      rw [e1, e2] at h
      exact h.symm
    obtain ⟨a, b, hab, heq⟩ :=
      Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => lenImage φ (n + 1))
    rcases lt_or_gt_of_ne hab with h | h
    · exact key a b h heq
    · exact key b a h heq.symm
  classical
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2, ?_⟩
  intro s' hs' hlt heq
  exact Nat.find_min hex hlt ⟨hs', heq⟩

end P2M_1ccb142f

theorem solution {α S : Type} [Fintype α] [Nonempty α] [Semigroup S]
    (φ : FreeSemigroup α →ₙ* S) (hφ : IsStamp φ) (hX : ¬ InX φ) :
    ∃ s : ℕ, IsStabilityIndex φ s ∧ ∃ k : ℕ, 0 < k ∧ s ∣ k ∧
      ∃ u v w : FreeSemigroup α, u.length = k ∧ v.length = k ∧ w.length = k ∧
        φ u * φ u = φ u ∧ φ w * φ w = φ w ∧
        ∃ i < k, φ (u * setAt v i (letterAt u i) * w) ≠ φ (u * setAt v i (letterAt w i) * w) := by
  have : Finite S := hφ.2
  obtain ⟨s, hs⟩ := P2M_1ccb142f.exists_stab φ
  refine ⟨s, hs, ?_⟩
  have hs1 : 1 ≤ s := hs.1
  unfold InX InXk at hX
  push_neg at hX
  obtain ⟨kk, hkk, m, hm, hmk, i, ℓ, hℓ, p, x, y, hlen, e, f, he, hf, hne⟩ := hX
  obtain ⟨he_idem, Mx, hMx⟩ := he
  obtain ⟨hf_idem, My, hMy⟩ := hf
  rw [← P2M_1ccb142f.map_tupleProd φ m hm x] at hMx
  rw [← P2M_1ccb142f.map_tupleProd φ m hm y] at hMy
  have hPx : FanInSemigroup.tupleProd hm (fun j => φ (if j = i then x j else p j)) =
      φ (FanInSemigroup.tupleProd hm (fun j => if j = i then x j else p j)) :=
    (P2M_1ccb142f.map_tupleProd φ m hm _).symm
  have hPy : FanInSemigroup.tupleProd hm (fun j => φ (if j = i then y j else p j)) =
      φ (FanInSemigroup.tupleProd hm (fun j => if j = i then y j else p j)) :=
    (P2M_1ccb142f.map_tupleProd φ m hm _).symm
  rw [hPx, hPy] at hne
  have hzX : ∀ j, (x j).length = ℓ := fun j => (hlen j).2.1
  have hzY : ∀ j, (y j).length = ℓ := fun j => (hlen j).2.2
  have hzPx : ∀ j, (if j = i then x j else p j).length = ℓ := by
    intro j; split_ifs
    · exact (hlen j).2.1
    · exact (hlen j).1
  have hzPy : ∀ j, (if j = i then y j else p j).length = ℓ := by
    intro j; split_ifs
    · exact (hlen j).2.2
    · exact (hlen j).1
  have hXlen := P2M_1ccb142f.length_tupleProd m hm ℓ x hzX
  have hYlen := P2M_1ccb142f.length_tupleProd m hm ℓ y hzY
  have hPxlen := P2M_1ccb142f.length_tupleProd m hm ℓ _ hzPx
  have hPylen := P2M_1ccb142f.length_tupleProd m hm ℓ _ hzPy
  have hlet : ∀ q < (FanInSemigroup.tupleProd hm (fun j => if j = i then x j else p j)).length,
      letterAt (FanInSemigroup.tupleProd hm (fun j => if j = i then x j else p j)) q =
        letterAt (FanInSemigroup.tupleProd hm (fun j => if j = i then y j else p j)) q ∨
      (letterAt (FanInSemigroup.tupleProd hm (fun j => if j = i then x j else p j)) q =
          letterAt (FanInSemigroup.tupleProd hm x) q ∧
        letterAt (FanInSemigroup.tupleProd hm (fun j => if j = i then y j else p j)) q =
          letterAt (FanInSemigroup.tupleProd hm y) q) := by
    intro q hq
    rw [hPxlen] at hq
    rw [P2M_1ccb142f.letterAt_tupleProd m hm ℓ hℓ _ hzPx q hq,
      P2M_1ccb142f.letterAt_tupleProd m hm ℓ hℓ _ hzPy q hq,
      P2M_1ccb142f.letterAt_tupleProd m hm ℓ hℓ _ hzX q hq,
      P2M_1ccb142f.letterAt_tupleProd m hm ℓ hℓ _ hzY q hq]
    by_cases hb : (⟨q / ℓ, (Nat.div_lt_iff_lt_mul hℓ).mpr hq⟩ : Fin m) = i
    · right
      simp [hb]
    · left
      simp [hb]
  obtain ⟨V, hVlen, q, hq, hne2⟩ := P2M_1ccb142f.hybrid (fun W => e * φ W * f) _ _
    (FanInSemigroup.tupleProd hm x) (FanInSemigroup.tupleProd hm y)
    (by rw [hPxlen, hPylen]) hlet hne
  try simp only at hne2
  rw [hPxlen] at hVlen hq
  generalize FanInSemigroup.tupleProd hm x = X at hMx hXlen hne2
  generalize FanInSemigroup.tupleProd hm y = Y at hMy hYlen hne2
  obtain ⟨T, hT⟩ : ∃ T, T = (Mx : ℕ) * (3 * (My : ℕ) * s) := ⟨_, rfl⟩
  have hMx1 : 1 ≤ (Mx : ℕ) := Mx.pos
  have hMy1 : 1 ≤ (My : ℕ) := My.pos
  have hT' : T = (My : ℕ) * (3 * (Mx : ℕ) * s) := by rw [hT]; ring
  have hT3 : 3 ≤ T := by
    have h1 : 3 ≤ 3 * (My : ℕ) * s := by nlinarith
    have h2 : 3 * (My : ℕ) * s ≤ (Mx : ℕ) * (3 * (My : ℕ) * s) :=
      Nat.le_mul_of_pos_left _ Mx.pos
    omega
  have hN' : 0 < T - 2 := by omega
  have hpos : 0 < 2 * (Mx : ℕ) - 1 := by omega
  obtain ⟨Np, hNp⟩ : ∃ Np : ℕ+, (Np : ℕ) = T - 2 := ⟨⟨T - 2, hN'⟩, rfl⟩
  obtain ⟨Gp, hGp⟩ : ∃ Gp : ℕ+, (Gp : ℕ) = 2 * (Mx : ℕ) - 1 := ⟨⟨2 * (Mx : ℕ) - 1, hpos⟩, rfl⟩
  obtain ⟨U', hU'⟩ : ∃ U', U' = FanInSemigroup.ppow X Np := ⟨_, rfl⟩
  obtain ⟨W', hW'⟩ : ∃ W', W' = FanInSemigroup.ppow Y Np := ⟨_, rfl⟩
  have hU'len : U'.length = (T - 2) * (m * ℓ) := by
    rw [hU', P2M_1ccb142f.length_ppow, hNp, hXlen]
  have hW'len : W'.length = (T - 2) * (m * ℓ) := by
    rw [hW', P2M_1ccb142f.length_ppow, hNp, hYlen]
  have hx' : ((φ X : S) : WithOne S) ^ (Mx : ℕ) = (e : WithOne S) := by
    rw [← P2M_1ccb142f.coe_ppow, hMx]
  have hy' : ((φ Y : S) : WithOne S) ^ (My : ℕ) = (f : WithOne S) := by
    rw [← P2M_1ccb142f.coe_ppow, hMy]
  have he' : ((φ X : S) : WithOne S) ^ (Mx : ℕ) * ((φ X : S) : WithOne S) ^ (Mx : ℕ) =
      ((φ X : S) : WithOne S) ^ (Mx : ℕ) := by
    rw [hx', ← WithOne.coe_mul, he_idem]
  have hf' : ((φ Y : S) : WithOne S) ^ (My : ℕ) * ((φ Y : S) : WithOne S) ^ (My : ℕ) =
      ((φ Y : S) : WithOne S) ^ (My : ℕ) := by
    rw [hy', ← WithOne.coe_mul, hf_idem]
  have hu_val : φ (X * X * U') = e := by
    apply WithOne.coe_inj.mp
    rw [map_mul, map_mul, WithOne.coe_mul, WithOne.coe_mul, hU', P2M_1ccb142f.map_ppow,
      P2M_1ccb142f.coe_ppow, hNp, ← pow_two, ← pow_add,
      show 2 + (T - 2) = (Mx : ℕ) * (3 * (My : ℕ) * s) by omega, pow_mul, hx']
    exact P2M_1ccb142f.pow_idem _ (by rw [← WithOne.coe_mul, he_idem]) _
      (Nat.mul_pos (Nat.mul_pos (by norm_num) My.pos) (by omega))
  have hw_val : φ (Y * Y * W') = f := by
    apply WithOne.coe_inj.mp
    rw [map_mul, map_mul, WithOne.coe_mul, WithOne.coe_mul, hW', P2M_1ccb142f.map_ppow,
      P2M_1ccb142f.coe_ppow, hNp, ← pow_two, ← pow_add,
      show 2 + (T - 2) = (My : ℕ) * (3 * (Mx : ℕ) * s) by omega, pow_mul, hy']
    exact P2M_1ccb142f.pow_idem _ (by rw [← WithOne.coe_mul, hf_idem]) _
      (Nat.mul_pos (Nat.mul_pos (by norm_num) Mx.pos) (by omega))
  have hg : FanInSemigroup.ppow (φ X) Gp * e * φ X = e := by
    apply WithOne.coe_inj.mp
    rw [WithOne.coe_mul, WithOne.coe_mul, P2M_1ccb142f.coe_ppow, hGp, ← hx', ← pow_add,
      ← pow_succ, show 2 * (Mx : ℕ) - 1 + Mx + 1 = Mx * 3 by omega, pow_mul]
    exact P2M_1ccb142f.pow_idem _ he' 3 (by norm_num)
  have hh : φ W' * f * (φ Y * φ Y) = f := by
    apply WithOne.coe_inj.mp
    have e3 : (My : ℕ) * (3 * (Mx : ℕ) * s + 1) = My * (3 * Mx * s) + My := by ring
    rw [WithOne.coe_mul, WithOne.coe_mul, WithOne.coe_mul, hW', P2M_1ccb142f.map_ppow,
      P2M_1ccb142f.coe_ppow, hNp, ← hy', ← pow_add, ← pow_two, ← pow_add,
      show T - 2 + (My : ℕ) + 2 = My * (3 * Mx * s + 1) by omega, pow_mul]
    exact P2M_1ccb142f.pow_idem _ hf' _ (by omega)
  have hsplit : ∀ A : FreeSemigroup α, φ (X * X * U' * A * (Y * Y * W')) = e * φ A * f := by
    intro A
    rw [map_mul φ (X * X * U' * A) (Y * Y * W'), map_mul φ (X * X * U') A, hu_val, hw_val]
  have hmid : ∀ c : α, φ (X * setAt V q c * W') = φ X * φ (setAt V q c) * φ W' := by
    intro c
    rw [map_mul φ (X * setAt V q c) W', map_mul φ X (setAt V q c)]
  have hcancel : ∀ A : S, FanInSemigroup.ppow (φ X) Gp *
      (e * (φ X * A * φ W') * f) * (φ Y * φ Y) = e * A * f := by
    intro A
    calc FanInSemigroup.ppow (φ X) Gp *
          (e * (φ X * A * φ W') * f) * (φ Y * φ Y)
        = (FanInSemigroup.ppow (φ X) Gp * e * φ X) * A *
          (φ W' * f * (φ Y * φ Y)) := by simp only [mul_assoc]
      _ = e * A * f := by rw [hg, hh]
  have hu_let : letterAt (X * X * U') (m * ℓ + q) = letterAt X q := by
    rw [P2M_1ccb142f.letterAt_mul_left _ _ _
      (by simp only [FreeSemigroup.length_mul, hXlen]; omega)]
    have e1 := P2M_1ccb142f.letterAt_mul_right X X q (by omega)
    rw [hXlen] at e1
    exact e1
  have hw_let : letterAt (Y * Y * W') (m * ℓ + q) = letterAt Y q := by
    rw [P2M_1ccb142f.letterAt_mul_left _ _ _
      (by simp only [FreeSemigroup.length_mul, hYlen]; omega)]
    have e1 := P2M_1ccb142f.letterAt_mul_right Y Y q (by omega)
    rw [hYlen] at e1
    exact e1
  have hv_set : ∀ c : α, setAt (X * V * W') (m * ℓ + q) c = X * setAt V q c * W' := by
    intro c
    rw [P2M_1ccb142f.setAt_mul_left _ _ _
      (by simp only [FreeSemigroup.length_mul, hXlen, hVlen]; omega)]
    have e1 := P2M_1ccb142f.setAt_mul_right X V q c
    rw [hXlen] at e1
    rw [e1]
  have hlen_eq : ∀ a : ℕ, a + a + (T - 2) * a = T * a := by
    intro a
    obtain ⟨T'', hT''⟩ : ∃ T'', T = T'' + 2 := ⟨T - 2, by omega⟩
    rw [hT'', Nat.add_sub_cancel]
    ring
  refine ⟨T * (m * ℓ), Nat.mul_pos (by omega) (Nat.mul_pos (by omega) hℓ),
    ⟨(Mx : ℕ) * (3 * (My : ℕ)) * (m * ℓ), by rw [hT]; ring⟩,
    X * X * U', X * V * W', Y * Y * W', ?_, ?_, ?_, ?_, ?_, m * ℓ + q, ?_, ?_⟩
  · simp only [FreeSemigroup.length_mul, hXlen, hU'len]; exact hlen_eq _
  · simp only [FreeSemigroup.length_mul, hXlen, hVlen, hW'len]; exact hlen_eq _
  · simp only [FreeSemigroup.length_mul, hYlen, hW'len]; exact hlen_eq _
  · rw [hu_val, he_idem]
  · rw [hw_val, hf_idem]
  · have : 2 * (m * ℓ) ≤ T * (m * ℓ) := Nat.mul_le_mul_right _ (by omega)
    omega
  · rw [hu_let, hw_let, hv_set, hv_set, hsplit, hsplit, hmid, hmid]
    intro heq
    apply hne2
    have h2 := congrArg (fun z => FanInSemigroup.ppow (φ X) Gp * z *
      (φ Y * φ Y)) heq
    try simp only at h2
    rw [hcancel, hcancel] at h2
    exact h2
