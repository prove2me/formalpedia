-- Prove2me | solution 1 for CircTrichotomy.lemma_B_13
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T16:23:25.327939+00:00
-- url     : https://prove2.me/submissions/501e8895-d02b-4438-9e09-434d075ab5aa

import Mathlib
import Definitions.hex_dc.hex_d5.Def_CircTrichotomy_wordToList
import Definitions.hex_0f.hex_00.Def_CircTrichotomy_IsStamp
import Definitions.hex_18.hex_ce.Def_CircTrichotomy_IsStabilityIndex
import Definitions.hex_67.hex_f1.Def_CircTrichotomy_InX

set_option autoImplicit false

open CircTrichotomy

namespace P2M_330beda5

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

lemma lenImage_shift (φ : FreeSemigroup α →ₙ* S) (s : ℕ) (hs1 : 1 ≤ s)
    (hs2 : lenImage φ s = lenImage φ (2 * s)) (t : ℕ) :
    lenImage φ (s + t) = lenImage φ (2 * s + t) := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simpa using hs2
  · ext y
    rw [lenImage_add_iff φ s t (by omega) ht, lenImage_add_iff φ (2 * s) t (by omega) ht, hs2]

lemma lenImage_shift_n (φ : FreeSemigroup α →ₙ* S) (s : ℕ) (hs1 : 1 ≤ s)
    (hs2 : lenImage φ s = lenImage φ (2 * s)) (n t : ℕ) :
    lenImage φ (s + n * s + t) = lenImage φ (s + t) := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    have h := ih (s + t)
    rw [show s + (n + 1) * s + t = s + n * s + (s + t) by ring, h,
      show s + (s + t) = 2 * s + t by ring, ← lenImage_shift φ s hs1 hs2 t]

lemma adjust (φ : FreeSemigroup α →ₙ* S) (s : ℕ) (hs1 : 1 ≤ s)
    (hs2 : lenImage φ s = lenImage φ (2 * s)) (z : FreeSemigroup α) (hz : s ≤ z.length)
    (L : ℕ) (hL : s ≤ L) (hmod : z.length % s = L % s) :
    ∃ z' : FreeSemigroup α, z'.length = L ∧ φ z' = φ z := by
  have h1 : z.length = s + ((z.length - s) / s) * s + (z.length - s) % s := by
    have := Nat.div_add_mod (z.length - s) s
    rw [mul_comm] at this
    omega
  have h2 : L = s + ((L - s) / s) * s + (L - s) % s := by
    have := Nat.div_add_mod (L - s) s
    rw [mul_comm] at this
    omega
  have h3 : (z.length - s) % s = (L - s) % s := by
    have e1 : z.length % s = (z.length - s) % s := by
      conv_lhs => rw [show z.length = (z.length - s) + s by omega]
      exact Nat.add_mod_right _ _
    have e2 : L % s = (L - s) % s := by
      conv_lhs => rw [show L = (L - s) + s by omega]
      exact Nat.add_mod_right _ _
    rw [← e1, ← e2, hmod]
  have hmem : φ z ∈ lenImage φ L := by
    rw [h2, lenImage_shift_n φ s hs1 hs2, ← h3,
      ← lenImage_shift_n φ s hs1 hs2 ((z.length - s) / s), ← h1]
    exact ⟨z, rfl, rfl⟩
  obtain ⟨z', hz', h⟩ := hmem
  exact ⟨z', hz', h⟩

lemma make_X (φ : FreeSemigroup α →ₙ* S) (s : ℕ) (hs1 : 1 ≤ s)
    (hs2 : lenImage φ s = lenImage φ (2 * s)) (z : FreeSemigroup α) (hz : s ∣ z.length)
    (hidem : φ z * φ z = φ z) (q : ℕ) (hq : q < z.length) (j : ℕ) (hqj : q % s = j % s)
    (R : ℕ) (hR : (R + j + 1) % s = 0) :
    ∃ X : FreeSemigroup α, X.length = (s + j) + 1 + (R + s) ∧
      letterAt X (s + j) = letterAt z q ∧ φ X = φ z := by
  have hzpos : 0 < z.length := by simp [FreeSemigroup.length]
  have hsz : s ≤ z.length := Nat.le_of_dvd hzpos hz
  obtain ⟨Z1, Z2, h1, h2, hZ⟩ := split3 (z * z * z) (z.length + q) (by omega)
    (by simp only [FreeSemigroup.length_mul]; omega)
  have hlet : letterAt (z * z * z) (z.length + q) = letterAt z q := by
    rw [letterAt_mul_left _ _ _ (by simp only [FreeSemigroup.length_mul]; omega),
      letterAt_mul_right _ _ _ hq]
  rw [hlet] at hZ
  have hzmod : z.length % s = 0 := Nat.mod_eq_zero_of_dvd hz
  simp only [FreeSemigroup.length_mul] at h2
  obtain ⟨A', hA'len, hA'φ⟩ := adjust φ s hs1 hs2 Z1 (by omega) (s + j) (by omega) (by
    rw [h1, Nat.add_mod, hzmod, zero_add, Nat.mod_mod, hqj, Nat.add_mod_left])
  obtain ⟨B', hB'len, hB'φ⟩ := adjust φ s hs1 hs2 Z2 (by omega) (R + s) (by omega) (by
    have hZ2 : Z2.length + (q + 1) = 2 * z.length := by omega
    have hq' : q + 1 ≡ j + 1 [MOD s] := Nat.ModEq.add_right 1 hqj
    show Z2.length ≡ R + s [MOD s]
    apply Nat.ModEq.add_right_cancel' (q + 1)
    rw [hZ2]
    calc 2 * z.length ≡ 0 [MOD s] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hz 2)
      _ ≡ (R + j + 1) + s [MOD s] := (Nat.modEq_zero_iff_dvd.mpr
            (dvd_add (Nat.dvd_of_mod_eq_zero hR) (dvd_refl s))).symm
      _ = (R + s) + (j + 1) := by ring
      _ ≡ (R + s) + (q + 1) [MOD s] := Nat.ModEq.add_left _ hq'.symm)
  refine ⟨A' * FreeSemigroup.of (letterAt z q) * B',
    by simp only [FreeSemigroup.length_mul, FreeSemigroup.length_of, hA'len, hB'len], ?_, ?_⟩
  · rw [letterAt_mul_left _ _ _ (by simp [hA'len]), ← hA'len]
    have e := letterAt_mul_right A' (FreeSemigroup.of (letterAt z q)) 0 (by simp)
    rw [add_zero] at e
    rw [e]; simp [letterAt, wordToList]
  · rw [map_mul, map_mul, hA'φ, hB'φ, ← map_mul, ← map_mul, ← hZ, map_mul, map_mul, hidem, hidem]

end P2M_330beda5

theorem solution {α S : Type} [Fintype α] [Nonempty α] [Semigroup S]
    (φ : FreeSemigroup α →ₙ* S) (hφ : IsStamp φ) (hX : InX φ) (s : ℕ)
    (hs : IsStabilityIndex φ s) (u v w : FreeSemigroup α) (hu : s ∣ u.length)
    (hv : s ∣ v.length) (hw : s ∣ w.length) (hu_idem : φ u * φ u = φ u)
    (hw_idem : φ w * φ w = φ w) (i j k : ℕ) (hi : i < u.length) (hj : j < v.length)
    (hk : k < w.length) (hij : i % s = j % s) (hjk : j % s = k % s) :
    φ (u * setAt v j (letterAt u i) * w) = φ (u * setAt v j (letterAt w k) * w) := by
  obtain ⟨hs1, hs2, -⟩ := hs
  set R := v.length - j - 1 with hR
  have hRmod : (R + j + 1) % s = 0 := by
    have : R + j + 1 = v.length := by omega
    rw [this]; exact Nat.mod_eq_zero_of_dvd hv
  obtain ⟨X, hXlen, hXc, hXφ⟩ := P2M_330beda5.make_X φ s hs1 hs2 u hu hu_idem i hi j hij R hRmod
  obtain ⟨Y, hYlen, hYd, hYφ⟩ :=
    P2M_330beda5.make_X φ s hs1 hs2 w hw hw_idem k hk j hjk.symm R hRmod
  have hupos : 0 < u.length := by simp [FreeSemigroup.length]
  have hwpos : 0 < w.length := by simp [FreeSemigroup.length]
  obtain ⟨A, hAlen, hAφ⟩ := P2M_330beda5.adjust φ s hs1 hs2 u (Nat.le_of_dvd hupos hu) s le_rfl
    (by rw [Nat.mod_eq_zero_of_dvd hu, Nat.mod_self])
  obtain ⟨B, hBlen, hBφ⟩ := P2M_330beda5.adjust φ s hs1 hs2 w (Nat.le_of_dvd hwpos hw) s le_rfl
    (by rw [Nat.mod_eq_zero_of_dvd hw, Nat.mod_self])
  set m := (s + j) + 1 + (R + s) with hm_def
  have hPlen : (A * v * B).length = m := by
    simp only [FreeSemigroup.length_mul, hAlen, hBlen]; omega
  have hm : 1 ≤ m := by omega
  have hidx : s + j < m := by omega
  have key := hX m (by omega) m hm le_rfl ⟨s + j, hidx⟩ 1 one_pos
    (fun t => FreeSemigroup.of (letterAt (A * v * B) t)) (fun t => FreeSemigroup.of (letterAt X t))
    (fun t => FreeSemigroup.of (letterAt Y t)) (fun t => ⟨rfl, rfl, rfl⟩) (φ X) (φ Y)
    ⟨by rw [hXφ, hu_idem], 1, by
      rw [P2M_330beda5.tupleProd_letters φ m hm X hXlen _ (fun t => rfl)]; rfl⟩
    ⟨by rw [hYφ, hw_idem], 1, by
      rw [P2M_330beda5.tupleProd_letters φ m hm Y hYlen _ (fun t => rfl)]; rfl⟩
  have hmid : ∀ (Z : FreeSemigroup α),
      FanInSemigroup.tupleProd hm (fun t : Fin m => φ (if t = ⟨s + j, hidx⟩ then
        FreeSemigroup.of (letterAt Z t) else FreeSemigroup.of (letterAt (A * v * B) t))) =
        φ (A * setAt v j (letterAt Z (s + j)) * B) := by
    intro Z
    rw [P2M_330beda5.tupleProd_letters φ m hm (setAt (A * v * B) (s + j) (letterAt Z (s + j)))
      (by rw [P2M_330beda5.length_setAt, hPlen])]
    · rw [← hAlen, P2M_330beda5.setAt_mul_left _ _ _ (by simp only [FreeSemigroup.length_mul]; omega),
        P2M_330beda5.setAt_mul_right]
    · intro t
      rw [P2M_330beda5.letterAt_setAt _ _ _ _ (by rw [hPlen]; exact t.2)]
      by_cases h1 : t = ⟨s + j, hidx⟩
      · subst h1
        simp
      · have h2 : ¬ (s + j = (t : ℕ)) := fun h => h1 (Fin.ext h.symm)
        rw [if_neg h1, if_neg h2]
  rw [hmid X, hmid Y, hXc, hYd, hXφ, hYφ] at key
  have hsimp : ∀ x : S, φ u * (φ u * x * φ w) * φ w = φ u * x * φ w := by
    intro x
    calc φ u * (φ u * x * φ w) * φ w = (φ u * φ u) * x * (φ w * φ w) := by simp only [mul_assoc]
      _ = φ u * x * φ w := by rw [hu_idem, hw_idem]
  rw [map_mul, map_mul, map_mul, map_mul, hAφ, hBφ, hsimp, hsimp] at key
  rw [map_mul, map_mul, map_mul, map_mul]
  exact key
