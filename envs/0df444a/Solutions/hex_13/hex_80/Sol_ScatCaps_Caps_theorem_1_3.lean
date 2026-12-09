-- Prove2me | solution 1 for ScatCaps.Caps.theorem_1_3
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-12-09T18:42:41.463393+00:00
-- url     : https://prove2.me/submissions/19daecc0-65ae-4b6c-9e52-7bdbed2cf7eb

import Mathlib
import Definitions.hex_63.hex_3e.Def_ScatCaps_Caps_Model
import Definitions.hex_aa.hex_80.Def_ScatCaps_LinearSets_Model
import Theorems.hex_bb.hex_c2.Thm_ScatCaps_Caps_proposition_4_3
import Theorems.hex_94.hex_fd.Thm_ScatCaps_Caps_parabola_translation_cap
import Theorems.hex_41.hex_3a.Thm_ScatCaps_Caps_lemma_4_5
import Theorems.hex_eb.hex_44.Thm_ScatCaps_Caps_lemma_4_6
import Theorems.hex_0c.hex_92.Thm_ScatCaps_LinearSets_theorem_1_2

namespace ScatCapsAux13
open ScatCaps.Caps

theorem t_gt_one (K : Type*) [Field K] [Fintype K] (t : ℕ)
    (hK : Fintype.card K = 2 ^ t) (ht : Even t) : 1 < t := by
  obtain ⟨s, rfl⟩ := ht
  rcases Nat.eq_zero_or_pos s with h | h
  · subst h
    have := Fintype.one_lt_card (α := K)
    rw [hK] at this; norm_num at this
  · omega

theorem two_eq_zero (K : Type*) [Field K] [Fintype K] (t : ℕ)
    (hK : Fintype.card K = 2 ^ t) : (2 : K) = 0 := by
  have h := FiniteField.cast_card_eq_zero K
  rw [hK, Nat.cast_pow] at h
  exact pow_eq_zero_iff'.mp h |>.1 |> fun h => by exact_mod_cast h

theorem charP2 (K : Type*) [Field K] [Fintype K] (t : ℕ)
    (hK : Fintype.card K = 2 ^ t) : CharP K 2 :=
  (CharP.charP_iff_prime_eq_zero Nat.prime_two).2 (by exact_mod_cast two_eq_zero K t hK)

theorem doubling_ncard (K : Type*) [Field K] [Fintype K] {r : ℕ} (S : Set (Fin r → K)) :
    (doubling S).ncard = 2 * S.ncard := by
  have e : doubling S = (fun p : (Fin r → K) × K => Fin.snoc (α := fun _ => K) p.1 p.2) ''
      (S ×ˢ ({0, 1} : Set K)) := by
    ext x
    simp only [doubling, Set.mem_setOf_eq, Set.mem_image, Set.mem_prod, Set.mem_insert_iff,
      Set.mem_singleton_iff, Prod.exists]
    constructor
    · rintro ⟨v, hv, c, hc, rfl⟩
      exact ⟨v, c, ⟨hv, hc⟩, rfl⟩
    · rintro ⟨v, c, ⟨hv, hc⟩, rfl⟩
      exact ⟨v, hv, c, hc, rfl⟩
  rw [e, Set.ncard_image_of_injective _ (fun p q h => by
      obtain ⟨h1, h2⟩ := Fin.snoc_injective2 h
      exact Prod.ext h1 h2),
    Set.ncard_prod, Set.ncard_pair zero_ne_one, mul_comm]

theorem parabola_max (K : Type*) [Field K] [Fintype K] (t : ℕ)
    (hK : Fintype.card K = 2 ^ t) :
    ∃ H : AddSubgroup (Fin 2 → K), IsMaximalTranslationCap (KG H) := by
  have hp := parabola_translation_cap K t hK
  obtain ⟨H, hH⟩ := hp.2
  refine ⟨H, ?_⟩
  rw [hH]
  refine ⟨hp, ?_⟩
  unfold parabola
  rw [Set.ncard_range_of_injective]
  intro x y h
  simpa using congr_fun h 0

theorem odd_max (K : Type*) [Field K] [Fintype K] (t : ℕ)
    (hK : Fintype.card K = 2 ^ t) (ht1 : 1 < t)
    (G0 : AddSubgroup (Fin 3 → K)) (hG0 : IsMaximalTranslationCap (KG G0)) :
    ∀ k : ℕ, ∃ G : AddSubgroup (Fin (2 * k + 3) → K), IsMaximalTranslationCap (KG G) := by
  intro k
  induction k with
  | zero => exact ⟨G0, hG0⟩
  | succ k ih =>
    obtain ⟨G, hG⟩ := ih
    obtain ⟨H, hH⟩ := parabola_max K t hK
    have hP := lemma_4_5 K t hK ht1 G H hG hH
    obtain ⟨G', hG'⟩ := hP.1.2
    have e : 2 * (k + 1) + 3 = (2 * k + 3) + 2 := by ring
    rw [e]
    exact ⟨G', by rw [hG']; exact hP⟩


theorem main47 (K : Type*) [Field K] [Fintype K] (t n : ℕ)
    (hK : Fintype.card K = 2 ^ t) (ht : Even t) (hn : 4 ≤ n) (hne : Even n)
    (hL : ∃ U : Set (Fin 3 → K), ScatCaps.LinearSets.IsFqSubspace (⊥ : Subfield K) U ∧
      ScatCaps.LinearSets.HasRank (⊥ : Subfield K) U (3 * t / 2) ∧
      ScatCaps.LinearSets.IsScattered (⊥ : Subfield K) (⊤ : Subfield K) U) :
    ∃ S : Set (Fin n → K), IsCompleteCap S ∧ S.ncard = 2 * 2 ^ (t * (n - 1) / 2) := by
  have ht1 := t_gt_one K t hK ht
  have := charP2 K t hK
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨s, hs⟩ := ht
  have hts : t = 2 * s := by omega
  obtain ⟨U, hUsub, hUrank, hUsc⟩ := hL
  have hTC := (proposition_4_3 K t hK ht1 U hUsub).1 hUsc
  obtain ⟨G0, hG0⟩ := hTC.2
  have hG0max : IsMaximalTranslationCap (KG G0) := by
    rw [hG0]
    refine ⟨hTC, ?_⟩
    unfold ScatCaps.LinearSets.HasRank at hUrank
    rw [Subfield.card_bot K 2] at hUrank
    rw [← Nat.card_coe_set_eq, hUrank, Nat.card_eq_fintype_card, hK, ← pow_mul, ← pow_mul]
    congr 1
    rw [hts, show 3 * (2 * s) = 2 * (3 * s) by ring, Nat.mul_div_cancel_left _ (by norm_num)]
    ring
  obtain ⟨m, hm⟩ := hne
  obtain ⟨k, rfl⟩ : ∃ k, n = (2 * k + 3) + 1 := ⟨m - 2, by omega⟩
  obtain ⟨G, hG⟩ := odd_max K t hK ht1 G0 hG0max k
  refine ⟨doubling (KG G), lemma_4_6 K t hK ht1 G hG, ?_⟩
  rw [doubling_ncard]
  congr 1
  have h2 := hG.2
  rw [Nat.card_eq_fintype_card, hK, ← pow_mul, hts,
    show 2 * s * (2 * k + 3) = (s * (2 * k + 3)) * 2 by ring, pow_mul] at h2
  have h3 := Nat.pow_left_injective (by norm_num : (2 : ℕ) ≠ 0) h2
  rw [h3, hts, Nat.add_sub_cancel, show 2 * s * (2 * k + 3) = 2 * (s * (2 * k + 3)) by ring,
    Nat.mul_div_cancel_left _ (by norm_num)]

end ScatCapsAux13

open ScatCaps.Caps ScatCapsAux13 in
theorem solution (K : Type*) [Field K] [Fintype K] (t n : ℕ)
    (hK : Fintype.card K = 2 ^ t) (ht : Even t) (hn : 4 ≤ n) (hne : Even n) :
    ∃ S : Set (Fin n → K), IsCompleteCap S ∧ S.ncard = 2 * 2 ^ (t * (n - 1) / 2) := by
  have ht1 := t_gt_one K t hK ht
  have := charP2 K t hK
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine main47 K t n hK ht hn hne ?_
  have hcase : (2 = 2 ∧ 4 ≤ t) ∨ ¬ 3 ∣ t ∨ (2 % 3 = 1 ∧ 3 ∣ t) := by
    by_cases h4 : 4 ≤ t
    · exact Or.inl ⟨rfl, h4⟩
    · right; left
      obtain ⟨s, hs⟩ := ht
      have : t = 2 := by omega
      subst this; norm_num
  exact ScatCaps.LinearSets.theorem_1_2 K ⊥ 2 t 3 (Subfield.card_bot K 2) hK ht (by norm_num) hcase
