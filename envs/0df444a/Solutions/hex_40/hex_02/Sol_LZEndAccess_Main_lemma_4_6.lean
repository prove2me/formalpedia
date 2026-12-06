-- Prove2me | solution 1 for LZEndAccess.Main.lemma_4_6
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T04:35:45.340437+00:00
-- url     : https://prove2.me/submissions/749f75d9-b35c-4b8b-ab53-65580e149a42

import Mathlib
import Definitions.hex_08.hex_9a.Def_LZEndAccess_Main_LZEnd

set_option autoImplicit false

namespace LZEndAccess.Main

namespace L46Proof

theorem ph_eq (Z : List Phrase) (t : ℕ) (h1 : 1 ≤ t) (h2 : t ≤ Z.length) :
    ph Z t = Z[t - 1]'(by omega) := by
  unfold ph
  exact List.getD_eq_getElem _ _ _

theorem b_mono (S : List ℕ) (Z : List Phrase) (hZ : IsLZEnd S Z) :
    ∀ d s, 1 ≤ s → s + d ≤ Z.length → (ph Z s).b ≤ (ph Z (s + d)).b
  | 0, s, _, _ => le_rfl
  | d + 1, s, hs, hd => by
    have ih := b_mono S Z hZ d s hs (by omega)
    obtain ⟨_, _, _, hcons, hph⟩ := hZ
    have h1 := hcons (s + (d + 1)) (by omega) hd
    have h2 := (hph (s + (d + 1)) (by omega) hd).1
    have e : s + (d + 1) - 1 = s + d := by omega
    rw [e] at h1
    omega

theorem b_mono' (S : List ℕ) (Z : List Phrase) (hZ : IsLZEnd S Z) (s t : ℕ) (hs : 1 ≤ s)
    (hst : s ≤ t) (ht : t ≤ Z.length) : (ph Z s).b ≤ (ph Z t).b := by
  have := b_mono S Z hZ (t - s) s hs (by omega)
  rwa [show s + (t - s) = t by omega] at this

/-- The phrase index of `i` is at most any phrase index `s` with `i ≤ b_s`. -/
theorem pidx_le (Z : List Phrase) (i s : ℕ) (hs : 1 ≤ s) (hsz : s ≤ Z.length)
    (hb : i ≤ (ph Z s).b) : phraseIdx Z i ≤ s := by
  unfold phraseIdx
  by_contra hlt
  have h := List.not_of_lt_findIdx (p := fun (p : Phrase) => decide (i ≤ p.b)) (xs := Z)
    (i := s - 1) (by omega)
  rw [ph_eq Z s hs hsz] at hb
  simp only [decide_eq_false_iff_not] at h
  exact h hb

theorem pidx_spec (S : List ℕ) (Z : List Phrase) (hZ : IsLZEnd S Z) (i : ℕ) (hi : 1 ≤ i)
    (hin : i ≤ S.length) :
    1 ≤ phraseIdx Z i ∧ phraseIdx Z i ≤ Z.length ∧
      (ph Z (phraseIdx Z i)).a ≤ i ∧ i ≤ (ph Z (phraseIdx Z i)).b := by
  obtain ⟨hne, ha1, hbz, hcons, _⟩ := hZ
  have hzpos : 1 ≤ Z.length := List.length_pos_iff.mpr hne
  have hle : phraseIdx Z i ≤ Z.length := pidx_le Z i Z.length hzpos le_rfl (by omega)
  have hlt : Z.findIdx (fun (p : Phrase) => decide (i ≤ p.b)) < Z.length := by
    unfold phraseIdx at hle
    omega
  have hget := List.findIdx_getElem (p := fun (p : Phrase) => decide (i ≤ p.b)) (w := hlt)
  simp only [decide_eq_true_eq] at hget
  have hb : i ≤ (ph Z (phraseIdx Z i)).b := by
    rw [ph_eq Z _ (by unfold phraseIdx; omega) hle]
    simpa [phraseIdx] using hget
  refine ⟨by unfold phraseIdx; omega, hle, ?_, hb⟩
  by_cases h1 : phraseIdx Z i = 1
  · rw [h1]; omega
  · have h2 := hcons (phraseIdx Z i) (by unfold phraseIdx at h1 ⊢; omega) hle
    rw [h2]
    have h3 := List.not_of_lt_findIdx (p := fun (p : Phrase) => decide (i ≤ p.b)) (xs := Z)
      (i := phraseIdx Z i - 2) (by unfold phraseIdx at h1 ⊢; omega)
    simp only [decide_eq_false_iff_not, not_le] at h3
    rw [ph_eq Z (phraseIdx Z i - 1) (by unfold phraseIdx at h1 ⊢; omega) (by omega)]
    have e : phraseIdx Z i - 1 - 1 = phraseIdx Z i - 2 := by omega
    simp only [e]
    omega

theorem lemma_4_6 (S : List ℕ) (Z : List Phrase) (hZ : IsLZEnd S Z)
    (i : ℕ) (hi : 1 ≤ i) (hin : i ≤ S.length) (j : ℕ) (hj : J Z i = some j) :
    IsLegalJump S Z i j := by
  obtain ⟨ht1, htz, hta, htb⟩ := pidx_spec S Z hZ i hi hin
  set t := phraseIdx Z i with ht
  unfold J at hj
  rw [← ht] at hj
  by_cases hsrc : (ph Z t).src = 0
  · rw [if_pos hsrc] at hj; cases hj
  rw [if_neg hsrc, Option.some.injEq] at hj
  subst hj
  have hph := (hZ.2.2.2.2 t ht1 htz)
  obtain ⟨hab, hcase⟩ := hph
  rcases hcase with ⟨h0, _⟩ | ⟨hs1, hst, hlen, hcopy⟩
  · exact absurd h0 hsrc
  set s := (ph Z t).src with hs
  have hbst : (ph Z s).b ≤ (ph Z t).b := b_mono' S Z hZ s t hs1 (by omega) htz
  unfold delta
  show IsLegalJump S Z i (i - ((ph Z t).b - (ph Z s).b))
  have hlen' : (ph Z t).len = (ph Z t).b + 1 - (ph Z t).a := rfl
  refine ⟨by omega, by omega, ?_, ?_⟩
  · have := hcopy (i - (ph Z t).a) (by omega)
    have e1 : (ph Z t).a + (i - (ph Z t).a) = i := by omega
    have e2 : (ph Z s).b + 1 - (ph Z t).len + (i - (ph Z t).a) =
        i - ((ph Z t).b - (ph Z s).b) := by omega
    rw [e1, e2] at this
    exact this
  · -- the jump lands at or before `b_s`, so its phrase ends no later than `b_s`
    have hjs : i - ((ph Z t).b - (ph Z s).b) ≤ (ph Z s).b := by omega
    have hp := pidx_le Z (i - ((ph Z t).b - (ph Z s).b)) s hs1 (by omega) hjs
    obtain ⟨hq1, _, _, _⟩ := pidx_spec S Z hZ (i - ((ph Z t).b - (ph Z s).b)) (by omega)
      (by omega)
    have hbq := b_mono' S Z hZ _ s hq1 hp (by omega)
    unfold rVal
    rw [← ht]
    omega

end L46Proof

end LZEndAccess.Main

open LZEndAccess.Main in
theorem solution (S : List ℕ) (Z : List Phrase) (hZ : IsLZEnd S Z)
    (i : ℕ) (hi : 1 ≤ i) (hin : i ≤ S.length) (j : ℕ) (hj : J Z i = some j) :
    IsLegalJump S Z i j :=
  L46Proof.lemma_4_6 S Z hZ i hi hin j hj

#print axioms solution
