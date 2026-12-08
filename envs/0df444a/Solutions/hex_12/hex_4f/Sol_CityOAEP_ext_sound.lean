-- Prove2me | solution 1 for CityOAEP.ext_sound
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T22:19:40.716845+00:00
-- url     : https://prove2.me/submissions/8cdf3976-6645-44a9-80f9-5a7002521c22

import Mathlib
import Definitions.hex_67.hex_5e.Def_CityOAEP

namespace CityOAEP

theorem sol_oaep_correct {M Z R : Type} [AddCommGroup M] [AddCommGroup Z] [AddCommGroup R]
    [Fintype M] [Fintype Z] [Fintype R] [DecidableEq M] [DecidableEq Z] [DecidableEq R]
    (F : TDP (Dom M Z R)) (hF : F.Correct) (kc : F.KC) (m : M) (r : R) :
    (∀ (G : R → M × Z) (H : M × Z → R),
      oaepDec F G H (F.keygen kc).2 (oaepEnc F G H (F.keygen kc).1 m r) = some m) ∧
    (∀ (G : R → M) (H' : R × M → Z) (H : M × Z → R),
      plusDec F G H' H (F.keygen kc).2 (plusEnc F G H' H (F.keygen kc).1 m r) = some m) := by
  refine ⟨fun G H => ?_, fun G H' H => ?_⟩
  · simp [oaepDec, oaepEnc, hF kc, oaepUnpad, oaepPad]
  · simp [plusDec, plusEnc, hF kc, plusUnpad, plusPad]

theorem sol_ext_sound {M Z R : Type} [AddCommGroup M] [AddCommGroup Z] [AddCommGroup R]
    [Fintype M] [Fintype Z] [Fintype R] [DecidableEq M] [DecidableEq Z] [DecidableEq R]
    (F : TDP (Dom M Z R)) (hF : F.Correct) (kc : F.KC) :
    (∀ (G : R → M × Z) (H : M × Z → R) (gl : List R) (hl : List (M × Z)) (y : Dom M Z R)
        (m : M),
      oaepExt F (F.keygen kc).1 G H gl hl y = some m →
        oaepDec F G H (F.keygen kc).2 y = some m) ∧
    (∀ (G : R → M × Z) (H : M × Z → R) (gl : List R) (hl : List (M × Z)) (m : M) (r : R),
      r ∈ gl → (oaepPad G H m r).1 ∈ hl →
        oaepExt F (F.keygen kc).1 G H gl hl (oaepEnc F G H (F.keygen kc).1 m r) = some m) ∧
    (∀ (G : R → M) (H' : R × M → Z) (H : M × Z → R) (hl' : List (R × M)) (y : Dom M Z R)
        (m : M),
      plusExt F (F.keygen kc).1 G H' H hl' y = some m →
        plusDec F G H' H (F.keygen kc).2 y = some m) ∧
    (∀ (G : R → M) (H' : R × M → Z) (H : M × Z → R) (hl' : List (R × M)) (m : M) (r : R),
      (r, m) ∈ hl' →
        plusExt F (F.keygen kc).1 G H' H hl' (plusEnc F G H' H (F.keygen kc).1 m r) = some m) := by
  have cO : ∀ (G : R → M × Z) (H : M × Z → R) (m : M) (r : R),
      oaepDec F G H (F.keygen kc).2 (oaepEnc F G H (F.keygen kc).1 m r) = some m := by
    intro G H m r; simp [oaepDec, oaepEnc, hF kc, oaepUnpad, oaepPad]
  have cP : ∀ (G : R → M) (H' : R × M → Z) (H : M × Z → R) (m : M) (r : R),
      plusDec F G H' H (F.keygen kc).2 (plusEnc F G H' H (F.keygen kc).1 m r) = some m := by
    intro G H' H m r; simp [plusDec, plusEnc, hF kc, plusUnpad, plusPad]
  have s1 : ∀ (G : R → M × Z) (H : M × Z → R) (gl : List R) (hl : List (M × Z)) (y : Dom M Z R)
      (m : M), oaepExt F (F.keygen kc).1 G H gl hl y = some m →
        oaepDec F G H (F.keygen kc).2 y = some m := by
    intro G H gl hl y m h
    unfold oaepExt at h
    obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp h
    have := List.find?_some hp
    simp only [decide_eq_true_eq] at this
    rw [← this.2]; exact cO G H _ _
  have s3 : ∀ (G : R → M) (H' : R × M → Z) (H : M × Z → R) (hl' : List (R × M)) (y : Dom M Z R)
      (m : M), plusExt F (F.keygen kc).1 G H' H hl' y = some m →
        plusDec F G H' H (F.keygen kc).2 y = some m := by
    intro G H' H hl' y m h
    unfold plusExt at h
    obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp h
    have := List.find?_some hp
    simp only [decide_eq_true_eq] at this
    rw [← this]; exact cP G H' H _ _
  refine ⟨s1, ?_, s3, ?_⟩
  · intro G H gl hl m r hr hs
    have hmem : (r, (oaepPad G H m r).1) ∈ pairs gl hl := by
      simp only [pairs, List.mem_flatMap, List.mem_map]
      exact ⟨r, hr, _, hs, rfl⟩
    have hpred : (fun p : R × (M × Z) => decide ((p.2 - G p.1).2 = 0 ∧
        oaepEnc F G H (F.keygen kc).1 (p.2 - G p.1).1 p.1 = oaepEnc F G H (F.keygen kc).1 m r))
        (r, (oaepPad G H m r).1) = true := by
      simp [oaepPad, oaepEnc]
    cases hf : (pairs gl hl).find? (fun p => decide ((p.2 - G p.1).2 = 0 ∧
        oaepEnc F G H (F.keygen kc).1 (p.2 - G p.1).1 p.1 =
          oaepEnc F G H (F.keygen kc).1 m r)) with
    | none =>
      exact absurd hpred (by rw [List.find?_eq_none] at hf; exact hf _ hmem)
    | some p =>
      have h1 : oaepExt F (F.keygen kc).1 G H gl hl (oaepEnc F G H (F.keygen kc).1 m r) =
          some (p.2 - G p.1).1 := by unfold oaepExt; rw [hf]; rfl
      rw [h1]
      have := s1 G H gl hl _ _ h1
      rw [cO] at this
      exact this.symm
  · intro G H' H hl' m r hmem
    cases hf : hl'.find? (fun p => decide (plusEnc F G H' H (F.keygen kc).1 p.2 p.1 =
        plusEnc F G H' H (F.keygen kc).1 m r)) with
    | none =>
      rw [List.find?_eq_none] at hf
      exact absurd (hf _ hmem) (by simp)
    | some p =>
      have h1 : plusExt F (F.keygen kc).1 G H' H hl' (plusEnc F G H' H (F.keygen kc).1 m r) =
          some p.2 := by unfold plusExt; rw [hf]; rfl
      rw [h1]
      have := s3 G H' H hl' _ _ h1
      rw [cP] at this
      exact this.symm

end CityOAEP

open CityOAEP in
theorem solution {M Z R : Type} [AddCommGroup M] [AddCommGroup Z] [AddCommGroup R]
    [Fintype M] [Fintype Z] [Fintype R] [DecidableEq M] [DecidableEq Z] [DecidableEq R]
    (F : TDP (Dom M Z R)) (hF : F.Correct) (kc : F.KC) :
    (∀ (G : R → M × Z) (H : M × Z → R) (gl : List R) (hl : List (M × Z)) (y : Dom M Z R)
        (m : M),
      oaepExt F (F.keygen kc).1 G H gl hl y = some m →
        oaepDec F G H (F.keygen kc).2 y = some m) ∧
    (∀ (G : R → M × Z) (H : M × Z → R) (gl : List R) (hl : List (M × Z)) (m : M) (r : R),
      r ∈ gl → (oaepPad G H m r).1 ∈ hl →
        oaepExt F (F.keygen kc).1 G H gl hl (oaepEnc F G H (F.keygen kc).1 m r) = some m) ∧
    (∀ (G : R → M) (H' : R × M → Z) (H : M × Z → R) (hl' : List (R × M)) (y : Dom M Z R)
        (m : M),
      plusExt F (F.keygen kc).1 G H' H hl' y = some m →
        plusDec F G H' H (F.keygen kc).2 y = some m) ∧
    (∀ (G : R → M) (H' : R × M → Z) (H : M × Z → R) (hl' : List (R × M)) (m : M) (r : R),
      (r, m) ∈ hl' →
        plusExt F (F.keygen kc).1 G H' H hl' (plusEnc F G H' H (F.keygen kc).1 m r) = some m) := by
  exact CityOAEP.sol_ext_sound F hF kc
