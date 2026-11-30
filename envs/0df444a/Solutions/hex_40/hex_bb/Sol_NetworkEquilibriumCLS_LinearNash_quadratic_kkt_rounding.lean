-- Prove2me | solution 1 for NetworkEquilibriumCLS.LinearNash.quadratic_kkt_rounding
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T01:52:11.165061+00:00
-- url     : https://prove2.me/submissions/ebbedb1b-17b3-41d0-a52c-d1ae868a7db1

import Theorems.hex_71.hex_ae.Thm_NetworkEquilibriumCLS_LinearNash_KKTRound_rounding_correct
import Theorems.hex_a7.hex_8b.Thm_NetworkEquilibriumCLS_LinearNash_KKTRound_rounding_poly

open NetworkEquilibriumCLS.LinearNash NetworkEquilibriumCLS.LinearNash.KKTRound

theorem solution :
    ∃ (epsilon : List Bool → ℚ)
      (decode : List (Option (Bool ⊕ Bool)) → List Bool),
    PolyTime (fun x => encRat (epsilon x)) ∧ PolyTime decode ∧
    ∀ (m : ℕ), 0 < m → ∀ p : Quadratic m,
      0 < epsilon (encQuadratic p) ∧
      ∀ y, approxAnswers p (epsilon (encQuadratic p)) y →
        quadraticSearch.answer (encQuadratic p) (decode (pairCode (encQuadratic p) y)) := by
  obtain ⟨hε, D, hD, hDs⟩ := rounding_poly
  refine ⟨roundEps, D, hε, hD, fun m hm p => ⟨?_, fun y hy => ?_⟩⟩
  · unfold roundEps epsN; positivity
  · obtain ⟨z, rfl, hz⟩ := hy
    obtain ⟨hlen, hkkt⟩ := rounding_correct m hm p z hz
    have hE : encVector z = encList encRat (List.ofFn z) := rfl
    rw [hE, hDs]
    refine ⟨m, hm, p, rfl, fun i => (roundDecode p (List.ofFn z)).getD i 0, ?_, hkkt⟩
    have hL : List.ofFn (fun i : Fin m => (roundDecode p (List.ofFn z)).getD i 0) = roundDecode p (List.ofFn z) := by
      apply List.ext_getElem
      · simp [hlen]
      · intro n h1 h2
        simp [List.getD_eq_getElem?_getD, h2]
    show encList encRat (List.ofFn _) = _
    rw [hL]
