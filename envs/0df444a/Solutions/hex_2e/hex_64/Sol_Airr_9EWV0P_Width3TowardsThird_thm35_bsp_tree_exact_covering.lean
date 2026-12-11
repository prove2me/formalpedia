-- Prove2me | solution 1 for Airr_9EWV0P.Width3TowardsThird.thm35_bsp_tree_exact_covering
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T13:31:47.828895+00:00
-- url     : https://prove2.me/submissions/0b11a436-224d-4267-b796-eb8288e6fd37

import Definitions.hex_57.hex_63.Def_Width3TowardsThird_9EWV0P

open Airr_9EWV0P.Width3TowardsThird Airr_9EWV0P.Width3TowardsThird.Q Airr_9EWV0P Width3TowardsThird Q

theorem solution {d : Nat}
    (P : (Fin d → Int) → Nat → Prop)
    (hscale : ∀ x cid, P (scalePt x) cid → P x cid) :
    ∀ (t : BSPTree d) (b : Box d), bspCovers P t b → ∀ x, inBox x b → ∃ cid, P x cid := by
  intro t
  induction t with
  | leaf cid =>
    intro b hcov x hx
    exact ⟨cid, hcov x hx⟩
  | split ax l r ihl ihr =>
    intro b hcov x hx
    cases hcov with
    | intro hl hr =>
    by_cases hmid : 2 * x ax ≤ (b ax).1 + (b ax).2
    · have hxL : inBox (scalePt x) (splitLeft ax b) := by
        intro i
        dsimp only [scalePt, splitLeft]
        by_cases hi : i = ax
        · subst hi; simp only [ite_true]
          have hxi := hx i
          exact ⟨by omega, hmid⟩
        · simp only [hi, ite_false]
          have hxi := hx i
          exact ⟨by omega, by omega⟩
      have ⟨cid, hP⟩ := ihl (splitLeft ax b) hl (scalePt x) hxL
      exact ⟨cid, hscale x cid hP⟩
    · have hxR : inBox (scalePt x) (splitRight ax b) := by
        intro i
        dsimp only [scalePt, splitRight]
        by_cases hi : i = ax
        · subst hi; simp only [ite_true]
          have hxi := hx i
          exact ⟨by omega, by omega⟩
        · simp only [hi, ite_false]
          have hxi := hx i
          exact ⟨by omega, by omega⟩
      have ⟨cid, hP⟩ := ihr (splitRight ax b) hr (scalePt x) hxR
      exact ⟨cid, hscale x cid hP⟩
