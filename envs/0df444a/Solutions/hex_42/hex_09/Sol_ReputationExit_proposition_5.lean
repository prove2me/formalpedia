-- Prove2me | solution 1 for ReputationExit.proposition_5
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T08:33:03.170177+00:00
-- url     : https://prove2.me/submissions/f7c80535-0132-4840-bfe7-d58cfdba6d20
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_bb.hex_16.Thm_ReputationExit_cutoff_threshold
import Theorems.hex_cd.hex_08.Thm_ReputationExit_proposition_5_cutoff

set_option autoImplicit false

open ReputationExit MeasureTheory Set in
theorem solution (G : RegimeGame) :
    ∃ ςt > 0, ∀ ς ∈ Set.Ioo (0 : ℝ) ςt, G.Assumption3 ς →
      ∃ xstar θstar : ℝ → ℝ,
        (∀ c > 0, G.SurvivesIDSDS ς c (RegimeGame.cutoff (xstar c)) ∧
          ∀ π : AttackProfile, G.SurvivesIDSDS ς c π →
            π.1 =ᵐ[G.signalLaw ς] (RegimeGame.cutoff (xstar c)).1) ∧
        StrictAntiOn θstar (Set.Ioi 0) ∧
        ∀ c > 0, ∀ θ : ℝ,
          θ ≤ G.attackMass ς (RegimeGame.cutoff (xstar c)).1 θ ↔ θ ≤ θstar c := by
  obtain ⟨ςt, hςt, h⟩ := proposition_5_cutoff G
  refine ⟨ςt, hςt, fun ς hς hA3 => ?_⟩
  obtain ⟨xstar, hx1, hx2⟩ := h ς hς hA3
  obtain ⟨θh, hmono, hiff⟩ := cutoff_threshold G hς.1 hA3.2.2.1 hA3.2.2.2.2.2.2.1
    hA3.2.2.2.2.2.2.2.1
  exact ⟨xstar, θh ∘ xstar, hx1, fun a ha b hb hab => hmono (hx2 ha hb hab),
    fun c _ θ => hiff (xstar c) θ⟩
