-- Prove2me | solution 1 for MixedPB.greedy_rejection_witness
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T14:31:25.717184+00:00
-- url     : https://prove2.me/submissions/b15c1074-5c89-4765-a6d2-36f71370989c

import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy

set_option autoImplicit false

open MixedPB in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (B_G : ℝ) (S₀ T : Finset P)
    (h : GreedyRun I B_G .standard S₀ T) (p : P) (hp : p ∉ T) :
    ∃ P' : Finset P, S₀ ⊆ P' ∧ P' ⊆ T ∧
      (∀ q ∈ P' \ S₀, (supporters I p).card ≤ (supporters I q).card) ∧
      B_G < costSet I P' + I.cost p := by
  revert hp
  induction h with
  | stop S hstop =>
    intro hpS
    exact ⟨S, subset_rfl, subset_rfl, fun q hq => absurd (Finset.mem_sdiff.1 hq).1
      (Finset.mem_sdiff.1 hq).2, hstop p hpS⟩
  | stop_early S q hv _ _ => exact absurd hv (by decide)
  | step_standard S T q hv hmax hrest ih =>
    intro hpT
    obtain ⟨P', hsub, hPT, hsupp, hcost⟩ := ih hpT
    have hST : S ⊆ T := (Finset.subset_insert q S).trans (hsub.trans hPT)
    have hpS : p ∉ S := fun h => hpT (hST h)
    by_cases haff : costSet I S + I.cost p ≤ B_G
    · have hpq : (supporters I p).card ≤ (supporters I q).card := hmax.2 p ⟨hpS, haff⟩
      refine ⟨P', (Finset.subset_insert q S).trans hsub, hPT, fun x hx => ?_, hcost⟩
      obtain ⟨hxP, hxS⟩ := Finset.mem_sdiff.1 hx
      by_cases hxq : x = q
      · rw [hxq]; exact hpq
      · exact hsupp x (Finset.mem_sdiff.2 ⟨hxP, fun h => by
          rcases Finset.mem_insert.1 h with h | h
          · exact hxq h
          · exact hxS h⟩)
    · exact ⟨S, subset_rfl, hST, fun x hx => absurd (Finset.mem_sdiff.1 hx).1
        (Finset.mem_sdiff.1 hx).2, not_le.1 haff⟩
  | step_early S T q hv _ _ _ _ => exact absurd hv (by decide)
