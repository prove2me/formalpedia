-- Prove2me | solution 1 for PandoraComb.proposition_4_2
-- status  : ACCEPTED   (disprove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:00:13.039948+00:00
-- url     : https://prove2.me/submissions/93c5a804-0228-4bc7-be54-beeb48471c08

import Definitions.hex_ce.hex_1d.Def_PandoraComb_Bernoullify
import Definitions.hex_a0.hex_62.Def_SubsamplingSM_Offline_IsSubmodular

set_option autoImplicit false

open PandoraComb

theorem solution : ¬ (∀ {ι κ : Type} [DecidableEq ι] [DecidableEq κ]
    (c : Finset ι → ℝ) (hsub : SubsamplingSM.Offline.IsSubmodular c),
    SubsamplingSM.Offline.IsSubmodular (liftCost (κ := κ) c)) := by
  classical
  intro h
  let c : Finset PUnit → ℝ := fun S => -(S.card : ℝ)
  have hc : SubsamplingSM.Offline.IsSubmodular c := by
    intro A B e hAB heB
    have heA : e ∉ A := fun he => heB (hAB he)
    simp only [c, Finset.card_insert_of_notMem heA, Finset.card_insert_of_notMem heB,
      Nat.cast_add, Nat.cast_one]
    ring_nf
    exact le_rfl
  let a : PUnit × Bool := ⟨PUnit.unit, false⟩
  let b : PUnit × Bool := ⟨PUnit.unit, true⟩
  have hb : b ∉ ({a} : Finset (PUnit × Bool)) := by simp [a, b]
  have hbad := h (κ := Bool) c hc ∅ {a} b (Finset.empty_subset _) hb
  norm_num [liftCost, c, a, b] at hbad
