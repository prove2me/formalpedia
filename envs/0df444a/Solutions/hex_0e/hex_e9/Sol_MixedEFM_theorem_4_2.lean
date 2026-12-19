-- Prove2me | solution 1 for MixedEFM.theorem_4_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T03:13:56.383283+00:00
-- url     : https://prove2.me/submissions/b565d402-f6ca-44c8-ac3e-6d8938c0683a

import Theorems.hex_c1.hex_c1.Thm_MixedEFM_ef1_envyFreeable_exists
import Theorems.hex_b6.hex_e3.Thm_MixedEFM_ef1_envyFreeable_polytime

open MixedEFM

theorem solution :
    (∀ {Agent Item : Type} [Fintype Agent] [Nonempty Agent] [DecidableEq Agent]
      [Fintype Item] [DecidableEq Item] (I : Model Agent Item),
      ∃ A : Allocation Agent Item, Fairness.EF1 I A ∧ Fairness.EnvyFreeable I A) ∧
    RatInstance.HasPolytimeSelector (fun I A =>
      Fairness.EF1 I.toModel A ∧ Fairness.EnvyFreeable I.toModel A) :=
  ⟨fun I => ef1_envyFreeable_exists I, ef1_envyFreeable_polytime⟩
