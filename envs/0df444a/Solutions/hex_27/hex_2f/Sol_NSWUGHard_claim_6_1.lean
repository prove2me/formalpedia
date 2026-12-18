-- Prove2me | solution 1 for NSWUGHard.claim_6_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T05:01:34.167507+00:00
-- url     : https://prove2.me/submissions/6b423e43-fb9a-4267-a046-2684373a8b6a

import Mathlib
import Definitions.hex_cf.hex_70.Def_NSWUGHard_GapReduction
import Definitions.hex_30.hex_1a.Def_NSWUGHard_GoodNodes
import Definitions.hex_7a.hex_4d.Def_NSWUGHard_Objectives
import Theorems.hex_f8.hex_45.Thm_NSWUGHard_Red_decode

noncomputable section
open Classical

open NSWUGHard NSWUGHard.UGInstance in
theorem solution (L : UGInstance) (hR : 0 < L.R) (hreg : L.IsBiregular) (ε τ : ℝ) (d : ℕ)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hτ : 0 < τ) (hd : 1 ≤ d)
    (hNo : L.No (ε * τ ^ 2 / (8 * d)))
    (s : L.RGood (ε * τ ^ 2 / (8 * d)) → ℝ) (hs : L.GapSizeSpec s)
    (X : Allocation L.RAgent (L.RGood (ε * τ ^ 2 / (8 * d))))
    (hfeas : GapFeasible s (fun _ => (1 : ℝ)) X) :
    ((L.goodNodes (L.fA X) d τ).card : ℝ) ≤ ε * (L.nB : ℝ) :=
  NSWUGHard.Red.decode L hreg ε τ d hε0 hτ hd hNo (L.fA X)
    (fun a x => by unfold UGInstance.fA; split_ifs <;> norm_num)
