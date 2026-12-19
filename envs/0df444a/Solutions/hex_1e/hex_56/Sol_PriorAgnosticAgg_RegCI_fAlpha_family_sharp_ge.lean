-- Prove2me | solution 1 for PriorAgnosticAgg.RegCI_fAlpha_family_sharp_ge
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T20:08:33.830002+00:00
-- url     : https://prove2.me/submissions/dfa7aca4-9b90-46fb-81ae-4af01f4f5379

import Mathlib
import Definitions.hex_72.hex_9e.Def_PriorAgnosticAgg_fAlpha
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
import Theorems.hex_af.hex_12.Thm_PriorAgnosticAgg_binRegret_le_Reg_two
import Theorems.hex_d4.hex_40.Thm_PriorAgnosticAgg_binRegret_fAlpha_family_sharp_ge

universe u

open PriorAgnosticAgg in
theorem solution :
    (((2551/100000 : ℝ)) : EReal) ≤ ⨅ α ∈ Set.Icc (0:ℝ) 1, RegCI.{u} (fAlpha α) := by
  obtain ⟨θ₁, lam, a, h0, h1, hl, ha, hfam⟩ := binRegret_fAlpha_family_sharp_ge
  refine le_iInf₂ fun α hα => ?_
  have h := binRegret_le_Reg_two.{u} (fAlpha α) θ₁ 1 ⟨h0, h1, le_rfl⟩ lam a 1 a 1
    hl ha (by norm_num) ha (by norm_num)
  refine le_trans (EReal.coe_le_coe_iff.mpr (hfam α hα)) (le_trans h ?_)
  unfold RegCI Reg
  exact iSup₂_le fun I hI => le_iSup₂ (f := fun (J : Instance.{u}) (_ : J.IsCI) =>
    ((regret (fAlpha α) J : ℝ) : EReal)) I hI.1
