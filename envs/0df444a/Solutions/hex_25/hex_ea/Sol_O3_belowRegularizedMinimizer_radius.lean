-- Prove2me | solution 1 for O3.belowRegularizedMinimizer_radius
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:50:05.275189+00:00
-- url     : https://prove2.me/submissions/3903b356-7dc2-4c0a-a4d7-99bb3c2d9a7f

import Definitions.hex_06.hex_23.Def_O3_BelowTwo
import Definitions.hex_8f.hex_cd.Def_O3_Stage2RouteC
import Definitions.hex_1d.hex_1f.Def_O3_Stage4AlgebraRadius
import Theorems.hex_cc.hex_16.Thm_O3_lpNorm_nonneg


set_option autoImplicit true
open O3
namespace O3
theorem _root_.solution {d : ℕ} {p lambda : ℝ}
    (hlambda : 0 < lambda)
    {f : Point d → ℝ} {x0 xlambda : Point d}
    (hmin_nonempty : (MinimizerSet f).Nonempty)
    (hxlambda : ∀ z, belowPhi p lambda f x0 xlambda ≤
      belowPhi p lambda f x0 z) :
    lpNorm p (xlambda - x0) ≤ minimizerDistance p f x0 := by
  let distances : Set ℝ :=
    (fun x : Point d ↦ lpNorm p (x - x0)) '' MinimizerSet f
  have hdistances : distances.Nonempty := hmin_nonempty.image _
  change lpNorm p (xlambda - x0) ≤ sInf distances
  apply le_csInf hdistances
  intro r hr
  rcases hr with ⟨xstar, hxstar, rfl⟩
  have hfstar : f xstar ≤ f xlambda := hxstar xlambda
  have hphi := hxlambda xstar
  have hleft : 0 ≤ lpNorm p (xlambda - x0) := lpNorm_nonneg _ _
  have hright : 0 ≤ lpNorm p (xstar - x0) := lpNorm_nonneg _ _
  unfold belowPhi quadraticRegularizer at hphi
  have hsquares : (lpNorm p (xlambda - x0)) ^ (2 : ℕ) ≤
      (lpNorm p (xstar - x0)) ^ (2 : ℕ) := by
    nlinarith
  nlinarith
end O3
