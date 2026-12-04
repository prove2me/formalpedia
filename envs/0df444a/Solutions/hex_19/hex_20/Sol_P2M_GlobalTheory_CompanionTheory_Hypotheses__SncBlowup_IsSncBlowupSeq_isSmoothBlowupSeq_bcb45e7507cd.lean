-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_Hypotheses__SncBlowup_IsSncBlowupSeq_isSmoothBlowupSeq_bcb45e7507cd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T07:06:05.955577+00:00
-- url     : https://prove2.me/submissions/6a71b2c0-1719-47f6-91a6-8efda6d91944

import Mathlib
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_50.hex_aa.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsEmptyOfEffCartierBot_aede151d28a98fb7
import Definitions.hex_05.hex_79.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Geometry__NotSubsetOfDenseCompl_8b1e5979a66a1baf
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂
open GlobalTheory.CompanionTheory.Hypotheses₂.SncBlowup
namespace GlobalTheory.CompanionTheory.Hypotheses₂.SncBlowup
namespace IsSncBlowupSeq
theorem _root_.solution {S X X' : Scheme.{0}} {g : X ⟶ S} {E : Closeds X} {s : X' ⟶ X}
    {E' : Closeds X'} (h : IsSncBlowupSeq g E s E') : IsSmoothBlowupSeq g Set.univ s := by
  induction h with
  | id => exact IsSmoothBlowupSeq.id
  | step Z π _ _ hZ _ hB ih => exact IsSmoothBlowupSeq.step Z π ih hZ (Set.subset_univ _) hB
end IsSncBlowupSeq
end GlobalTheory.CompanionTheory.Hypotheses₂.SncBlowup
