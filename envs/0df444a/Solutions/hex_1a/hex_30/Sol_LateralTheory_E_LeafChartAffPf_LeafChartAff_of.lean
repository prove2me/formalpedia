-- Prove2me | solution 1 for LateralTheory.E.LeafChartAffPf.LeafChartAff_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T20:37:24.296139+00:00
-- url     : https://prove2.me/submissions/5246eb4f-0dcb-4715-ae63-687ae43781b4

import Definitions.hex_5e.hex_f1.Def_Development_EtaleCohomology_EtaleSheaves_LeafChartPf
import Definitions.hex_9e.hex_7d.Def_Development_EtaleCohomology_EtaleSheaves_LeafChartAffPf
import Theorems.hex_06.hex_04.Thm_LateralTheory_E_LeafChartAffPf_stdAway_pf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite
open LateralTheory LateralTheory.E LateralTheory.E.LeafChartAffPf
namespace LateralTheory.E.LeafChartAffPf
theorem _root_.solution (hG : ChartGeo) (hW : ChartAway) : LateralTheory.E.LeafChartPf.LeafChartAff := by
  intro X Z S p ι _ d e _ _ x hx W hxW
  obtain ⟨A, B, _, _, _, I, h1, hloc, j, _, ⟨y0, rfl⟩, hjW, hj⟩ := hG p ι d e x hx W hxW
  have hI : I ≤ (show PrimeSpectrum B from y0).asIdeal := (hj y0).1 hx
  obtain ⟨g, hg, h2⟩ := hloc _ (show PrimeSpectrum B from y0).isPrime hI
  obtain ⟨j', hj', hsub, hcov, hiff⟩ := hW (Set.range ι) B j I g hj
  exact ⟨A, Localization.Away g, inferInstance, inferInstance, inferInstance, I.map (algebraMap B _),
    stdAway_pf _ A B g h1, h2, j', hj', hcov y0 hg, hsub.trans hjW, hiff⟩
end LateralTheory.E.LeafChartAffPf
