-- Prove2me | solution 1 for LateralTheory.E.GluedCurveChartOverlaps.dr_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T22:40:19.622407+00:00
-- url     : https://prove2.me/submissions/689d8e87-beb9-4a87-811d-18522ba8416f

import Definitions.hex_18.hex_32.Def_Development_EtaleCohomology_EtaleSheaves_LeafGlueIsProperPf
import Definitions.hex_16.hex_41.Def_Development_EtaleCohomology_EtaleSheaves_LeafSpecGenClosed

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite LateralTheory.E.E4 LateralTheory.E.LeafGlueProperPf
open LateralTheory LateralTheory.E LateralTheory.E.GluedCurveChartOverlaps
namespace LateralTheory.E.GluedCurveChartOverlaps
theorem _root_.solution {Ω L : Type} [Field Ω] [Field L] [Algebra Ω L] (A B : Subalgebra Ω L) (u : L) (hu : u⁻¹ ∈ B) :
    Dr Ω A u ≤ Algebra.adjoin Ω ((A : Set L) ∪ B) :=
  Algebra.adjoin_mono (Set.union_subset_union_right _ (Set.singleton_subset_iff.mpr hu))
end LateralTheory.E.GluedCurveChartOverlaps
