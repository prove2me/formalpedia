-- Prove2me | solution 1 for LateralTheory.E.H2CurveOrder.LeafKumSecSurjPf.kum_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:45:14.203437+00:00
-- url     : https://prove2.me/submissions/02ca71a7-fe51-491e-bb5b-b5359f1f1db1

import Definitions.hex_19.hex_f0.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_KummerH0Surjection
import Definitions.hex_97.hex_f4.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumSecSurjPf
import Theorems.hex_0e.hex_bd.Thm_LateralTheory_E_H2CurveOrder_KummerH0Surjection_kumSC_g_kumM


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.E4 LateralTheory.E.H2CurveOrder.LeafKumSeqPf LateralTheory.E.H2CurveOrder.KummerH0Surjection
open LateralTheory LateralTheory.E LateralTheory.E.H2CurveOrder LateralTheory.E.H2CurveOrder.LeafKumSecSurjPf
namespace LateralTheory.E.H2CurveOrder.LeafKumSecSurjPf
theorem _root_.solution (q : ℕ) {U : Scheme.{0}} (s : Sec Gm U) :
    Presheaf.imageSieve (powGm q).hom s ≤ Presheaf.imageSieve (kumM q).hom s := by
  rintro V f ⟨t, ht⟩
  refine ⟨(kumSC q).g.hom.app _ t, ?_⟩
  rw [← ht, ← kumSC_g_kumM q]
  rfl
end LateralTheory.E.H2CurveOrder.LeafKumSecSurjPf
