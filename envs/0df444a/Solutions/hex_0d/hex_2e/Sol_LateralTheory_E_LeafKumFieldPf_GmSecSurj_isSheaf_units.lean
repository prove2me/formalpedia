-- Prove2me | solution 1 for LateralTheory.E.LeafKumFieldPf.GmSecSurj.isSheaf_units
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:50:20.305888+00:00
-- url     : https://prove2.me/submissions/a9e0ceef-7fd7-477a-8afd-860496831ee6

import Definitions.hex_19.hex_f0.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_KummerH0Surjection
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Definitions.hex_6b.hex_58.Def_Development_EtaleCohomology_EtaleSheaves_KummerFields_GmSecSurj
import Theorems.hex_63.hex_28.Thm_LateralTheory_E_LeafKumFieldPf_GmSecSurj_isSheaf_P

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
open LateralTheory LateralTheory.E LateralTheory.E.LeafKumFieldPf LateralTheory.E.LeafKumFieldPf.GmSecSurj
namespace LateralTheory.E.LeafKumFieldPf.GmSecSurj
theorem _root_.solution : Presheaf.IsSheaf Scheme.etaleTopology.{0} (Scheme.Γ ⋙ unitsF) :=
  (Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget _)).mpr
    ((isSheaf_iff_isSheaf_of_type _ _).mpr isSheaf_P)
end LateralTheory.E.LeafKumFieldPf.GmSecSurj
