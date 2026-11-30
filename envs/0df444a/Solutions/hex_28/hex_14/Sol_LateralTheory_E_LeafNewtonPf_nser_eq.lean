-- Prove2me | solution 1 for LateralTheory.E.LeafNewtonPf.nser_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:55:38.27285+00:00
-- url     : https://prove2.me/submissions/e5f38350-b5ab-462b-9d43-0ff03ef75807

import Definitions.hex_c5.hex_13.Def_Development_EtaleCohomology_EtaleSheaves_InstCommRingR
import Definitions.hex_9d.hex_57.Def_Development_EtaleCohomology_EtaleSheaves_LeafNewtonPf
import Theorems.hex_3d.hex_65.Thm_LateralTheory_E_LeafNewtonPf_uniq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries
open LateralTheory LateralTheory.E LateralTheory.E.LeafNewtonPf
namespace LateralTheory.E.LeafNewtonPf
theorem _root_.solution {A : Type 1} [CommRing A] (c : ℕ → A) {s : PowerSeries A} (h0 : constantCoeff (mk c) = 1)
    (h : s * mk c = -(X * derivative A (mk c))) : nser c = s := uniq h0 h
end LateralTheory.E.LeafNewtonPf
