-- Prove2me | solution 1 for P2M_LateralTheory_E_LeafExcRingPf2_LeafExcRing_of__cadb0bab0517
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:47:05.243604+00:00
-- url     : https://prove2.me/submissions/c6df62a3-35eb-41eb-a9d2-7643e4f9c1e3

import Definitions.hex_f3.hex_9d.Def_Development_EtaleCohomology_EtaleSheaves_LeafExcRingPf
import Definitions.hex_60.hex_1a.Def_Development_EtaleCohomology_EtaleSheaves_LeafExcRingOf
import Theorems.hex_25.hex_ec.Thm_LateralTheory_E_LeafExcRingPf2_leafPb
import Theorems.hex_2f.hex_d0.Thm_LateralTheory_E_LeafExcRingPf_LeafExcRing_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafExcRingPf2
open LateralTheory.E.t_E6Cut LateralTheory.E.LeafExcRingPf
namespace LateralTheory.E.LeafExcRingPf2
theorem _root_.solution (hE : LeafExc) (hC1 : LeafCov1) (hC2 : LeafCov2) : LeafExcRing :=
  LeafExcRing_of hE hC1 hC2 leafPb
end LateralTheory.E.LeafExcRingPf2
