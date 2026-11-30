-- Prove2me | solution 1 for LateralTheory.E.LeafExcRingPf.LeafExcRing_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T20:34:13.874739+00:00
-- url     : https://prove2.me/submissions/63feb77f-e83c-4d5b-83ed-72d272a9ad2a

import Definitions.hex_91.hex_4f.Def_Development_EtaleCohomology_EtaleSheaves_LeafChartRing
import Definitions.hex_f3.hex_9d.Def_Development_EtaleCohomology_EtaleSheaves_LeafExcRingPf
import Theorems.hex_76.hex_01.Thm_LateralTheory_E_LeafExcRingPf_preim_eq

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
open LateralTheory LateralTheory.E LateralTheory.E.LeafExcRingPf
open LateralTheory.E.t_E6Cut
namespace LateralTheory.E.LeafExcRingPf
theorem _root_.solution (hE : LeafExc) (hC1 : LeafCov1) (hC2 : LeafCov2) (hP : LeafPb) : LeafExcRing := by
  intro hA1 R _ F c B W _ _ α I hα hQ U U' hU hU'
  obtain rfl := preim_eq α I U U' hU hU'
  refine (hE hA1 R F c (sch.map U.ι) (sch.map (Spec.map (CommRingCat.ofHom α))) ?_ ?_).trans (hP R F c _ U)
  · intro p T y
    exact hC1 α I hα hQ U hU T y
  · intro p T a b h
    exact hC2 α I hα hQ U hU T a b h
end LateralTheory.E.LeafExcRingPf
