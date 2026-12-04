-- Prove2me | solution 1 for GlobalTheory.ObjExCompare.Scheme.of_covers
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T23:14:36.805492+00:00
-- url     : https://prove2.me/submissions/6928d9bb-0f09-469e-8985-5456b72a9e0d

import Mathlib
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_9b.hex_3e.Def_Formalism_LocalToGlobal_GlobalTheory_IsResidueClassZero
import Definitions.hex_ce.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ThinScalesIffHostBound
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_FewBadPrimes
import Definitions.hex_f9.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NcardPrimesOverOfStabilizer
import Definitions.hex_da.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_KitExOfHostWeightObj
import Definitions.hex_02.hex_04.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SamePointOfSameScale
import Definitions.hex_3e.hex_08.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsRefill
import Definitions.hex_5f.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ObjOnNarrowOfObjectsExist
import Theorems.hex_3e.hex_5f.Thm_GlobalTheory_ObjExCompare_hyp_of_covers

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ObjExCompare
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.GlobalTheoryTheory NumberField GlobalTheory.EX GlobalTheory.IndefiniteRowSideFullHecke.FewBadPrimes
variable {R : Ranks}
namespace GlobalTheory.ObjExCompare
namespace Scheme
theorem _root_.solution {w w' : Switch} (hw : w.Covers w') {Q : PtProp} (h : Scheme w Q) : Scheme w' Q := by
  obtain ⟨ε0, Ca, h0, he, hCa, h⟩ := h
  refine ⟨ε0, Ca, h0, fun h => he (hw.1 h), hCa, fun eps h1 h2 h3 C8 h4 => ?_⟩
  obtain ⟨Ka, h⟩ := h eps h1 h2 h3 C8 h4
  refine ⟨Ka, fun C5 c6 Cb => ?_⟩
  obtain ⟨K0, hK, h⟩ := h (if w'.four then 4 else C5) c6 Cb
  refine ⟨K0, fun h => hK (hw.2.2.1 h), fun C hC h8 hL => ?_⟩
  obtain ⟨c1, h⟩ := h C hC h8 hL
  refine ⟨c1, fun cD hcD => ?_⟩
  obtain ⟨c2, h⟩ := h cD hcD
  refine ⟨c2, fun ch hch => ?_⟩
  obtain ⟨Cdg, x0, hd, h⟩ := h ch hch
  obtain ⟨x1, hx1⟩ := hyp_of_covers hw eps Cb h1
  refine ⟨Cdg, max x0 x1, fun h => hd (hw.2.1 h), fun s R H q0 bs a b M c hs hx hR hH hW hM hc => ?_⟩
  obtain ⟨off, h⟩ := h s R H q0 bs a b M c hs ((le_max_left _ _).trans hx) hR
    (hx1 C C5 c6 s R H q0 bs hs ((le_max_right _ _).trans hx) hH) hW hM hc
  refine ⟨off, fun u0 hu => ?_⟩
  obtain ⟨p, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := h u0 hu
  exact ⟨p, a1, a2, a3, a4, a5, a6, fun h => a7 (hw.2.2.2.2.2.2.2.2.2.2.1 h), fun h => a8 (hw.2.2.2.2.2.2.2.2.2.2.2 h), a9⟩
end Scheme
end GlobalTheory.ObjExCompare
