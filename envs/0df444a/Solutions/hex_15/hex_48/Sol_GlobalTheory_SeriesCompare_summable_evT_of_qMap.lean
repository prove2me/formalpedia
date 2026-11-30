-- Prove2me | solution 1 for GlobalTheory.SeriesCompare.summable_evT_of_qMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T04:09:27.719718+00:00
-- url     : https://prove2.me/submissions/13f8a3da-e7b7-4807-8395-595cfd3c783f

import Mathlib
import Definitions.hex_8b.hex_67.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_ThetaTowerRecognition
import Definitions.hex_06.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_CubNSucc
import Definitions.hex_b0.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_DegenerationWeilPairingProperties
import Definitions.hex_96.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NormRepGeneratorsAndThetaSeriesTerm
import Definitions.hex_0f.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HomTransport
import Definitions.hex_e3.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SummableVtQT
import Definitions.hex_e8.hex_21.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SummableEvTOfQMap
import Theorems.hex_8b.hex_af.Thm_GlobalTheory_Ex_NumD_Hom_rel_iff
import Theorems.hex_83.hex_99.Thm_GlobalTheory_Ex_NumD_hom_transport
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_8a.hex_47.Thm_ReciprocityTheory_ChartRestriction_G_Chart_rel_iff
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Ex GlobalTheory.IndefiniteRowSideFullHecke.ThetaTowerRecognition
open scoped BigOperators
noncomputable section
open GlobalTheory GlobalTheory.SeriesCompare
variable {C : Type} [NormedField C] {N N' M M' : NumD C} {n : ℕ} (I : NumD.Hom (RingHom.id C) N M)
  (I' : NumD.Hom (RingHom.id C) N' M')
namespace GlobalTheory.SeriesCompare
theorem _root_.solution {m j : ℕ} (hm : Odd m) (p : N.QT (m ^ 2)) (r : N.QT j)
    (h : Summable (M.evT m (qMap I _ p) (qMap I _ r).1.2)) : Summable (N.evT m p r.1.2) := by
  refine ((I.e.toEquiv.summable_iff.2 h).mul_left (((I.lam * I.h r.1.2.b ^ (m ^ 2))⁻¹ : Cˣ) : C)).congr fun χ => ?_
  have := ((NumD.hom_transport C C _ N M I).2.2.2.2 m hm p (qMap I _ p) rfl ((rel_iff I).2 rfl) χ).2 r.1.2 _ ((rel_iff I).2 rfl)
  exact (congrArg _ this).trans (Units.inv_mul_cancel_left _ _)
end GlobalTheory.SeriesCompare
