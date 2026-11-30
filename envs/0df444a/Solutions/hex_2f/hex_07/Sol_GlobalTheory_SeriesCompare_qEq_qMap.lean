-- Prove2me | solution 1 for GlobalTheory.SeriesCompare.qEq_qMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T04:20:37.306492+00:00
-- url     : https://prove2.me/submissions/41f0fd33-c685-43aa-a29b-2ebabf7653ef

import Mathlib
import Definitions.hex_8b.hex_67.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_ThetaTowerRecognition
import Definitions.hex_06.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_CubNSucc
import Definitions.hex_b0.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_DegenerationWeilPairingProperties
import Definitions.hex_96.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NormRepGeneratorsAndThetaSeriesTerm
import Definitions.hex_0f.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HomTransport
import Definitions.hex_e3.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SummableVtQT
import Definitions.hex_e8.hex_21.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SummableEvTOfQMap
import Theorems.hex_e3.hex_c8.Thm_GlobalTheory_SeriesCompare_qMap_qTriv
import Theorems.hex_57.hex_bb.Thm_GlobalTheory_Ex_NumD_qEq_iff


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
variable {O : Type} [CommRing O] {N N' : NumD O} (I : NumD.Hom (RingHom.id O) N N')
namespace GlobalTheory.SeriesCompare
theorem _root_.solution {k : ℕ} (hi : Function.Injective (qMap I k)) {p q : N.QT k} :
    N'.QEq (qMap I k p) (qMap I k q) ↔ N.QEq p q := by
  rw [NumD.qEq_iff, NumD.qEq_iff, ← I.e.exists_congr_right]
  exact exists_congr fun z => by rw [← hi.eq_iff, map_mul, qMap_qTriv]; rfl
end GlobalTheory.SeriesCompare
