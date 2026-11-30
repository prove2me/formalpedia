-- Prove2me | solution 1 for GlobalTheory.SeriesCompare.summable_evT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T14:32:03.938959+00:00
-- url     : https://prove2.me/submissions/3757cfbb-e6f7-427d-a8f3-a019e1113090

import Mathlib
import Definitions.hex_8b.hex_67.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_ThetaTowerRecognition
import Definitions.hex_06.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_CubNSucc
import Definitions.hex_b0.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_DegenerationWeilPairingProperties
import Definitions.hex_96.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NormRepGeneratorsAndThetaSeriesTerm
import Definitions.hex_0f.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HomTransport
import Definitions.hex_e3.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SummableVtQT
import Definitions.hex_e8.hex_21.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SummableEvTOfQMap
import Theorems.hex_2a.hex_50.Thm_GlobalTheory_Ex_summable_vt_QT
import Theorems.hex_89.hex_d0.Thm_ReciprocityTheory_ChartRestriction_G_Semi_Transport_cg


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
variable {C : Type} [NormedField C] [IsUltrametricDist C] [CompleteSpace C] {N : NumD C} {q : QuadraticMap ℤ N.X ℝ}
namespace GlobalTheory.SeriesCompare
theorem _root_.solution (h : N.Int q) {m j : ℕ} (hm : m ≠ 0) (hj : j ≠ 0) (p : N.QT (m ^ 2)) (r : N.QT j) :
    Summable (N.evT m p r.1.2) := by
  obtain ⟨s, hs⟩ := exists_rep (g := (r.1.2 * p.1.2) ^ m) (d := m * j) (by
    rw [map_pow, ← pow_mul, ← mul_assoc, ← sq, map_mul, mul_pow, pow_mul (cg N p.1.2), cg_pow, mul_comm (m ^ 2) j, pow_mul,
      cg_pow, one_pow, one_pow, mul_one])
  have := summable_vt_QT C N q h _ (mul_ne_zero hm hj) s
  rw [hs] at this
  exact this.mul_left _
end GlobalTheory.SeriesCompare
