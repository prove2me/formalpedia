-- Prove2me | solution 1 for GlobalTheory.IsoTriv.GaugeBiadd.constantCoeff_germEvalPair_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T18:28:51.775442+00:00
-- url     : https://prove2.me/submissions/b47f4283-dbe0-4c24-a1d3-825538f30ac1

import Mathlib
import Definitions.hex_18.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MvIsIntMapMap
import Definitions.hex_05.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CanonGaugeBiadditiveOfLogSumActionLinear
import Theorems.hex_5b.hex_97.Thm_GlobalTheory_IsoTriv_GaugeBiadd_hs_famPt
import Theorems.hex_25.hex_58.Thm_GlobalTheory_IsoTriv_GaugeBiadd_constantCoeff_vecCons_pair_eq_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IsoTriv GlobalTheory.IsoTriv.GaugeBiadd
open MvPowerSeries
open ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.LawLog
open ReciprocityTheory.ChartRestriction.G.TB (dAct)
variable {C : Type} [Field C] {d : ℕ} {σ : Type}
namespace GlobalTheory.IsoTriv.GaugeBiadd
theorem _root_.solution {n : ℕ} {x y : Pt C n d} (hx : ∀ i, constantCoeff (x i) = 0)
    (hy : ∀ i, constantCoeff (y i) = 0) {f : PS C 2 d} (hf : constantCoeff f = 0) :
    constantCoeff (ev ![x, y] f) = 0 :=
  constantCoeff_subst_eq_zero (hs_famPt (constantCoeff_vecCons_pair_eq_zero hx hy)) (fun q => constantCoeff_vecCons_pair_eq_zero hx hy q.1 q.2) hf
end GlobalTheory.IsoTriv.GaugeBiadd
