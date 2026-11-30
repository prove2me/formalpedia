-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.WMan.Exact.lowMat_det
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T09:08:22.547962+00:00
-- url     : https://prove2.me/submissions/09cefd73-5e86-451d-9329-17032bad926b

import Mathlib
import Definitions.hex_35.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsBaseChart
import Definitions.hex_2b.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BlockDiagonalMinorVanishing
import Definitions.hex_93.hex_15.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentChartSecond

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
open GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.WMan
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.WMan GlobalTheory.CompanionTheory.Ar.PB.WMan.Exact
open GlobalTheory.CompanionTheory.Ar.PB.MinorCalc
variable {Ψ : Type} {N j : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.PB.WMan.Exact
theorem _root_.solution (c : LowIdx Ψ N j → ℂ) (τ : Ψ) : (lowMat c τ).det = 1 := by
  rw [Matrix.det_of_lowerTriangular]
  · refine Finset.prod_eq_one fun x _ => ?_
    unfold lowMat
    rw [dif_neg (fun e => lt_irrefl _ e.1), if_pos rfl]
  · intro x y hxy
    have hxy' : x < y := hxy
    unfold lowMat
    rw [dif_neg (fun e => lt_asymm hxy' e.1), if_neg hxy'.ne]
end GlobalTheory.CompanionTheory.Ar.PB.WMan.Exact
