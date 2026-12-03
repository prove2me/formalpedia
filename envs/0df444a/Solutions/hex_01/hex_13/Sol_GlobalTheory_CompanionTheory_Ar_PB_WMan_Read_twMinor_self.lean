-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.WMan.Read.twMinor_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T04:04:25.095564+00:00
-- url     : https://prove2.me/submissions/2e703316-6521-4074-9310-62618f657448

import Mathlib
import Definitions.hex_35.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsBaseChart
import Definitions.hex_32.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagModelBaseProjectionPoints
import Definitions.hex_ee.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsBlockDiagMapGenBlock
import Definitions.hex_d2.hex_62.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentChartSecondStatement
import Definitions.hex_4a.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentChartThirdStatement
import Definitions.hex_9e.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentChartFourth
import Theorems.hex_4e.hex_99.Thm_GlobalTheory_CompanionTheory_Ar_PB_WMan_Read_minor_self_of_lowerUni
import Theorems.hex_4c.hex_4b.Thm_GlobalTheory_CompanionTheory_Ar_PB_WMan_Read_twMinor_eq
import Theorems.hex_a3.hex_99.Thm_GlobalTheory_CompanionTheory_Ar_PB_IsBlockDiag_mul
import Theorems.hex_c5.hex_cb.Thm_GlobalTheory_CompanionTheory_Ar_PB_IsFormQuot_mul
import Theorems.hex_fc.hex_bf.Thm_GlobalTheory_CompanionTheory_Ar_SecNorm_mul
import Theorems.hex_3a.hex_32.Thm_GroundTheory_Arith_Toric_LowerBound_mul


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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.WMan GlobalTheory.CompanionTheory.Ar.PB.WMan.Read
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Φ : Type} [Field Φ] {y : (Σ k, ι k) → Φ}
  {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N j : ℕ} (M : FlagModel y Ψ N j)
namespace GlobalTheory.CompanionTheory.Ar.PB.WMan.Read
theorem _root_.solution {F : FrameData ι Ψ N M.Ω M.blk} (hF : M.IsFrame F) {zb : (Σ k, baseIdx ι M.blk k) → ℂ}
    (hzb : zb ∈ mcPts (mCoordIdeal M.x)) (hG : M.GoodAt F (mCoordIdeal zb)) {p : Ψ × Fin N} {k : K}
    (hp : M.blk p = some k) {z : (Σ k, ι k) → ℂ} {g X : Matrix (Fin N) (Fin N) ℂ} (hg : IsBlockDiag j g)
    (hd : g.det ≠ 0) (hX : IsLowerUni X) (hXd : IsBlockDiag j X)
    (hz : ∀ m : ι k, z ⟨k, m⟩ = ∑ I, valAt M.x (F.u ⟨k, m⟩ I) zb * minorIJ (g * X) I (stepCols N j p.2)) :
    twMinor M F zb p.2 k g⁻¹ z (stepCols N j p.2) = 1 := by
  rw [twMinor_eq M hF hzb hG hp (hg.mul hXd) hz, Matrix.nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.2 hd),
    minor_self_of_lowerUni hX]
end GlobalTheory.CompanionTheory.Ar.PB.WMan.Read
