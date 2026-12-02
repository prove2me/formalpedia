-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.WSq.Sec.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T18:31:34.501442+00:00
-- url     : https://prove2.me/submissions/1c3152b1-ccc4-4b76-b70c-9814208291ef

import Mathlib
import Definitions.hex_6b.hex_af.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsLocSec
import Definitions.hex_7d.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentTwistedMeasureStatement
import Definitions.hex_07.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TwistedChartHolomorphicStatement
import Definitions.hex_2e.hex_84.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TwistedChartHolomorphicAltBis
import Definitions.hex_5e.hex_75.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TwistedChartCoordinatesRegularStatement
import Definitions.hex_48.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TwistedChartContinuousProjectionStatement
import Definitions.hex_14.hex_7c.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TwistedChartLocalCoordinatesStatement
import Definitions.hex_e7.hex_da.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TwistedChartLocalCoordinatesAltBis
import Definitions.hex_ea.hex_88.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentRowsBaseMetric
import Theorems.hex_5f.hex_9e.Thm_GlobalTheory_CompanionTheory_Ar_PB_Inputs_pullback
import Theorems.hex_24.hex_9a.Thm_GlobalTheory_T_flag_adjacent_twisted_measure
import Theorems.hex_57.hex_e4.Thm_GlobalTheory_T_secPot_isPotential
import Theorems.hex_fb.hex_5d.Thm_GlobalTheory_T_twisted_chart_continuous_projection
import Theorems.hex_c0.hex_5f.Thm_GlobalTheory_T_twisted_chart_coordinates_regular
import Theorems.hex_07.hex_1c.Thm_GlobalTheory_T_twisted_chart_holomorphic_alt
import Theorems.hex_ab.hex_fa.Thm_GlobalTheory_T_twisted_chart_local_coordinates
import Theorems.hex_8f.hex_ee.Thm_GlobalTheory_T_twisted_chart_local_coordinates_alt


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
open GlobalTheory.CompanionTheory.Ar.PB.WSq
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.WSq.Sec
namespace GlobalTheory.CompanionTheory.Ar.PB.WSq.Sec
theorem _root_.solution : ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (Φ : Type) [Field Φ] (y : (Σ k, ι k) → Φ) (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N j : ℕ) (M : FlagModel y Ψ N j) (n d : ℕ) (BM : BaseMetric M n) (τ : Ψ) (a b : Fin N) (k₀ : K) (ca cb : Fin N), (b : ℕ) = a + 1 → ((b : ℕ) < j ∨ j ≤ (a : ℕ)) → M.blk (τ, a) = some k₀ → (ca : ℕ) = lastCol N j a → (cb : ℕ) = ca + 1 → IsArithVar (mCoordIdeal y) (d + 2) → ∀ (RW : AnLogRes (mCoordIdeal (M.wCo (τ, a) k₀ ca cb RatFunc.X)) ⊤ (d + 2)) (pr : RW.X → BM.Rb.X) (hc : Continuous pr), IsWAtlas M BM.Rb τ a k₀ ca cb RW pr → ∃ (L' : LocPot RW.X) (v : RW.X → RW.X → ℂ) (Dg : Set RW.X) (cst : ℝ), IsPotential RW.A L' ∧ IsSection RW.A L' v ∧ IsSNC RW.A L' v ![1] ![Dg] ∧ IsSNC RW.A (BM.L.pullback pr hc + L') (fun x y => BM.s (pr x) (pr y) * v x y) (Fin.snoc BM.m 1) (Fin.snoc (fun k => pr ⁻¹' BM.W k) Dg) ∧ (∀ w, logNormSec L' v w ≤ 0) ∧ IsNormFn M τ a k₀ ca cb RW fun x => logNormSec L' v x + cst := by
  intro K _ ι _ Φ _ y Ψ _ _ N j M n d BM τ a b k₀ ca cb hb hj hblk hca hcb _ RW pr hc hW
  choose ψ kb σ i₀ V u hL using
    GlobalTheory.T.flag_adjacent_twisted_measure K ι Φ y Ψ N j M n (d + 2) BM.Rb τ a b k₀ ca cb hb hj hblk hca hcb RW pr hW
  obtain ⟨c, hc0⟩ := GlobalTheory.T.twisted_chart_local_coordinates K ι Φ y Ψ N j M n (d + 2) BM.Rb τ a k₀ ca cb RW pr ψ kb σ i₀ V u hL hblk hW
  refine ⟨GlobalTheory.CompanionTheory.Ar.PB.WSq.Sec.secPot RW (GlobalTheory.CompanionTheory.Ar.PB.WSq.Sec.potA M τ a k₀) V
      (fun x => (hL x).2.1) (fun x => (hL x).2.2.1) c,
    GlobalTheory.CompanionTheory.Ar.PB.WSq.Sec.diagSec ψ i₀ u, GlobalTheory.CompanionTheory.Ar.PB.WSq.Sec.diagSet k₀ RW, c, ?_, ?_, ?_, ?_, hc0, ?_⟩
  · exact GlobalTheory.T.secPot_isPotential K ι Φ y Ψ N j M n (d + 2) BM.Rb τ a k₀ ca cb RW pr ψ kb σ i₀ V u hL c
  · exact GlobalTheory.T.twisted_chart_holomorphic_alt K ι Φ y Ψ N j M n (d + 2) BM.Rb τ a k₀ ca cb RW pr ψ kb σ i₀ V u hL hblk hW c
  · exact GlobalTheory.T.twisted_chart_coordinates_regular K ι Φ y Ψ N j M n (d + 2) BM.Rb τ a k₀ ca cb RW pr ψ kb σ i₀ V u hL c
  · exact GlobalTheory.T.twisted_chart_continuous_projection K ι Φ y Ψ N j M n (d + 2) BM τ a k₀ ca cb RW pr hc ψ kb σ i₀ V u hL hW.1 c
  · exact GlobalTheory.T.twisted_chart_local_coordinates_alt K ι Φ y Ψ N j M n (d + 2) BM.Rb τ a k₀ ca cb RW pr ψ kb σ i₀ V u hL b hb hj hblk hca hcb hW c
end GlobalTheory.CompanionTheory.Ar.PB.WSq.Sec
