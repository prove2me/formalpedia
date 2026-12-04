-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.WSq.FC.sameOrbit_sndPt
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-03T13:48:43.445157+00:00
-- url     : https://prove2.me/submissions/ff8afae8-cafd-476e-a70e-5ca4c9db5794

import Mathlib
import Definitions.hex_cb.hex_60.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BasePartFlagPt
import Definitions.hex_1e.hex_16.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentRowsAnalytic
import Definitions.hex_67.hex_79.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentTwistedResolutionSixthStatement
import Definitions.hex_0b.hex_06.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BaseMetricPullbackFamilyStatement
import Definitions.hex_f8.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentTwistedResolutionSeventh
import Theorems.hex_b4.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_FC_DensR_orbit_symm
import Theorems.hex_27.hex_fe.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_FC_Cell_orbit_sndPt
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.WSq.FC
theorem _root_.solution {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] (k₀ : K)
    {z z' : (Σ o : Option K, ι (o.getD k₀)) → ℂ} (h : SameOrbit z z') :
    SameOrbit (sndPt k₀ z) (sndPt k₀ z') := by
  first
  | exact (GlobalTheory.CompanionTheory.Ar.PB.WSq.FC.DensR.orbit_symm (GlobalTheory.CompanionTheory.Ar.PB.WSq.FC.Cell.orbit_sndPt (GlobalTheory.CompanionTheory.Ar.PB.WSq.FC.DensR.orbit_symm h)))
  | (intros; exact (GlobalTheory.CompanionTheory.Ar.PB.WSq.FC.DensR.orbit_symm (GlobalTheory.CompanionTheory.Ar.PB.WSq.FC.Cell.orbit_sndPt (GlobalTheory.CompanionTheory.Ar.PB.WSq.FC.DensR.orbit_symm h))))
  | (apply GlobalTheory.CompanionTheory.Ar.PB.WSq.FC.Cell.orbit_sndPt <;> first | assumption | infer_instance)
