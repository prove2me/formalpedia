-- Prove2me | solution 1 for PositivityTheory.jumpWindows.InverseDerivativeContinuity.chart_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-08T02:14:12.347959+00:00
-- url     : https://prove2.me/submissions/ec753a39-92f6-401c-8ad4-faae05da73b3

import Definitions.hex_67.hex_f9.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_WhittakerVanishingImpliesZero
import Definitions.hex_bf.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspRapidDecaySiegelGL
import Definitions.hex_22.hex_b4.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_InverseDerivativeContinuity

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter BoundedContinuousFunction
open GlobalTheory.CuspGeneric GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.AutomorphicL2Unitary GlobalTheory.UnitaryBC GlobalTheory.DiscSpec GlobalTheory.LFun Formalism.UG Formalism.L2.Host
open PositivityTheory PositivityTheory.jumpWindows PositivityTheory.jumpWindows.InverseDerivativeContinuity
variable {E : Type} [Field E] [NumberField E] {a : ℕ}
variable [IsTotallyComplex E]
namespace PositivityTheory.jumpWindows.InverseDerivativeContinuity
theorem _root_.solution (g : GA E a) {x : Lie E a} (hx : x ∈ invSet E a) :
    ∃ h : GA E a, ∀ f : GA E a → ℂ, chart f g x = f h :=
  have hu : IsUnit (Matrix.of x) := hx
  ⟨g * infGL E a hu.unit, fun f => by rw [chart, dif_pos hu]⟩
end PositivityTheory.jumpWindows.InverseDerivativeContinuity
