-- Prove2me | solution 1 for GlobalTheory.ddc_congr_of_eventuallyEq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:38:04.536406+00:00
-- url     : https://prove2.me/submissions/099ae960-c335-48f8-88d9-f6aca211aca8

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_e4.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogNormSqHolomorphicPluriharmonic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff Topology
noncomputable section
open GlobalTheory
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : ℕ}
namespace GlobalTheory
theorem _root_.solution {u u' : Pt E g → ℝ} {P : Pt E g} (h : u =ᶠ[𝓝 P] u')
    (v w : Pt E g) : ddc u P v w = ddc u' P v w := by
  have h1 : fderiv ℝ u =ᶠ[𝓝 P] fderiv ℝ u' := h.fderiv
  have hz : ∀ z : Pt E g, (fun Q => fderiv ℝ u Q (Complex.I • z)) =ᶠ[𝓝 P]
      fun Q => fderiv ℝ u' Q (Complex.I • z) := fun z => h1.mono fun Q hQ => by simp only [hQ]
  unfold ddc
  rw [(hz v).fderiv_eq, (hz w).fderiv_eq]
end GlobalTheory
