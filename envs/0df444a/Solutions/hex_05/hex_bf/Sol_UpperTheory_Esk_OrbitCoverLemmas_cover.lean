-- Prove2me | solution 1 for UpperTheory.Esk.OrbitCoverLemmas.cover
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T00:14:48.095266+00:00
-- url     : https://prove2.me/submissions/577c7901-dfef-460e-a5b6-7ae507123eb0

import Mathlib
import Definitions.hex_b5.hex_8d.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ComplexMinusRealLineMeasureCoordinates
import Definitions.hex_4f.hex_7c.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsMoreBis
import Definitions.hex_75.hex_d8.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_OrbitCoverProof
import Theorems.hex_61.hex_d5.Thm_UpperTheory_Reformulated_B_Qf46_cover


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal NNReal
open UpperTheory UpperTheory.Esk UpperTheory.Esk.OrbitCoverLemmas
variable {G Y : Type} [Group G] [Countable G] [MeasurableSpace Y] [MulAction G Y]
namespace UpperTheory.Esk.OrbitCoverLemmas
theorem _root_.solution (μ : Measure Y) (hP : Pres G μ) (b : Y → ℝ) (hb : IsCut G b) (S : Set Y)
    (hS : MeasurableSet S) (hc : ∀ y : Y, ∃ g : G, g • y ∈ S) :
    ∫⁻ y, ENNReal.ofReal (b y) ∂μ ≤ μ S :=
  _root_.UpperTheory.Reformulated.B.Qf46.cover μ hP b hb S hS hc
end UpperTheory.Esk.OrbitCoverLemmas
