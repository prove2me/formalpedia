-- Prove2me | solution 1 for GlobalTheory.SchwartzPettis.wD_coe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:39:16.150852+00:00
-- url     : https://prove2.me/submissions/63e3285d-7ac0-4dfb-a67b-ac50cf76e36d

import Mathlib
import Definitions.hex_83.hex_f1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PhiBoundPartsOfRadicalParametrisation
import Definitions.hex_50.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegral

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open scoped SchwartzMap
open GlobalTheory GlobalTheory.SchwartzPettis
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
namespace GlobalTheory.SchwartzPettis
theorem _root_.solution (k n : ℕ) (f : 𝓢(V, ℂ)) (x : V) : wD k n f (x : OnePoint V) = ‖x‖ ^ k • iteratedFDeriv ℝ n f x := rfl
end GlobalTheory.SchwartzPettis
