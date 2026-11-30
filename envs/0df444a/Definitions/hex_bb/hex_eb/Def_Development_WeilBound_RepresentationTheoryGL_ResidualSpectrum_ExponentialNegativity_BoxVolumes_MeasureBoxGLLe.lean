-- Prove2me | Definitions.hex_bb.hex_eb.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_BoxVolumes_MeasureBoxGLLe
-- name    : Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_BoxVolumes_MeasureBoxGLLe
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T08:58:25.757138+00:00
-- url     : https://prove2.me/theorems/bbeba11c-91f8-5195-b6dc-6ee65e61bcc5
-- title:
--   Measure Box GLLe
-- statement:
--   Definitions and structural lemmas for Measure Box GLLe, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/ExponentialNegativity/BoxVolumes/MeasureBoxGLLe.lean

import Mathlib
import Definitions.hex_4e.hex_f2.Def_GroundTheory_AutomorphicForms_ReductionLocalVolumeGL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Measure Set Matrix
open scoped NNReal ENNReal
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction
noncomputable section
namespace PositivityTheory.Rg.Rs.boxvol
variable {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
def pairSum (m : ℕ) (x : Fin (m + 1) → ℝ) : ℝ :=
  ∑ p : StrictUpperIndex (Fin (m + 1)), (x p.1.1 - x p.1.2)
def boxGL (ω : Set (GL (Fin (m + 1)) 𝕜)) (B : ℝ) (x : Fin (m + 1) → ℝ) : Set (GL (Fin (m + 1)) 𝕜) :=
  {g | ∃ b ∈ ω, ∃ y : Fin (m + 1) → ℝ, (∀ i, |y i| ≤ B) ∧ ∃ k : unitaryGroup (Fin (m + 1)) 𝕜,
    g = b * (diagPosOf ⟨fun i => Real.exp (x i + y i), fun _ => Real.exp_pos _⟩ : GL (Fin (m + 1)) 𝕜) *
      Unitary.toUnits k}
end PositivityTheory.Rg.Rs.boxvol
end


