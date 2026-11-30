-- Prove2me | Definitions.hex_fa.hex_cc.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_BoxVolumes_MeasureBoxRingEquivLe
-- name    : Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_BoxVolumes_MeasureBoxRingEquivLe
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T09:06:50.675707+00:00
-- url     : https://prove2.me/theorems/facc770c-8ec5-5319-b79b-8fe901e63c5f
-- title:
--   Measure Box Ring Equiv Le
-- statement:
--   Definitions and structural lemmas for Measure Box Ring Equiv Le, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/ExponentialNegativity/BoxVolumes/MeasureBoxRingEquivLe.lean

import Mathlib
import Definitions.hex_0d.hex_82.Def_GroundTheory_AutomorphicForms_ReductionLocalVolume
import Definitions.hex_bb.hex_eb.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_BoxVolumes_MeasureBoxGLLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Measure Set Matrix NumberField
open scoped NNReal ENNReal
open GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.Reduction
noncomputable section
namespace PositivityTheory.Rg.Rs.boxvol
section Transport
variable {E 𝕜 : Type*} [NormedField E] [RCLike 𝕜] {m : ℕ}
  [MeasurableSpace (GL (Fin (m + 1)) E)] [BorelSpace (GL (Fin (m + 1)) E)]
  [MeasurableSpace (GL (Fin (m + 1)) 𝕜)] [BorelSpace (GL (Fin (m + 1)) 𝕜)]
end Transport
variable {K : Type*} [Field K] {m : ℕ}
def boxPlace (w : InfinitePlace K) (ω : Set (GL (Fin (m + 1)) w.Completion)) (B : ℝ) (x : Fin (m + 1) → ℝ) :
    Set (GL (Fin (m + 1)) w.Completion) :=
  {g | ∃ b ∈ ω, ∃ y : Fin (m + 1) → ℝ, (∀ i, |y i| ≤ B) ∧ ∃ k ∈ archCompact w,
    g = b * diagUnits (m + 1) (fun i => posRealToUnits w
      ⟨Real.exp (x i + y i) ^ w.mult, pow_pos (Real.exp_pos _) _⟩) * k}
end PositivityTheory.Rg.Rs.boxvol
end


