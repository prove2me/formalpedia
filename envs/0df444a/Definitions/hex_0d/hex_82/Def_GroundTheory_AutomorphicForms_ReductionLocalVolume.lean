-- Prove2me | Definitions.hex_0d.hex_82.Def_GroundTheory_AutomorphicForms_ReductionLocalVolume
-- name    : GroundTheory_AutomorphicForms_ReductionLocalVolume
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T08:51:13.560372+00:00
-- url     : https://prove2.me/theorems/0d82241e-4da9-5cf3-b0c3-5102b40cb474
-- title:
--   Reduction Local Volume
-- statement:
--   Definitions and structural lemmas for Reduction Local Volume, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ReductionLocalVolume.lean

import Mathlib
import Definitions.hex_4e.hex_f2.Def_GroundTheory_AutomorphicForms_ReductionLocalVolumeGL
import Definitions.hex_75.hex_0d.Def_GroundTheory_AutomorphicForms_ReductionSiegel
import Definitions.hex_c1.hex_09.Def_GroundTheory_AutomorphicForms_RestrictedProductMatrix
import Definitions.hex_f5.hex_c5.Def_GroundTheory_GlobalFields_TateThesis_IdeleMeasureNormOne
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
namespace GroundTheory.Automorphic
noncomputable section
namespace Reduction
section Unitary
variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
end Unitary
section Transport
variable {E 𝕜 : Type*} [NormedField E] [RCLike 𝕜] {m : ℕ}
  [MeasurableSpace (GL (Fin (m + 1)) E)] [BorelSpace (GL (Fin (m + 1)) E)]
  [MeasurableSpace (GL (Fin (m + 1)) 𝕜)] [BorelSpace (GL (Fin (m + 1)) 𝕜)]
end Transport
section Place
open GroundTheory.Global
variable {K : Type*} [Field K]
def localSiegel (w : InfinitePlace K) {n : ℕ} (ω : Set (GL (Fin n) w.Completion)) (t c₁ c₂ : ℝ) :
    Set (GL (Fin n) w.Completion) :=
  {g | c₁ ≤ ‖(g : Matrix (Fin n) (Fin n) w.Completion).det‖ ∧
    ‖(g : Matrix (Fin n) (Fin n) w.Completion).det‖ ≤ c₂ ∧
    ∃ b ∈ ω, ∃ (r : Fin n → ℝ) (hr : ∀ i, 0 < r i), (∀ i j : Fin n, (j : ℕ) = i + 1 → t * r j ≤ r i) ∧
      ∃ k ∈ archCompact w,
        g = b * diagUnits n (fun i => posRealToUnits w ⟨r i ^ w.mult, pow_pos (hr i) _⟩) * k}
end Place
end Reduction
end
end GroundTheory.Automorphic


