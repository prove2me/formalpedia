-- Prove2me | Definitions.hex_52.hex_75.Def_SourceProof_d88be43c97cac7769a856216
-- name    : SourceProof_d88be43c97cac7769a856216
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T01:07:22.519362+00:00
-- url     : https://prove2.me/theorems/527564b7-9d73-4ad6-a6e5-cd9353a2e4ea
-- title:
--   Source proof: ae eq const of gaussian Real
-- statement:
--   This module preserves the source proof of ae eq const of gaussian Real in the Has Law development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/HasLaw.lean#L20-L23

import Mathlib.Probability.Distributions.Gaussian.Real


@[expose] public section

open MeasureTheory ENNReal WithLp

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

section HasLaw

variable {𝓧} {m𝓧 : MeasurableSpace 𝓧} {X : Ω → 𝓧} {μ : Measure 𝓧} {P : Measure Ω}

section dirac

-- don't upstream this: it's too specific. Delete it here eventually.
namespace HasLaw
theorem _root_.Prove2MeSourceProof.h_d88be43c97cac7769a856216 {X : Ω → ℝ} {μ : ℝ} (hX : HasLaw X (gaussianReal μ 0) P) :
    ∀ᵐ ω ∂P, X ω = μ := by
  rw [gaussianReal_zero_var] at hX
  exact hX.ae_eq_of_dirac
end HasLaw

end dirac

end HasLaw

end ProbabilityTheory


