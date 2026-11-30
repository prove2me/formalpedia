-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_monomial_mem_relSecM_272362b0a152
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T13:25:35.362448+00:00
-- url     : https://prove2.me/submissions/b9f8f6e3-c6f1-4351-9c36-7d2f4cec084b

import Mathlib
import Definitions.hex_a9.hex_0f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsRelLatticeFinite
import Definitions.hex_6a.hex_29.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsRelSecM

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
variable {K : Type*} [Fintype K] {ι : K → Type*} [∀ k, Fintype (ι k)] {Ω : Type*} [Field Ω]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
theorem _root_.solution (R : Subalgebra ℤ Ω) (y : (Σ k, ι k) → Ω) {b : K → ℕ} (μ : (Σ k, ι k) → ℕ)
    (hμ : ∀ k, ∑ i, μ ⟨k, i⟩ = b k) : ∏ p, y p ^ μ p ∈ relSecM R y b :=
  Submodule.subset_span ⟨μ, hμ, rfl⟩
end GroundTheory.Heights₂.Heights.HilbertSamuel
