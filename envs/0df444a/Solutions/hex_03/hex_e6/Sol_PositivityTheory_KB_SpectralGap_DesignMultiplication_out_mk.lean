-- Prove2me | solution 1 for PositivityTheory.KB.SpectralGap.DesignMultiplication.out_mk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:04:21.803627+00:00
-- url     : https://prove2.me/submissions/04ed862e-7319-404a-ab2d-4ff37f9deb36

import Mathlib
import Definitions.hex_30.hex_2c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ArithmeticGapBounds_AEConst
import Definitions.hex_5d.hex_aa.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ArithmeticGapBounds_PDesign

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SpectralGap PositivityTheory.KB.SpectralGap.DesignMultiplication
open Finset
namespace PositivityTheory.KB.SpectralGap.DesignMultiplication
theorem _root_.solution {Γ : Type*} [Group Γ] (N H : Subgroup Γ) [N.Normal] (hNH : N ≤ H) (φ : Γ → ℝ)
    (hφ : ∀ h ∈ H, ∀ k, φ (h * k) = φ k) (k : Γ) : φ ((k : Γ ⧸ N).out) = φ k := by
  obtain ⟨n, hn⟩ := QuotientGroup.mk_out_eq_mul N k
  rw [hn]
  have e : k * (n : Γ) = (k * n * k⁻¹) * k := by group
  rw [e, hφ _ (hNH (Subgroup.Normal.conj_mem ‹_› _ n.2 k))]
end PositivityTheory.KB.SpectralGap.DesignMultiplication
