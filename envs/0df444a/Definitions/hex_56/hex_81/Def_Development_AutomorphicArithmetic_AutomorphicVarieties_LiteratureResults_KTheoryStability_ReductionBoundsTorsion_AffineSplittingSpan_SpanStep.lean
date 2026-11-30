-- Prove2me | Definitions.hex_56.hex_81.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_AffineSplittingSpan_SpanStep
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_AffineSplittingSpan_SpanStep
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T16:26:25.718128+00:00
-- url     : https://prove2.me/theorems/5681f348-fa7f-5ac9-a8fd-f093719014ed
-- title:
--   Span Step
-- statement:
--   Definitions and structural lemmas for Span Step, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/AffineSplittingSpan/SpanStep.lean

import Definitions.hex_e2.hex_3e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_AffineSplittingSpan_SpanInj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PositivityTheory.KB.SplitAffineSpectral.PrismSpan
open PositivityTheory.KB.SplitAffineSpectral
def SpanFor (A : Type) [Group A] : Prop :=
  ∀ (q : ℕ) (c : (Fin (q + 2) → A) → ℝ), InvS Set.univ c → dc c = 0 →
    ∃ (k : ℕ) (a : Fin k → ℝ) (α : Fin k → Fin (q + 1) → (Additive A →+ ℝ))
      (e : (Fin (q + 1) → A) → ℝ), InvS Set.univ e ∧ c = (∑ i, a i • cupH (α i)) + dc e
variable {G P : Type} [Group G] [Group P]
variable (W : WData G P)
def WData.lR : Additive P →+ ℝ := (Int.castAddHom ℝ).comp W.ℓ
end PositivityTheory.KB.SplitAffineSpectral.PrismSpan
end


