-- Prove2me | Definitions.hex_3c.hex_b7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_AffineSplittingSpan_AevalSlice
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_AffineSplittingSpan_AevalSlice
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T16:17:06.272035+00:00
-- url     : https://prove2.me/theorems/3cb7dac5-4e7d-52a7-99fd-766ebc730593
-- title:
--   Aeval Slice
-- statement:
--   Definitions and structural lemmas for Aeval Slice, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/AffineSplittingSpan/AevalSlice.lean

import Definitions.hex_2c.hex_84.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_AffineSplittingSpan_RowExact
import Definitions.hex_4f.hex_06.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_AffineSplittingSpan_CoreSteps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PositivityTheory.KB.SplitAffineSpectral.PolynomialPseudoInverse
open NormTraceLemmas
variable {P Q : Type} [Group P] [Group Q]
def pinvT (pr : P →* Q) (a b : ℕ) : Submodule ℝ (Bi P Q a b) where
  carrier := {F | PInv pr F}
  add_mem' := fun {F G} hF hG g x y => by
    change F _ _ + G _ _ = F x y + G x y
    rw [hF g x y, hG g x y]
  zero_mem' := fun _ _ _ => rfl
  smul_mem' := fun c F hF g x y => by
    change c • F _ _ = c • F x y
    rw [hF g x y]
end PositivityTheory.KB.SplitAffineSpectral.PolynomialPseudoInverse
namespace PositivityTheory.KB.SplitAffineSpectral.NormTraceLemmas
open PolynomialPseudoInverse
variable {P Q : Type} [Group P] [Group Q]
end PositivityTheory.KB.SplitAffineSpectral.NormTraceLemmas
end


