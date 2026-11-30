-- Prove2me | Definitions.hex_17.hex_dd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_AffineSplittingSpan_SpanPrism
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_AffineSplittingSpan_SpanPrism
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T15:44:08.789442+00:00
-- url     : https://prove2.me/theorems/17dd815a-dc03-5988-bfaa-76719899b6c4
-- title:
--   Span Prism
-- statement:
--   Definitions and structural lemmas for Span Prism, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/AffineSplittingSpan/SpanPrism.lean

import Mathlib
import Definitions.hex_7a.hex_25.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_AffineSplittingSpan_Transfer
import Definitions.hex_71.hex_d6.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_DcCons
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
variable {Y : Type}
def prism (φ : Y → Y) : {n : ℕ} → ((Fin (n + 1) → Y) → ℝ) → (Fin n → Y) → ℝ
  | 0, _ => fun _ => 0
  | n + 1, F => fun y => F (Fin.cons (y 0) (fun i => φ (y i))) -
      prism φ (n := n) (fun w => F (Fin.cons (y 0) w)) (Fin.tail y)
end PositivityTheory.KB.SplitAffineSpectral.PrismSpan
end


