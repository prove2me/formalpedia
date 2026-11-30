-- Prove2me | solution 1 for PositivityTheory.KB.SplitAffineSpectral.PrismSpan.prism_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:14:41.611148+00:00
-- url     : https://prove2.me/submissions/262dfd03-99aa-4cf2-a6d7-5f389e5c9cfe

import Mathlib
import Definitions.hex_7a.hex_25.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_AffineSplittingSpan_Transfer
import Definitions.hex_71.hex_d6.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_DcCons
import Definitions.hex_17.hex_dd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_AffineSplittingSpan_SpanPrism
import Theorems.hex_ad.hex_c9.Thm_PositivityTheory_KB_SplitAffineSpectral_PrismSpan_prism_succ
import Theorems.hex_0a.hex_22.Thm_PositivityTheory_KB_SplitAffineSpectral_PrismSpan_mul_cons

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SplitAffineSpectral PositivityTheory.KB.SplitAffineSpectral.PrismSpan
open PositivityTheory.KB.SplitAffineSpectral
variable {Y : Type}
namespace PositivityTheory.KB.SplitAffineSpectral.PrismSpan
theorem _root_.solution {P : Type} [Group P] (φ : P → P) (h : P) : ∀ {n : ℕ} (F : (Fin (n + 1) → P) → ℝ)
    (y : Fin n → P), prism φ F (fun i => h * y i) =
      prism (fun z => h⁻¹ * φ (h * z)) (fun z => F (fun i => h * z i)) y
  | 0, _, _ => rfl
  | n + 1, F, y => by
    rw [prism_succ, prism_succ]
    have ih := solution φ h (n := n) (fun w => F (Fin.cons (h * y 0) w)) (Fin.tail y)
    have et : Fin.tail (fun i => h * y i) = fun i => h * Fin.tail y i := rfl
    rw [et, ih, mul_cons]
    congr 1
    · congr 1; congr 1; funext i; simp
    · congr 1; funext z; rw [mul_cons]
end PositivityTheory.KB.SplitAffineSpectral.PrismSpan
