-- Prove2me | Definitions.hex_3a.hex_5b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_AffineSplittingSpan_E2VanishingOtherColumnsOfColKillP
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_AffineSplittingSpan_E2VanishingOtherColumnsOfColKillP
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T16:34:49.590074+00:00
-- url     : https://prove2.me/theorems/3a5b04c8-b680-5d38-a123-d104ae877908
-- title:
--   E2 Vanishing Other Columns Of Col Kill P
-- statement:
--   Definitions and structural lemmas for E2 Vanishing Other Columns Of Col Kill P, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/AffineSplittingSpan/E2VanishingOtherColumnsOfColKillP.lean

import Definitions.hex_13.hex_8c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_AffineSplittingSpan_HhZero
import Theorems.hex_a3.hex_f7.Thm_PositivityTheory_KB_SplitAffineSpectral_NormTraceLemmas_PInv_dv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PositivityTheory.KB.SplitAffineSpectral.NormTraceLemmas
open PrismSpan
variable {P Q : Type} [Group P] [Group Q]
def ColKillP : Prop :=
  ∀ (P Q : Type) [Group P] [Group Q] (pr : P →* Q) (s : Q →* P), (∀ g, pr (s g) = g) →
    ∀ (u : Q), (∀ g, g * u = u * g) → ∀ (q : ℕ) (f : Polynomial ℝ),
    (∀ c : (Fin (q + 2) → P) → ℝ, InvS (pr.ker : Set P) c → dc c = 0 →
      ∃ e : (Fin (q + 1) → P) → ℝ, InvS (pr.ker : Set P) e ∧
        Polynomial.aeval (mapOp (fun y => (s u)⁻¹ * y * s u) (q + 2)) f c = dc e) →
    ∀ {a : ℕ} (x : Bi P Q (a + 1) (q + 2)), PInv pr x → dv x = 0 →
      ∃ E : Bi P Q (a + 1) (q + 1), PInv pr E ∧ Polynomial.aeval (TcL (s u) (a + 1) (q + 2)) f x = dv E
section
variable (pr : P →* Q) (s : Q →* P) (hs : ∀ g, pr (s g) = g) (u : Q) (hu : ∀ g, g * u = u * g)
include hs hu
end
end PositivityTheory.KB.SplitAffineSpectral.NormTraceLemmas
end


