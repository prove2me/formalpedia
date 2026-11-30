-- Prove2me | Definitions.hex_96.hex_a2.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_NoThreeConsecutiveThickPlaces
-- name    : Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_NoThreeConsecutiveThickPlaces
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T09:42:21.648934+00:00
-- url     : https://prove2.me/theorems/96a25575-1141-49ad-bc42-24e6e8496a9d
-- title:
--   No Three Consecutive Thick Places
-- statement:
--   Definitions and structural lemmas for No Three Consecutive Thick Places, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/NoThreeConsecutiveThickPlaces.lean

import Mathlib
import Definitions.hex_b8.hex_0e.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_SecondPropositionEveryLocalisation
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Theorems.hex_e6.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_frob

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.UnusedSlot33
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory Formalism.TwoAdicCyclotomicDecomposition Ideal
open Formalism.MainNotions.UnusedSlot33.SlopeTestRemainingChoices
def InertPart (D : D7) : Prop :=
  ∀ φ₀ : G0, (φ₀ = c0 ∨ φ₀ = sgc0) → ∀ h : HH D,
    (∀ p : ℕ, p.Prime → (span {(p : ℤ)}).ramificationIdxIn (𝓞 D.host.E) = 1 →
      frob D p = gOf D φ₀ h →
      ∀ 𝔭 : Ideal (𝓞 D.host.F), 𝔭.IsPrime → 𝔭.LiesOver (span {(p : ℤ)}) →
        (Inert D 𝔭 ↔ φ₀ = c0 ∧ Odd (addOrderOf h)))
end Formalism.MainNotions.UnusedSlot33
end


