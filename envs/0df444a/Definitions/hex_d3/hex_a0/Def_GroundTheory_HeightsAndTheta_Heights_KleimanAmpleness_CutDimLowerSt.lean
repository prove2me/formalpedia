-- Prove2me | Definitions.hex_d3.hex_a0.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_CutDimLowerSt
-- name    : GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_CutDimLowerSt
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-25T05:58:29.285211+00:00
-- url     : https://prove2.me/theorems/d3a0dca0-df58-459d-a65d-dae04028ab62
-- title:
--   Cut Dim Lower St
-- statement:
--   Definitions and structural lemmas for Cut Dim Lower St, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/CutDimLowerSt.lean

import Mathlib
import Definitions.hex_2e.hex_17.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_AlgebraMapMemChartRingLine
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial
noncomputable section
universe u w
def CutDimLower.Statement : Prop :=
  ∀ (k : Type u) [Field k] (Ω : Type w) [Field Ω] [Algebra k Ω] (N : ℕ) (x : Fin (N + 1) → Ω)
    (n : ℕ) (pp : Ideal (Poly k N)) (L : LineBundle k x) (s : Ω) (qq : Ideal (Poly k N)),
    IsSubvar x pp (n + 1) → s ∈ L.secs → qq ∈ (pp ⊔ zeroIdeal L.toSubSystem s).minimalPrimes →
    (∃ j, (X j : Poly k N) ∉ qq) → ((n + 1 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (Poly k N ⧸ qq)
end
end GroundTheory.Heights₂.Heights.Kleiman


