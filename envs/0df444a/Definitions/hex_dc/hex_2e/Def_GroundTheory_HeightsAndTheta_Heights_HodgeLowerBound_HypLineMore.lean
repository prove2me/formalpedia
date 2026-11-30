-- Prove2me | Definitions.hex_dc.hex_2e.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_HypLineMore
-- name    : GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_HypLineMore
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T08:36:52.412799+00:00
-- url     : https://prove2.me/theorems/dc2e774f-20e7-4333-affb-9436c647e6df
-- title:
--   Hyp Line More
-- statement:
--   Definitions and structural lemmas for Hyp Line More, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/HypLineMore.lean

import Mathlib
import Definitions.hex_64.hex_ae.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_ValPolyLineX
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo FlagModelAlt
def FlagPolynomialValue.Statement : Prop :=
  ∀ {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
    (y : (Σ k, ι k) → Ω) (z : (Σ k, ι k) → ℂ) {σ κ : Type} (A : κ → MvPolynomial σ Ω)
    (B : κ → MvPolynomial σ ℂ), (∀ j, ValPoly y z (A j) (B j)) →
    ∀ F : MvPolynomial κ ℤ, ValPoly y z (aeval A F) (aeval B F)
namespace FlagPolynomialValue
open Line
end FlagPolynomialValue
end GroundTheory.Heights₂.Heights.LowerBoundFree


