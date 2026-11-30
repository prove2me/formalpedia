-- Prove2me | Definitions.hex_54.hex_85.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsResAboveCover
-- name    : GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsResAboveCover
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T10:56:33.858915+00:00
-- url     : https://prove2.me/theorems/548521d7-d88b-5e01-beec-4878536cf37c
-- title:
--   Statements Res Above Cover
-- statement:
--   Definitions and structural lemmas for Statements Res Above Cover, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/StatementsResAboveCover.lean

import Mathlib
import Definitions.hex_20.hex_35.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsDivPushResFibreGerms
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
namespace GroundTheory.Heights₂.Heights.Targets
open MvPolynomial MeasureTheory Topology Filter ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.AnForm.M
def ResAboveCover.Statement : Prop :=
  ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (P J : Ideal (MRing ι)) (n : ℕ)
    (R : AnLogRes P J (n + 1)) (Ψ : (((k : K) → ι k) → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ)),
    IsArithVar P (n + 2) →
    ∀ (y : Fin n → ℂ), ∀ z ∈ mcPts P, Ψ (segre z) = Fin.cons 1 y →
      ∀ V' : R.X → Set R.X, (∀ x ∈ resAbove R Ψ y (segre z), V' x ∈ 𝓝 x) →
        ∃ N ∈ 𝓝 z, ∀ v ∈ mcPts P ∩ N, ∃ x ∈ resAbove R Ψ y (segre z), ∃ y₁ ∈ V' x ∩ R.U x,
          SameOrbit v (R.lift x y₁)
end GroundTheory.Heights₂.Heights.Targets


