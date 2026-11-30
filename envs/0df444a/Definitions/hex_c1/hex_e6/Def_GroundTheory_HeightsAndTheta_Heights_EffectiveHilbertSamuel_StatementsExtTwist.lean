-- Prove2me | Definitions.hex_c1.hex_e6.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsExtTwist
-- name    : GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsExtTwist
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T11:41:03.017855+00:00
-- url     : https://prove2.me/theorems/c1e63ae3-2fa7-5405-8e63-4e2dedc244ba
-- title:
--   Statements Ext Twist
-- statement:
--   Definitions and structural lemmas for Statements Ext Twist, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EffectiveHilbertSamuel/StatementsExtTwist.lean

import Mathlib
import Definitions.hex_33.hex_7f.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_ObjectsExtDelta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.EffectiveHS
open MeasureTheory Set Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
  GroundTheory.Heights₂.Heights.HilbertSamuel
open scoped ENNReal ComplexConjugate
noncomputable section
def ExtTwist.Statement : Prop :=
  ∀ (D : ℕ) (X : EmbDatum D) (Z : ZeroDatum X) (j : ℕ), 1 ≤ D → 2 ≤ j →
    ∀ ε δ : ℝ, 0 < ε → 0 < δ →
      (∀ k, X.A.SmoothOn (X.A.chart k).source (fun y => extPsi Z j δ k y + extPhi Z ε k y)) ∧
      (∀ k, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (extPhi Z ε k ∘ (X.A.chart k).symm)
        (X.A.chart k).target) ∧
      (∀ k l, ∀ x ∈ (X.A.chart k).source ∩ (X.A.chart l).source,
        extPsi Z j δ k x = extPsi Z j δ l x + Real.log (‖X.L₂.g k l x * X.L.g k l x ^ (D + j)‖ ^ 2) ∧
          extPhi Z ε k x = extPhi Z ε l x) ∧
      (∀ k, ∀ y ∈ (X.A.chart k).target, ∀ ξ : Fin D → ℂ,
        extTheta ε (extEv Z k ((X.A.chart k).symm y)) * extOmega Z ε k y ξ ≤
          levi ((fun x => extPsi Z j δ k x + extPhi Z ε k x) ∘ (X.A.chart k).symm) y ξ) ∧
      (∀ k, ∀ y ∈ (X.A.chart k).target, ∀ ξ : Fin D → ℂ,
        ‖dbarPair (fun z => (extPhi Z ε k ((X.A.chart k).symm z) : ℂ)) y ξ‖ ^ 2 =
          (curvK (extX ε (extEv Z k ((X.A.chart k).symm y))) /
            curvEta (extX ε (extEv Z k ((X.A.chart k).symm y)))) ^ 2 * extOmega Z ε k y ξ)
end
end GroundTheory.Heights₂.Heights.EffectiveHS


