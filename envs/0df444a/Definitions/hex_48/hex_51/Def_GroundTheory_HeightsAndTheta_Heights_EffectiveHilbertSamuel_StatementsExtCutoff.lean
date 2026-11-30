-- Prove2me | Definitions.hex_48.hex_51.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsExtCutoff
-- name    : GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsExtCutoff
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T11:41:01.895692+00:00
-- url     : https://prove2.me/theorems/4851760d-747d-57b6-8494-df0037b952c3
-- title:
--   Statements Ext Cutoff
-- statement:
--   Definitions and structural lemmas for Statements Ext Cutoff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EffectiveHilbertSamuel/StatementsExtCutoff.lean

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
def ExtCutoff.Statement : Prop :=
  ∀ (D : ℕ) (X : EmbDatum D) (Z : ZeroDatum X) (j : ℕ), 1 ≤ D → 2 ≤ j →
    ∀ (g : X.U → ℂ) (θ : ℝ), 0 < θ → ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∃ (F₀ : Fin X.A.n → X.U → ℂ) (G : Fin X.A.n → X.U → ℝ),
        (∀ k, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (F₀ k ∘ (X.A.chart k).symm)
          (X.A.chart k).target) ∧
        (∀ k l, ∀ x ∈ (X.A.chart k).source ∩ (X.A.chart l).source,
          F₀ k x = jac X.A k l x * X.L₂.g k l x * X.L.g k l x ^ (D + j) * F₀ l x) ∧
        (∀ k, ∀ x ∉ (X.A.chart k).source, F₀ k x = 0) ∧
        (∀ x ∈ Z.S, res X.A Z.s F₀ x = g x) ∧
        topNormSq X.A (X.wt (D + j)) F₀ ≤ ENNReal.ofReal θ ∧
        (∀ k, ContinuousOn (G k ∘ (X.A.chart k).symm) (X.A.chart k).target) ∧
        (∀ k y, 0 ≤ G k y) ∧
        (∀ k, ∀ y ∈ (X.A.chart k).target, ∀ ξ : Fin D → ℂ,
          ‖dbarPair (F₀ k ∘ (X.A.chart k).symm) y ξ‖ ^ 2 ≤
            9 * extShell ε (extEv Z k ((X.A.chart k).symm y)) * G k ((X.A.chart k).symm y) *
              ‖dbarPair (fun z => (extEv Z k ((X.A.chart k).symm z) : ℂ)) y ξ‖ ^ 2 / ε ^ 4) ∧
        72 * chartIntegral X.A (fun k y => ENNReal.ofReal (2 ^ D * G k y *
            Real.exp (-X.wt (D + j) k y) * (extEv Z k y ^ D)⁻¹ * extShell ε (extEv Z k y))) ≤
          ENNReal.ofReal (36 * Real.log 2 * cD D * rSq Z.c ^ D * sNormSq X.A Z.S (X.wt j) g + θ)
end
end GroundTheory.Heights₂.Heights.EffectiveHS


