-- Prove2me | Definitions.hex_c7.hex_c8.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsExtDelta
-- name    : GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsExtDelta
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T11:24:40.928296+00:00
-- url     : https://prove2.me/theorems/c7c8bba9-ff82-5b51-9e44-bd9ffa41f360
-- title:
--   Statements Ext Delta
-- statement:
--   Definitions and structural lemmas for Statements Ext Delta, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EffectiveHilbertSamuel/StatementsExtDelta.lean

import Mathlib
import Definitions.hex_ba.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_Statements
import Definitions.hex_30.hex_4a.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_PCurvature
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
open MeasureTheory Set ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GroundTheory.Heights₂.Heights.HilbertSamuel
open scoped ENNReal
noncomputable section
def extEv {D : ℕ} {X : EmbDatum D} (Z : ZeroDatum X) (k : Fin X.A.n) (y : X.U) : ℝ :=
  (∑ i, ‖Z.s i k y‖ ^ 2) * Real.exp (-fsWeight X.e k y) / rSq Z.c
def extX (ε t : ℝ) : ℝ := 1 + Real.log (1 + ε ^ 2) - Real.log (t + ε ^ 2)
def extDen (ε t : ℝ) : ℝ := (extX ε t + 1) ^ 2 + curvEta (extX ε t)
def extFactor (D : ℕ) (ε δ t : ℝ) : ℝ := ((t + δ ^ 2) ^ D)⁻¹ / extDen ε t
def ExtDelta.Statement : Prop :=
  ∀ (D : ℕ) (X : EmbDatum D) (Z : ZeroDatum X) (j : ℕ), 1 ≤ D → 2 ≤ j →
    ∀ (g : X.U → ℂ) (θ : ℝ), 0 < θ → ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∃ F₀ : Fin X.A.n → X.U → ℂ,
        (∀ k, ContinuousOn (F₀ k ∘ (X.A.chart k).symm) (X.A.chart k).target) ∧
        (∀ k l, ∀ x ∈ (X.A.chart k).source ∩ (X.A.chart l).source,
          F₀ k x = jac X.A k l x * X.L₂.g k l x * X.L.g k l x ^ (D + j) * F₀ l x) ∧
        (∀ k, ∀ x ∉ (X.A.chart k).source, F₀ k x = 0) ∧
        (∀ x ∈ Z.S, res X.A Z.s F₀ x = g x) ∧
        topNormSq X.A (X.wt (D + j)) F₀ ≤ ENNReal.ofReal θ ∧
        ∀ δ : ℝ, 0 < δ → δ ≤ ε → ∃ F ∈ topSections X.A X.L₂ X.L (D + j),
          chartIntegral X.A (fun k y => ENNReal.ofReal (2 ^ D * ‖F₀ k y - F k y‖ ^ 2 *
            Real.exp (-X.wt (D + j) k y) * extFactor D ε δ (extEv Z k y))) ≤
          ENNReal.ofReal (36 * Real.log 2 * cD D * rSq Z.c ^ D * sNormSq X.A Z.S (X.wt j) g + θ)
end
end GroundTheory.Heights₂.Heights.EffectiveHS


