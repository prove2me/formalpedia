-- Prove2me | Definitions.hex_be.hex_52.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsExtShell
-- name    : GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsExtShell
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T11:41:07.043128+00:00
-- url     : https://prove2.me/theorems/be5255de-8653-563f-8b41-3980985d5275
-- title:
--   Statements Ext Shell
-- statement:
--   Definitions and structural lemmas for Statements Ext Shell, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EffectiveHilbertSamuel/StatementsExtShell.lean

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
def ExtShell.Statement : Prop :=
  ∀ (D : ℕ) (X : EmbDatum D) (Z : ZeroDatum X) (m : ℕ), 1 ≤ D →
    ∀ (g : X.U → ℂ) (W : Set X.U) (gt : Fin X.A.n → X.U → ℂ), IsOpen W → Z.S ⊆ W →
      (∀ k, ContinuousOn (gt k ∘ (X.A.chart k).symm)
        ((X.A.chart k).target ∩ (X.A.chart k).symm ⁻¹' W)) →
      (∀ k l, ∀ x ∈ (X.A.chart k).source ∩ (X.A.chart l).source ∩ W,
        gt k x = jac X.A k l x * X.L₂.g k l x * X.L.g k l x ^ (D + m) * gt l x) →
      (∀ x ∈ Z.S, gt (chartIdx X.A x) x = g x * sJac X.A Z.s (chartIdx X.A x) x) →
      Tendsto (fun ε : ℝ => chartIntegral X.A (fun k y => ENNReal.ofReal (2 ^ D * ‖gt k y‖ ^ 2 *
          Real.exp (-X.wt (D + m) k y) * (extEv Z k y ^ D)⁻¹ * extShell ε (extEv Z k y))))
        (𝓝[>] 0)
        (𝓝 (ENNReal.ofReal (Real.log 2 / 2 * cD D * rSq Z.c ^ D * sNormSq X.A Z.S (X.wt m) g)))
end
end GroundTheory.Heights₂.Heights.EffectiveHS


