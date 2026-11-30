-- Prove2me | Definitions.hex_bd.hex_5f.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsExtCompact
-- name    : GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsExtCompact
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T11:25:00.156995+00:00
-- url     : https://prove2.me/theorems/bd5f0494-4ed5-4e92-a14e-58a47a59b240
-- title:
--   Statements Ext Compact
-- statement:
--   Definitions and structural lemmas for Statements Ext Compact, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EffectiveHilbertSamuel/StatementsExtCompact.lean

import Mathlib
import Definitions.hex_ba.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_Statements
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
open scoped ENNReal
noncomputable section
def TopSecCompact.Statement : Prop :=
  ∀ (D : ℕ) (X : EmbDatum D) (m : ℕ) (F : ℕ → Fin X.A.n → X.U → ℂ) (C : ℝ),
    (∀ n, F n ∈ topSections X.A X.L₂ X.L m) →
    (∀ n, topNormSq X.A (X.wt m) (F n) ≤ ENNReal.ofReal C) →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ G ∈ topSections X.A X.L₂ X.L m,
      ∀ k x, Tendsto (fun n => F (φ n) k x) atTop (𝓝 (G k x))
end
end GroundTheory.Heights₂.Heights.EffectiveHS


