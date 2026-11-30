-- Prove2me | Definitions.hex_be.hex_0f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsMetricToFS
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsMetricToFS
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T11:51:52.72172+00:00
-- url     : https://prove2.me/theorems/be0f8ff3-5dd8-53a4-a0af-b2d353d2448b
-- title:
--   Statements Metric To FS
-- statement:
--   Definitions and structural lemmas for Statements Metric To FS, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/StatementsMetricToFS.lean

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.GeometryOfNumbersTheory Filter Asymptotics
noncomputable section
def MetricToFS.Statement : Prop :=
  ∀ (D : ℕ) (Ω : Type) [Field Ω] [CharZero Ω] (κ : Type) [Fintype κ] (I : AllFam) (d : HSMDatum D Ω κ)
    (e : Fin (D + 1) → Ix κ),
    I.IsFamily → IsProjFrame d.x e →
    ∃ d₀ : HSMDatum D Ω κ, d₀.x = d.x ∧ IsPullFS d.x e d₀.m ∧
      (fun n => hsDefect D (resChi d₀) (top I d.x d₀.m D) n - hsDefect D (resChi d) (top I d.x d.m D) n)
        =o[atTop] pw D
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


