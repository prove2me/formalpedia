-- Prove2me | Definitions.hex_4f.hex_dd.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsTopPullFS
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsTopPullFS
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T15:32:37.149269+00:00
-- url     : https://prove2.me/theorems/4fdd4734-920f-56c9-b956-a89b44e4aa2b
-- title:
--   Statements Top Pull FS
-- statement:
--   Definitions and structural lemmas for Statements Top Pull FS, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/StatementsTopPullFS.lean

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
def TopPullFS.Statement : Prop :=
  ∀ (D : ℕ) (Ω : Type) [Field Ω] [CharZero Ω] (κ : Type) [Fintype κ] (I : AllFam) (x : Ix κ → Ω)
    (m : ConeMetric ℂ (Ix κ)) (e : Fin (D + 1) → Ix κ),
    I.IsFamily → IsArithVar (ι := GlobalTheory κ) (coordIdeal ℤ x) (D + 1) → IsSmoothMetric m → IsProjFrame x e →
    IsPullFS x e m → top I x m D = (projDeg x e : ℝ) * hhOf I D
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


