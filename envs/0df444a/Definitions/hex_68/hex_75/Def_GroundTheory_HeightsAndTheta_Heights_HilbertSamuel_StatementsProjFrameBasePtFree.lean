-- Prove2me | Definitions.hex_68.hex_75.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsProjFrameBasePtFree
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsProjFrameBasePtFree
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T16:08:02.901504+00:00
-- url     : https://prove2.me/theorems/68757c63-ed62-5249-b2f7-ecd74e8475d6
-- title:
--   Statements Proj Frame Base Pt Free
-- statement:
--   Definitions and structural lemmas for Statements Proj Frame Base Pt Free, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/StatementsProjFrameBasePtFree.lean

import Mathlib
import Definitions.hex_bf.hex_6b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsProjFrameGraph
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.ChartRestriction.G.AI.I4
noncomputable section
def ProjFrameBasePtFree.Statement : Prop :=
  ∀ (D : ℕ) (Ω : Type) [Field Ω] [CharZero Ω] (κ : Type) [Fintype κ] (x : Ix κ → Ω) (e : Fin (D + 1) → Ix κ),
    IsProjFrame x e →
    IsBasePtFree (ι := GlobalTheory κ) (ι₂ := GlobalTheory (Fin (D + 1))) (coordIdeal ℤ x)
      (linForm (ι := GlobalTheory κ) (ι₂ := GlobalTheory (Fin (D + 1))) (projMat e))
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


