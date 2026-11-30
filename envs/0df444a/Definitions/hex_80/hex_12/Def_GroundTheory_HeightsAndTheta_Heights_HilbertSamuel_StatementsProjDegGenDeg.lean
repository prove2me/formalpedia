-- Prove2me | Definitions.hex_80.hex_12.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsProjDegGenDeg
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsProjDegGenDeg
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T12:54:09.90131+00:00
-- url     : https://prove2.me/theorems/80120306-8ffe-559c-82ea-38882e09daab
-- title:
--   Statements Proj Deg Gen Deg
-- statement:
--   Definitions and structural lemmas for Statements Proj Deg Gen Deg, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/StatementsProjDegGenDeg.lean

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
def ProjDegGenDeg.Statement : Prop :=
  ∀ (D : ℕ) (Ω : Type) [Field Ω] [CharZero Ω] (κ : Type) [Fintype κ] (x : Ix κ → Ω) (e : Fin (D + 1) → Ix κ),
    IsArithVar (ι := GlobalTheory κ) (coordIdeal ℤ x) (D + 1) → IsProjFrame x e →
    genDeg (ι := GlobalTheory κ) (coordIdeal ℤ x) D 1 = (projDeg x e : ℤ)
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


