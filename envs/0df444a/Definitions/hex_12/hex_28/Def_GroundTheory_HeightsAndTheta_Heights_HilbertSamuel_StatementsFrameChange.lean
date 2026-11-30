-- Prove2me | Definitions.hex_12.hex_28.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsFrameChange
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsFrameChange
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T11:49:26.028074+00:00
-- url     : https://prove2.me/theorems/12281ea1-7317-4f67-b990-cba56a1f0052
-- title:
--   Statements Frame Change
-- statement:
--   Definitions and structural lemmas for Statements Frame Change, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/StatementsFrameChange.lean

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
def FrameChange.Statement : Prop :=
  ∀ (D : ℕ) (Ω : Type) [Field Ω] [CharZero Ω] (κ : Type) [Fintype κ] (d : HSMDatum D Ω κ),
    ∃ (B : Matrix (Ix κ) (Ix κ) ℚ) (d' : HSMDatum D Ω κ) (e : Fin (D + 1) → Ix κ),
      IsInvMat B ∧ d'.x = matAct B d.x ∧ (∀ z, d'.m.ρ (matActC B z) = d.m.ρ z) ∧ IsProjFrame d'.x e ∧
      (fun n => resChi d' n - resChi d n - latLogIndex d.x d'.x n) =o[atTop] pw D
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


