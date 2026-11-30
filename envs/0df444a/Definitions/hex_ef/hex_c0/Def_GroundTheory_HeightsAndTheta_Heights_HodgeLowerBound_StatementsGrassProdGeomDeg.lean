-- Prove2me | Definitions.hex_ef.hex_c0.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsGrassProdGeomDeg
-- name    : GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsGrassProdGeomDeg
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T11:26:07.475692+00:00
-- url     : https://prove2.me/theorems/efc05412-1bd3-5aa4-a7c8-1d405db3212c
-- title:
--   Statements Grass Prod Geom Deg
-- statement:
--   Definitions and structural lemmas for Statements Grass Prod Geom Deg, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/StatementsGrassProdGeomDeg.lean

import Mathlib
import Definitions.hex_03.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsGrassHeight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.LowerBoundFree
open ReciprocityTheory.ChartRestriction.G.Geo
noncomputable section
def grassDeg (j m : ℕ) : ℚ :=
  ((j * m).factorial : ℚ) * ∏ i : Fin j, ((i : ℕ).factorial : ℚ) / ((m + i).factorial : ℚ)
def grassProdDeg (f j m : ℕ) : ℚ :=
  ((f * j * m).factorial : ℚ) / ((j * m).factorial : ℚ) ^ f * grassDeg j m ^ f
def GrassProdGeomDeg.Statement : Prop :=
  ∀ (f j m : ℕ), 1 ≤ f → 1 ≤ j → 1 ≤ m →
    geomDeg (grassIdeal f j m) (GroundTheory.Heights₂.Heights.fsMulti (plBlocks f j m)) (f * j * m) =
      (grassProdDeg f j m : ℝ)
example : 1 ≤ (1 : ℕ) ∧ 1 ≤ (1 : ℕ) ∧ 1 ≤ (1 : ℕ) := ⟨le_rfl, le_rfl, le_rfl⟩
example : grassProdDeg 1 1 1 = 1 := by
  simp [grassProdDeg, grassDeg]
example : grassDeg 2 2 = 2 := by
  simp [grassDeg, Fin.prod_univ_two, Nat.factorial]
  norm_num
example : grassProdDeg 2 1 1 = 2 := by
  simp [grassProdDeg, grassDeg, Nat.factorial]
example (m : ℕ) : grassDeg 1 m = 1 := by
  simp [grassDeg]
  exact mul_inv_cancel₀ (by exact_mod_cast (Nat.factorial_pos m).ne')
end
end GroundTheory.Heights₂.Heights.LowerBoundFree


