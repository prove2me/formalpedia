-- Prove2me | Definitions.hex_0a.hex_2a.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsGrassFibreDegree
-- name    : GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsGrassFibreDegree
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T08:12:49.827822+00:00
-- url     : https://prove2.me/theorems/0a2a2439-34b0-51a7-b71e-e0af8bae523c
-- title:
--   Statements Grass Fibre Degree
-- statement:
--   Definitions and structural lemmas for Statements Grass Fibre Degree, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/StatementsGrassFibreDegree.lean

import Mathlib
import Definitions.hex_e3.hex_da.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_RationalSections_IsRatSectionOn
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
namespace GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2 MvPolynomial
noncomputable section
def GrassFibreDegree.Statement : Prop :=
  ∀ (n p : ℕ), p.Prime →
    vertR (grassIdeal 1 1 n) (fun _ : Fin n => fsMulti (plBlocks 1 1 n)) (C (p : ℤ)) = Real.log p
example : PLift (Nat.Prime 2) × Ideal (MRing (plBlocks 1 1 2)) × HermLine (plBlocks 1 1 2) :=
  ⟨⟨Nat.prime_two⟩, grassIdeal 1 1 2, fsMulti (plBlocks 1 1 2)⟩
end
end GroundTheory.Heights₂.Heights


