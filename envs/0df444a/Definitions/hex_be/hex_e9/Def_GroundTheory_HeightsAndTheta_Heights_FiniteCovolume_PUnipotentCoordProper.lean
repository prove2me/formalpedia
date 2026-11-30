-- Prove2me | Definitions.hex_be.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PUnipotentCoordProper
-- name    : GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PUnipotentCoordProper
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-25T04:19:08.390862+00:00
-- url     : https://prove2.me/theorems/bee9b5b1-39ff-55ed-b7cd-885cf1cfe4c0
-- title:
--   PUnipotent Coord Proper
-- statement:
--   Definitions and structural lemmas for PUnipotent Coord Proper, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/PUnipotentCoordProper.lean

import Mathlib
import Definitions.hex_58.hex_15.Def_GroundTheory_AutomorphicForms_HermitianOrthogonal
import Definitions.hex_c6.hex_ff.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_StUnipotentCoordProper
import Definitions.hex_83.hex_13.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PHermAtPlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace GroundTheory.Heights₂.Heights.FiniteCovolume
open NumberField GroundTheory.Automorphic Module Matrix Topology
noncomputable section
namespace UnipotentCoordProper
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
def unipVec (H : Matrix ι ι ℂ) (X W₀ u e : ι → ℂ) : ι → ℂ :=
  e + (star X ⬝ᵥ (H *ᵥ e)) • u - (star u ⬝ᵥ (H *ᵥ (e - (star X ⬝ᵥ (H *ᵥ e)) • W₀))) • X
def unipMat (H : Matrix ι ι ℂ) (X W₀ u : ι → ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun i j => unipVec H X W₀ u (Pi.single j 1) i
end UnipotentCoordProper
open UnipotentCoordProper
variable {F E : Type*} [Field F] [Field E] [NumberField F] [NumberField E] [Algebra F E]
  [Algebra.IsQuadraticExtension F E] [IsTotallyReal F] [IsTotallyComplex E]
variable {W : Type*} [AddCommGroup W] [Module E W] {ι : Type*} [Fintype ι] [DecidableEq ι]
end
end GroundTheory.Heights₂.Heights.FiniteCovolume


