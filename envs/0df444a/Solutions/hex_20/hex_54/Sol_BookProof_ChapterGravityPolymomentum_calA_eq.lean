-- Prove2me | solution 1 for BookProof.ChapterGravityPolymomentum.calA_eq
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-09T14:25:40.127356+00:00
-- url     : https://prove2.me/submissions/bd599f42-b520-410a-b44f-413c2f019098

-- Generated from ChapterGravityPolymomentum.lean — solution of BookProof.ChapterGravityPolymomentum.calA_eq
import Mathlib
import Definitions.hex_78.hex_a9.Def_ChapterGravityPolymomentum
import Theorems.hex_5c.hex_c3.Thm_BookProof_ChapterGravityPolymomentum_metric_transpose
import Theorems.hex_e6.hex_89.Thm_BookProof_ChapterGravityPolymomentum_proj_sub
import Theorems.hex_49.hex_72.Thm_BookProof_ChapterGravityPolymomentum_proj_transpose
import Theorems.hex_b5.hex_28.Thm_BookProof_ChapterGravityPolymomentum_vecMulVec_self_transpose
import Theorems.hex_6d.hex_79.Thm_BookProof_ChapterGravityPolymomentum_proj_polyMom
import Definitions.hex_0b.hex_35.Def_ChapterElectroweakFieldStrength
import Definitions.hex_2d.hex_94.Def_ChapterGravityProjector
open BookProof.ChapterGravityPolymomentum




open Matrix
open scoped BigOperators
open BookProof.ChapterGravityProjector
open BookProof.ChapterElectroweakFieldStrength

variable {e T : ℝ} {S Tc : Matrix (Fin 4) (Fin 4) ℝ} {u v : Fin 4 → ℝ}

set_option maxHeartbeats 1000000 in
theorem solution (hv : minkSq v = -1) (hS : IsSpatial v S) (hTc : IsSpatial v Tc)
    (hSsymm : Sᵀ = S) (hTcanti : Tcᵀ = -Tc) :
    calA v (polyMom e T S Tc u v) = (-2 * e) • Tc := by

  have hp := proj_polyMom (e := e) (T := T) (u := u) hv hS hTc
  have hAt : (proj v (polyMom e T S Tc u v))ᵀ
      = e • (S - ((4 / 3) * T) • (metric + vecMulVec v v) + Tc) := by
    rw [hp]
    simp only [Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_add, hSsymm,
      metric_transpose, vecMulVec_self_transpose, hTcanti]
    module
  rw [calA, proj_sub, proj_transpose, hAt, hp]
  module
