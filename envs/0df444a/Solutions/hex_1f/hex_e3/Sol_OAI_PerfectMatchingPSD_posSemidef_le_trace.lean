-- Prove2me | solution 1 for OAI.PerfectMatchingPSD.posSemidef_le_trace
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-10-18T06:53:04.57423+00:00
-- url     : https://prove2.me/submissions/058972fb-3053-4c68-9e2c-0b181f4d31c5

-- Generated from openai/math@1581d4c lean/OAI/Combinatorics/MatchingPSD/SquareRootDisturbance.lean:L73-L92
-- (upload_full_project.md Phase 4): solution for node OAI.PerfectMatchingPSD.posSemidef_le_trace. The node keeps its source
-- declaration (inside its namespace, so name resolution is unchanged) next to the proof-only
-- helpers it needs; the top-level `theorem solution` has its type (`type_of%`) and is proved by it.
import Mathlib
import Definitions.hex_48.hex_0c.Def_MatchingPSD
import Definitions.hex_52.hex_79.Def_OAI_Combinatorics_MatchingPSD_EdgeProducts
import Definitions.hex_f7.hex_d2.Def_OAI_Combinatorics_MatchingPSD_Pairings
import Definitions.hex_b7.hex_44.Def_OAI_Combinatorics_MatchingPSD_RepresentationDimension
import Definitions.hex_71.hex_99.Def_OAI_Combinatorics_MatchingPSD_ColoringCounts
import Definitions.hex_e0.hex_2f.Def_OAI_Combinatorics_MatchingPSD_TransitionMatrices
import Definitions.hex_75.hex_3e.Def_OAI_Combinatorics_MatchingPSD_TensorBounds
import Definitions.hex_32.hex_98.Def_OAI_Combinatorics_MatchingPSD_TypeProbabilities
import Definitions.hex_49.hex_0f.Def_OAI_Combinatorics_MatchingPSD_TableMoments
import Definitions.hex_b8.hex_9e.Def_OAI_Combinatorics_MatchingPSD_IncidenceKernels
import Definitions.hex_d5.hex_45.Def_OAI_Combinatorics_MatchingPSD_MatchingIncidence
import Definitions.hex_e0.hex_1a.Def_OAI_Combinatorics_MatchingPSD_SpectralContraction
import Definitions.hex_b5.hex_31.Def_OAI_Combinatorics_MatchingPSD_EquivariantCompression
import Definitions.hex_c8.hex_c2.Def_OAI_Combinatorics_MatchingPSD_PolynomialSpaces
import Definitions.hex_a2.hex_cb.Def_OAI_Combinatorics_MatchingPSD_FiberAverages
import Definitions.hex_29.hex_cb.Def_OAI_Combinatorics_MatchingPSD_ScalarSmoothing
import Definitions.hex_8c.hex_c8.Def_OAI_Combinatorics_MatchingPSD_EdgeMonomials
import Definitions.hex_7f.hex_9c.Def_OAI_Combinatorics_MatchingPSD_PartialColorings
import Definitions.hex_a5.hex_b0.Def_OAI_Combinatorics_MatchingPSD_TableCoordinates
import Definitions.hex_cd.hex_61.Def_OAI_Combinatorics_MatchingPSD_TablePolynomials
import Definitions.hex_98.hex_ea.Def_OAI_Combinatorics_MatchingPSD_PermutationSmoothing
import Definitions.hex_db.hex_17.Def_OAI_Combinatorics_MatchingPSD_MatchingFibers
import Definitions.hex_8d.hex_68.Def_OAI_Combinatorics_MatchingPSD_GlobalGeometry
import Definitions.hex_53.hex_ed.Def_OAI_Combinatorics_MatchingPSD_AdmissibleTables
import Definitions.hex_22.hex_6b.Def_OAI_Combinatorics_MatchingPSD_CutGeometry
import Definitions.hex_50.hex_4a.Def_OAI_Combinatorics_MatchingPSD_CellAverages

-- ---- from OAI.Combinatorics.MatchingPSD.SquareRootDisturbance ----
namespace OAI

universe u_1

namespace PerfectMatchingPSD
open Matrix
open scoped MatrixOrder Matrix.Norms.Frobenius
variable {R : Type u_1} [Fintype R] [DecidableEq R]

lemma posSemidef_le_trace {A : Matrix R R ℝ} (hA : A.PosSemidef) :
    A ≤ A.trace • (1 : Matrix R R ℝ) := by
  classical
  have he (i : R) : hA.isHermitian.eigenvalues i ≤ A.trace := by
    rw [hA.isHermitian.trace_eq_sum_eigenvalues]
    exact Finset.single_le_sum (fun j _ => hA.eigenvalues_nonneg j) (Finset.mem_univ i)
  have hd : (A.trace • (1 : Matrix R R ℝ) -
      Matrix.diagonal hA.isHermitian.eigenvalues).PosSemidef := by
    rw [Matrix.smul_one_eq_diagonal, Matrix.diagonal_sub]
    exact Matrix.PosSemidef.diagonal (fun i => sub_nonneg.mpr (he i))
  let U : Matrix R R ℝ := hA.isHermitian.eigenvectorUnitary
  have hu : U * Uᴴ = 1 := Unitary.coe_mul_star_self _
  have hs : A = U * Matrix.diagonal hA.isHermitian.eigenvalues * Uᴴ := by
    simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, U] using hA.isHermitian.spectral_theorem
  have hc := hd.conjTranspose_mul_mul_same Uᴴ
  have hc' : (A.trace • (1 : Matrix R R ℝ) -
      U * Matrix.diagonal hA.isHermitian.eigenvalues * Uᴴ).PosSemidef := by
    simpa only [Matrix.conjTranspose_conjTranspose, mul_sub, sub_mul,
      mul_smul_comm, smul_mul_assoc, mul_one, hu] using hc
  rwa [← hs] at hc'

end PerfectMatchingPSD

end OAI

-- ---- platform node ----
open OAI OAI.PerfectMatchingPSD
open Matrix
open scoped MatrixOrder Matrix.Norms.Frobenius


theorem solution : type_of% @_root_.OAI.PerfectMatchingPSD.posSemidef_le_trace := @_root_.OAI.PerfectMatchingPSD.posSemidef_le_trace
