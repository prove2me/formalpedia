-- Prove2me | Definitions.hex_b9.hex_2d.Def_CVQKD_Purification_PhysicalOperators
-- name    : CVQKD_Purification_PhysicalOperators
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:22:06.192484+00:00
-- url     : https://prove2.me/theorems/b92da0a7-0ba3-5383-a77d-63503618d736
-- title:
--   CVQKD definitions for Purification / PhysicalOperators
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Purification.PhysicalOperators` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Specifically, it provides `includePhysicalMatrix`, `includePhysicalMatrix_vec`, `matrixEquiv_vecRankOne`, `physicalCoordinates`, `physicalCoordinates_include` (5 declarations in total).
--
--   Mathematically, these definitions belong to the purification, Haar twirling, and completely positive map constructions layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Purification.PhysicalOperators` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Purification/PhysicalOperators.lean#L10-L38

import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_d2.hex_56.Def_CVQKD_Purification_CutoffAction
import Definitions.hex_fb.hex_93.Def_CVQKD_Purification_EveCutoff
import Definitions.hex_73.hex_fd.Def_CVQKD_Purification_OccupationCutoff
import Definitions.hex_97.hex_09.Def_CVQKD_Purification_PhysicalEmbedding
import Definitions.hex_89.hex_a1.Def_CVQKD_Purification_Vectorization
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors
import Definitions.hex_af.hex_b4.Def_CVQKD_TraceClass_Basic
import Definitions.hex_ec.hex_3e.Def_CVQKD_TraceClass_Finite
import Definitions.hex_02.hex_37.Def_CVQKD_TraceClass_Isometry
import Definitions.hex_48.hex_50.Def_CVQKD_TraceClass_MarginalPositive
import Definitions.hex_4c.hex_3b.Def_CVQKD_TraceClass_MatrixInterface
import Definitions.hex_0c.hex_da.Def_CVQKD_TraceClass_Sandwich

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Classical ComplexConjugate
namespace CVQKD.Purification
open CVQKD.Fock CVQKD.TraceClass CVQKD.Resolution ContinuousLinearMap Matrix

theorem matrixEquiv_vecRankOne {I : Type*} [Fintype I] [DecidableEq I] (C : Matrix I I ℂ) :
    matrixEquiv (vecRankOne C) = rankOneTC (vec C) (vec C) := by
  apply matrixEquiv.symm.injective
  rw [LinearEquiv.symm_apply_apply]
  change vecRankOne C = Matrix.toEuclideanLin.symm (InnerProductSpace.rankOne ℂ (vec C) (vec C)).toLinearMap
  rw [InnerProductSpace.symm_toEuclideanLin_rankOne]
  rfl

def includePhysicalMatrix (n K : ℕ) (A : Matrix (ABIndex n K × ABIndex n K)
    (ABIndex n K × ABIndex n K) ℂ) : TC (PhysicalSpace n) :=
  crossMap (physicalEmbed n K).toContinuousLinearMap (physicalEmbed n K).toContinuousLinearMap
    (matrixEquiv A)

def physicalCoordinates (n K : ℕ) (T : TC (PhysicalSpace n)) :
    Matrix (ABIndex n K × ABIndex n K) (ABIndex n K × ABIndex n K) ℂ :=
  matrixEquiv.symm (crossMap (physicalEmbed n K).toContinuousLinearMap.adjoint
    (physicalEmbed n K).toContinuousLinearMap.adjoint T)

theorem physicalCoordinates_include (n K : ℕ) (A : Matrix (ABIndex n K × ABIndex n K)
    (ABIndex n K × ABIndex n K) ℂ) : physicalCoordinates n K (includePhysicalMatrix n K A) = A := by
  rw [physicalCoordinates, includePhysicalMatrix, crossMap_comp,
    (physicalEmbed n K).adjoint_comp_self, crossMap_one, LinearEquiv.symm_apply_apply]

/-- The finite rank-one matrix is the exact operator on the physical vector. -/
theorem includePhysicalMatrix_vec (n K : ℕ) (C : Matrix (ABIndex n K) (ABIndex n K) ℂ) :
    includePhysicalMatrix n K (vecRankOne C) =
      rankOneTC (physicalEmbed n K (vec C)) (physicalEmbed n K (vec C)) := by
  rw [includePhysicalMatrix, matrixEquiv_vecRankOne, crossMap_rankOne]
  rfl

end CVQKD.Purification


