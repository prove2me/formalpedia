-- Prove2me | Definitions.hex_dc.hex_bc.Def_CVQKD_Purification_Recovery
-- name    : CVQKD_Purification_Recovery
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:16:23.077154+00:00
-- url     : https://prove2.me/theorems/dcbc3b0f-7c22-5468-b0db-3052aa454783
-- title:
--   CVQKD definitions for Purification / Recovery
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Purification.Recovery` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Canonical-purification recovery for arbitrary positive mixed trace-class extensions. Only the source register is finite dimensional. Specifically, it provides `recoveryChoi`, `recoveryChoi_marginal`, `recoveryChoi_positive`, `recoveryMap`, `recoveryMap_trace`, `recoveryMatrixMap`, `recoveryMatrixMap_cp`, `recoveryMatrixMap_tp`, `recovery_canonical` (9 declarations in total).
--
--   Mathematically, these definitions belong to the purification, Haar twirling, and completely positive map constructions layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Purification.Recovery` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Purification/Recovery.lean#L16-L77

import Definitions.hex_84.hex_07.Def_CVQKD_Purification_SupportInverse
import Definitions.hex_89.hex_a1.Def_CVQKD_Purification_Vectorization
import Definitions.hex_af.hex_b4.Def_CVQKD_TraceClass_Basic
import Definitions.hex_60.hex_d6.Def_CVQKD_TraceClass_Blocks
import Definitions.hex_a4.hex_eb.Def_CVQKD_TraceClass_Choi
import Definitions.hex_3e.hex_4c.Def_CVQKD_TraceClass_LocalAction
import Definitions.hex_48.hex_50.Def_CVQKD_TraceClass_MarginalPositive
import Definitions.hex_4c.hex_3b.Def_CVQKD_TraceClass_MatrixInterface
import Definitions.hex_64.hex_26.Def_CVQKD_TraceClass_PartialTrace
import Definitions.hex_6d.hex_90.Def_CVQKD_TraceClass_Support
import Definitions.hex_9d.hex_c3.Def_CVQKD_TraceClass_Tensor

/-! Canonical-purification recovery for arbitrary positive mixed trace-class
extensions. Only the source register is finite dimensional. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace CVQKD.Purification
open Matrix CVQKD.TraceClass
variable {I F : Type*} [Fintype I] [DecidableEq I]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- The input-first Choi operator, including a normalized fallback on the
complement of the Schmidt support. No state trace or flag weight is divided by. -/
def recoveryChoi (sigma : TC (Blocks I F)) (zeta : TC F) : TC (Blocks I F) :=
  let C := canonicalMatrix (marginal sigma)
  localCross (supportInverse C) (supportInverse C) sigma + tensorTC (1 - spectralSupport C) zeta

def recoveryMatrixMap (sigma : TC (Blocks I F)) (zeta : TC F) : Matrix I I ℂ →ₗ[ℂ] TC F :=
  choiMap (recoveryChoi sigma zeta)

/-- The same channel on the entire concrete source trace-class space. -/
def recoveryMap (sigma : TC (Blocks I F)) (zeta : TC F) :
    TC (EuclideanSpace ℂ I) →ₗ[ℂ] TC F :=
  (recoveryMatrixMap sigma zeta).comp matrixEquiv.symm.toLinearMap

theorem recoveryChoi_positive (sigma : TC (Blocks I F)) (hs : sigma.val.IsPositive)
    (zeta : TC F) (hz : zeta.val.IsPositive) : (recoveryChoi sigma zeta).val.IsPositive := by
  have hr := marginal_positive sigma hs
  have hC : (canonicalMatrix (marginal sigma)).IsHermitian :=
    (CFC.sqrt_nonneg _).posSemidef.isHermitian
  exact (localCross_positive _ sigma hs).add
    (tensorTC_positive _ (complementSupport_positive hC) zeta hz)

theorem recoveryChoi_marginal (sigma : TC (Blocks I F)) (hs : sigma.val.IsPositive)
    (zeta : TC F) (htz : trace zeta = 1) : marginal (recoveryChoi sigma zeta) = 1 := by
  have hr := marginal_positive sigma hs
  obtain ⟨hC, hD, hP, hPpos, hQpos, hPP, hCD, hDC, hPr, hDrD, hCQ⟩ := canonical_support_inverse hr
  simp only [recoveryChoi, map_add, marginal_localCross, marginal_tensorTC]
  rw [hD.eq, hDrD, htz, one_smul]
  abel

theorem recoveryMatrixMap_cp (sigma : TC (Blocks I F)) (hs : sigma.val.IsPositive)
    (zeta : TC F) (hz : zeta.val.IsPositive) : CompletelyPositive (recoveryMatrixMap sigma zeta) :=
  choiMap_completelyPositive _ (recoveryChoi_positive sigma hs zeta hz)

theorem recoveryMatrixMap_tp (sigma : TC (Blocks I F)) (hs : sigma.val.IsPositive)
    (zeta : TC F) (htz : trace zeta = 1) : TracePreserving (recoveryMatrixMap sigma zeta) :=
  choiMap_tracePreserving _ (recoveryChoi_marginal sigma hs zeta htz)

theorem recoveryMap_trace (sigma : TC (Blocks I F)) (hs : sigma.val.IsPositive)
    (zeta : TC F) (htz : trace zeta = 1) (X : TC (EuclideanSpace ℂ I)) :
    trace (recoveryMap sigma zeta X) = trace X := by
  change trace (recoveryMatrixMap sigma zeta (matrixEquiv.symm X)) = _
  rw [recoveryMatrixMap_tp sigma hs zeta htz]
  have h := matrixEquiv_trace (matrixEquiv.symm X)
  rw [LinearEquiv.apply_symm_apply] at h
  exact h.symm

/-- Exact recovery of the entire mixed extension from the literal canonical
purification. Subnormalization and singular/zero marginals require no cases. -/
theorem recovery_canonical (sigma : TC (Blocks I F)) (hs : sigma.val.IsPositive)
    (zeta : TC F) :
    amplification (recoveryMatrixMap sigma zeta)
      (vecRankOne (canonicalMatrix (marginal sigma))) = sigma := by
  have hr := marginal_positive sigma hs
  obtain ⟨hC, hD, hP, hPpos, hQpos, hPP, hCD, hDC, hPr, hDrD, hCQ⟩ := canonical_support_inverse hr
  change amplification (choiMap (recoveryChoi sigma zeta))
    (fun ab cd => canonicalMatrix (marginal sigma) ab.1 ab.2 *
      starRingEnd ℂ (canonicalMatrix (marginal sigma) cd.1 cd.2)) = sigma
  rw [amplification_choi_vector]
  simp only [recoveryChoi, map_add]
  rw [localCross_comp, hCD, extension_support sigma hs _ hP hPr,
    localCross_tensorTC, hCQ, zero_mul, tensorTC_zero, add_zero]

end CVQKD.Purification


