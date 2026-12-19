-- Prove2me | Definitions.hex_00.hex_f9.Def_CVQKD_Purification_PhysicalRecovery
-- name    : CVQKD_Purification_PhysicalRecovery
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:25:37.229383+00:00
-- url     : https://prove2.me/theorems/00f99a0d-e1d7-51c7-a3a0-cac53b39091a
-- title:
--   CVQKD definitions for Purification / PhysicalRecovery
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Purification.PhysicalRecovery` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Specifically, it provides `inputMarginal_positive`, `inputMarginal_trace`, `physicalRecovery_matrix`, `physicalRecovery_spec` (4 declarations in total).
--
--   Mathematically, these definitions belong to the purification, Haar twirling, and completely positive map constructions layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Purification.PhysicalRecovery` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Purification/PhysicalRecovery.lean#L13-L71

import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_21.hex_ce.Def_CVQKD_Purification_CanonicalMarginals
import Definitions.hex_e6.hex_b8.Def_CVQKD_Purification_CanonicalVector
import Definitions.hex_fb.hex_93.Def_CVQKD_Purification_EveCutoff
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_c8.hex_ce.Def_CVQKD_Purification_FiniteEnsemble
import Definitions.hex_9a.hex_a1.Def_CVQKD_Purification_FlagClassical
import Definitions.hex_c9.hex_36.Def_CVQKD_Purification_Flagged
import Definitions.hex_73.hex_fd.Def_CVQKD_Purification_OccupationCutoff
import Definitions.hex_8a.hex_51.Def_CVQKD_Purification_PhysicalFlag
import Definitions.hex_a9.hex_32.Def_CVQKD_Purification_PhysicalFlagProperties
import Definitions.hex_b9.hex_2d.Def_CVQKD_Purification_PhysicalOperators
import Definitions.hex_eb.hex_5c.Def_CVQKD_Purification_PhysicalRecoveryDefinitions
import Definitions.hex_dc.hex_bc.Def_CVQKD_Purification_Recovery
import Definitions.hex_89.hex_a1.Def_CVQKD_Purification_Vectorization
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors
import Definitions.hex_af.hex_b4.Def_CVQKD_TraceClass_Basic
import Definitions.hex_60.hex_d6.Def_CVQKD_TraceClass_Blocks
import Definitions.hex_a4.hex_eb.Def_CVQKD_TraceClass_Choi
import Definitions.hex_ec.hex_3e.Def_CVQKD_TraceClass_Finite
import Definitions.hex_48.hex_50.Def_CVQKD_TraceClass_MarginalPositive
import Definitions.hex_4c.hex_3b.Def_CVQKD_TraceClass_MatrixInterface
import Definitions.hex_f8.hex_06.Def_CVQKD_TraceClass_OutputAction
import Definitions.hex_64.hex_26.Def_CVQKD_TraceClass_PartialTrace
import Definitions.hex_0c.hex_da.Def_CVQKD_TraceClass_Sandwich
import Mathlib.Analysis.Normed.Module.RCLike.Real

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Classical ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace CVQKD.Purification
open CVQKD.TraceClass CVQKD.Fock CVQKD.Resolution CVQKD.Invariant CVQKD.Operator Matrix
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem inputMarginal_positive (n K : ℕ) (rho : TC (EveSpace (Occupation (ABModes n)) E))
    (hr : rho.val.IsPositive) : (inputMarginal n K rho).PosSemidef :=
  marginal_positive _ (compressEve_positive K rho hr)

theorem inputMarginal_trace (n K : ℕ) (rho : TC (EveSpace (Occupation (ABModes n)) E))
    (hs : sandwich (evePhotonCutoff K) rho.val = rho.val) :
    (inputMarginal n K rho).trace = trace rho := by
  rw [inputMarginal, marginal_trace, compressEve_trace K rho hs]

theorem physicalRecovery_matrix (n K : ℕ)
    (rho : TC (EveSpace (Occupation (ABModes n)) E)) (e0 : E) :
    (physicalRecovery n K rho e0).comp matrixEquiv.toLinearMap =
      flaggedRecovery n K (compressEve K rho) e0 := by
  apply LinearMap.ext
  intro X
  change recoveryMatrixMap (finiteFlagged n K (compressEve K rho))
    (flagFallback (fallbackFlag n K) e0) (matrixEquiv.symm (matrixEquiv X)) = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

/-- The actual physical recovery channel: CP at every finite ancillary size,
TP and classical on every trace-class canonical input, and exact recovery of
the full physical flagged state. No finite-dimensional assumption on E. -/
theorem physicalRecovery_spec (n K : ℕ)
    (rho : TC (EveSpace (Occupation (ABModes n)) E)) (hr : rho.val.IsPositive)
    (hs : sandwich (evePhotonCutoff K) rho.val = rho.val) (e0 : E) (he0 : ‖e0‖ = 1) :
    CompletelyPositive ((physicalRecovery n K rho e0).comp matrixEquiv.toLinearMap) ∧
    (∀ X : TC (ABFinite n K), trace (physicalRecovery n K rho e0 X) = trace X) ∧
    (∀ X, FlagDiagonal (physicalRecovery n K rho e0 X)) ∧
    applyPhysicalRecovery n K (physicalRecovery n K rho e0)
      (rankOneTC (canonicalVector n K (inputMarginal n K rho))
        (canonicalVector n K (inputMarginal n K rho))) = physicalFlagged n K rho := by
  have hc := compressEve_positive K rho hr
  obtain ⟨hcp,htp,hcl,hrec⟩ := flaggedRecovery_spec n K (compressEve K rho) hc e0 he0
  refine ⟨by rw [physicalRecovery_matrix]; exact hcp, ?_, ?_, ?_⟩
  · intro X
    exact recoveryMap_trace _ (finiteFlagged_positive n K _ hc) _ (flagFallback_trace _ _ he0) X
  · intro X
    exact hcl (matrixEquiv.symm X)
  · rw [applyPhysicalRecovery, physicalRecovery_matrix, canonicalPhysicalCoordinates]
    change includeEve K (amplification (flaggedRecovery n K (compressEve K rho) e0)
      (vecRankOne (canonicalMatrix (physicalTwirl n K (marginal (compressEve K rho)))))) = _
    rw [hrec, ← physicalFlagged_eq_include n K rho hs]

end CVQKD.Purification


