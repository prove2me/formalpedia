-- Prove2me | Definitions.hex_eb.hex_5c.Def_CVQKD_Purification_PhysicalRecoveryDefinitions
-- name    : CVQKD_Purification_PhysicalRecoveryDefinitions
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:24:40.798568+00:00
-- url     : https://prove2.me/theorems/eb5c7b3d-cc49-51ff-8375-3485c27caa40
-- title:
--   CVQKD definitions for Purification / PhysicalRecoveryDefinitions
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Purification.PhysicalRecoveryDefinitions` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Specifically, it provides `applyPhysicalRecovery`, `inputMarginal`, `physicalRecovery` (3 declarations in total).
--
--   Mathematically, these definitions belong to the purification, Haar twirling, and completely positive map constructions layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Purification.PhysicalRecoveryDefinitions` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Purification/PhysicalRecoveryDefinitions.lean#L10-L25

import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_fb.hex_93.Def_CVQKD_Purification_EveCutoff
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_c8.hex_ce.Def_CVQKD_Purification_FiniteEnsemble
import Definitions.hex_9a.hex_a1.Def_CVQKD_Purification_FlagClassical
import Definitions.hex_c9.hex_36.Def_CVQKD_Purification_Flagged
import Definitions.hex_73.hex_fd.Def_CVQKD_Purification_OccupationCutoff
import Definitions.hex_8a.hex_51.Def_CVQKD_Purification_PhysicalFlag
import Definitions.hex_b9.hex_2d.Def_CVQKD_Purification_PhysicalOperators
import Definitions.hex_dc.hex_bc.Def_CVQKD_Purification_Recovery
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors
import Definitions.hex_af.hex_b4.Def_CVQKD_TraceClass_Basic
import Definitions.hex_60.hex_d6.Def_CVQKD_TraceClass_Blocks
import Definitions.hex_a4.hex_eb.Def_CVQKD_TraceClass_Choi
import Definitions.hex_4c.hex_3b.Def_CVQKD_TraceClass_MatrixInterface
import Definitions.hex_64.hex_26.Def_CVQKD_TraceClass_PartialTrace

noncomputable section
open scoped ComplexConjugate
namespace CVQKD.Purification
open CVQKD.TraceClass CVQKD.Fock CVQKD.Resolution
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

def inputMarginal (n K : ℕ) (rho : TC (EveSpace (Occupation (ABModes n)) E)) :
    Matrix (ABIndex n K) (ABIndex n K) ℂ := marginal (compressEve K rho)

/-- The requested channel has the whole canonical cutoff trace-class space
as its domain, not merely the Schmidt support. -/
def physicalRecovery (n K : ℕ) (rho : TC (EveSpace (Occupation (ABModes n)) E)) (e0 : E) :
    TC (ABFinite n K) →ₗ[ℂ] TC (Blocks (Flag n K) E) :=
  recoveryMap (finiteFlagged n K (compressEve K rho)) (flagFallback (fallbackFlag n K) e0)

/-- id_AB tensor R on the two actual finite physical supports, returned in
the full AB tensor E tensor flag Hilbert space. PhysicalCoordinates is literal
occupation compression; the simple-tensor identity is proved separately. -/
def applyPhysicalRecovery (n K : ℕ)
    (R : TC (ABFinite n K) →ₗ[ℂ] TC (Blocks (Flag n K) E)) (T : TC (PhysicalSpace n)) :
    TC (EveSpace (Occupation (ABModes n)) (Blocks (Flag n K) E)) :=
  includeEve K (amplification (R.comp matrixEquiv.toLinearMap) (physicalCoordinates n K T))

end CVQKD.Purification


