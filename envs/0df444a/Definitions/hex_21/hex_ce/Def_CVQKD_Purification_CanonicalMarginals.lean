-- Prove2me | Definitions.hex_21.hex_ce.Def_CVQKD_Purification_CanonicalMarginals
-- name    : CVQKD_Purification_CanonicalMarginals
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:22:34.111935+00:00
-- url     : https://prove2.me/theorems/21ce75c1-27cb-55b0-a007-342396cda236
-- title:
--   CVQKD definitions for Purification / CanonicalMarginals
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Purification.CanonicalMarginals` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Specifically, it provides `canonicalPhysicalCoordinates` (1 declaration in total).
--
--   Mathematically, these definitions belong to the purification, Haar twirling, and completely positive map constructions layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Purification.CanonicalMarginals` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Purification/CanonicalMarginals.lean#L10-L13

import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_e6.hex_b8.Def_CVQKD_Purification_CanonicalVector
import Definitions.hex_73.hex_fd.Def_CVQKD_Purification_OccupationCutoff
import Definitions.hex_97.hex_09.Def_CVQKD_Purification_PhysicalEmbedding
import Definitions.hex_b9.hex_2d.Def_CVQKD_Purification_PhysicalOperators
import Definitions.hex_89.hex_a1.Def_CVQKD_Purification_Vectorization
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors
import Definitions.hex_af.hex_b4.Def_CVQKD_TraceClass_Basic
import Definitions.hex_ec.hex_3e.Def_CVQKD_TraceClass_Finite

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ComplexConjugate ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace CVQKD.Purification
open CVQKD.Fock CVQKD.TraceClass CVQKD.Resolution Matrix

theorem canonicalPhysicalCoordinates (n K : ℕ) (rho : Matrix (ABIndex n K) (ABIndex n K) ℂ) :
    physicalCoordinates n K (rankOneTC (canonicalVector n K rho) (canonicalVector n K rho)) =
      vecRankOne (canonicalMatrix (physicalTwirl n K rho)) := by
  rw [canonicalVector, ← includePhysicalMatrix_vec, physicalCoordinates_include]

end CVQKD.Purification


