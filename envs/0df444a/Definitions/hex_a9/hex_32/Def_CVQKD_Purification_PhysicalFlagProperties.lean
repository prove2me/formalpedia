-- Prove2me | Definitions.hex_a9.hex_32.Def_CVQKD_Purification_PhysicalFlagProperties
-- name    : CVQKD_Purification_PhysicalFlagProperties
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:24:38.910079+00:00
-- url     : https://prove2.me/theorems/a932a726-afe0-51d9-b7be-2d309ec6b50f
-- title:
--   CVQKD definitions for Purification / PhysicalFlagProperties
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Purification.PhysicalFlagProperties` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Specifically, it provides `compressEve_positive` (1 declaration in total).
--
--   Mathematically, these definitions belong to the purification, Haar twirling, and completely positive map constructions layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Purification.PhysicalFlagProperties` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Purification/PhysicalFlagProperties.lean#L12-L14

import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_d2.hex_56.Def_CVQKD_Purification_CutoffAction
import Definitions.hex_fb.hex_93.Def_CVQKD_Purification_EveCutoff
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_73.hex_fd.Def_CVQKD_Purification_OccupationCutoff
import Definitions.hex_8a.hex_51.Def_CVQKD_Purification_PhysicalFlag
import Definitions.hex_af.hex_b4.Def_CVQKD_TraceClass_Basic
import Definitions.hex_60.hex_d6.Def_CVQKD_TraceClass_Blocks
import Definitions.hex_48.hex_50.Def_CVQKD_TraceClass_MarginalPositive
import Definitions.hex_4c.hex_3b.Def_CVQKD_TraceClass_MatrixInterface

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Classical
namespace CVQKD.Purification
open CVQKD.Fock CVQKD.TraceClass ContinuousLinearMap
variable {M E : Type*} [Fintype M] [DecidableEq M]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem compressEve_positive (K : ℕ) (rho : TC (EveSpace (Occupation M) E))
    (hr : rho.val.IsPositive) : (compressEve K rho).val.IsPositive :=
  hr.conj_adjoint (eveCutoffCoordinates (M := M) (E := E) K)

end CVQKD.Purification


