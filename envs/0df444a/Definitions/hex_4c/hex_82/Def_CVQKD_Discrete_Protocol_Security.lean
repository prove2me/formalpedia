-- Prove2me | Definitions.hex_4c.hex_82.Def_CVQKD_Discrete_Protocol_Security
-- name    : CVQKD_Discrete_Protocol_Security
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:07:00.182412+00:00
-- url     : https://prove2.me/theorems/4c823720-31f4-59d3-a58d-eb3382100ca7
-- title:
--   CVQKD definitions for Discrete / Protocol / Security
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Discrete.Protocol.Security` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Specifically, it provides `jointError` (1 declaration in total).
--
--   Mathematically, these definitions belong to the discrete-modulation prepare-and-measure CVQKD protocol parameters, constellations, and classical acceptance tests layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Discrete.Protocol.Security` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Protocol/Security.lean#L18-L21

import Definitions.hex_7e.hex_da.Def_CVQKD_Discrete_Protocol_Smoothing
import Definitions.hex_44.hex_87.Def_CVQKD_Security_FiniteKeys
import Definitions.hex_40.hex_76.Def_CVQKD_Security_PublicKeys
import Definitions.hex_60.hex_d6.Def_CVQKD_TraceClass_Blocks
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
open scoped BigOperators ComplexOrder Classical ENNReal
open MeasureTheory Filter TopologicalSpace CVQKD.Security
open CVQKD.Parallel.Extraction CVQKD.Parallel.Reconciliation
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC
namespace CVQKD.Discrete

variable {Z J V Tag Key F A E : Type*} [Fintype Z] [Fintype J] [Fintype V] [Fintype Tag]
  [Fintype Key] [Fintype F] [Fintype A] [DecidableEq Tag] [DecidableEq Key] [Nonempty Key]
  [DecidableEq Z] [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [SeparableSpace E]

def jointError (p : F → ℝ) (h : F → Z → Key)
    (ρ : Z × Z → HermitianTC (Blocks J E)) (abort : A → HermitianTC (Blocks J E)) :=
  (1 / 2 : ℝ) * ‖withAbort abort (publicJointBlocks p h ρ) -
    withAbort abort (publicJointIdealBlocks p h ρ)‖

end CVQKD.Discrete


