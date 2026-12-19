-- Prove2me | Definitions.hex_44.hex_41.Def_CVQKD_Discrete_Projection_Physical
-- name    : CVQKD_Discrete_Projection_Physical
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:27:32.209804+00:00
-- url     : https://prove2.me/theorems/4441ea17-9528-5904-ac85-462468719007
-- title:
--   CVQKD definitions for Discrete / Projection / Physical
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Discrete.Projection.Physical` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Specifically, it provides `initial` (1 declaration in total).
--
--   Mathematically, these definitions belong to the filtered-wave projections, trace bounds, thermal/filter test criteria, and witness extraction layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Discrete.Projection.Physical` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Projection/Physical.lean#L24-L25

import Definitions.hex_1e.hex_e5.Def_CVQKD_Channels_PM
import Definitions.hex_a4.hex_e9.Def_CVQKD_Discrete_Projection_Cap
import Definitions.hex_ee.hex_2c.Def_CVQKD_Discrete_Protocol_Cutoff
import Definitions.hex_d5.hex_30.Def_CVQKD_Discrete_Protocol_Parameters
import Definitions.hex_e8.hex_e0.Def_CVQKD_Discrete_Protocol_Preparation
import Definitions.hex_e9.hex_f0.Def_CVQKD_Discrete_Protocol_Readout
import Definitions.hex_c0.hex_46.Def_CVQKD_Discrete_Protocol_Reduction
import Definitions.hex_46.hex_ae.Def_CVQKD_Discrete_Recovery_Instrument
import Definitions.hex_ea.hex_cf.Def_CVQKD_Energy_Definitions
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_af.hex_b4.Def_CVQKD_TraceClass_Basic
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory Filter TopologicalSpace InnerProductSpace ContinuousLinearMap
open CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Components CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator CVQKD.Resolution
namespace CVQKD.Discrete

variable {I J : Type*} {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [CompleteSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

open CVQKD.Invariant CVQKD.Parallel.Reconciliation
variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [MeasurableSpace X] {μ : Measure X} [Fintype J] {n m l : ℕ}

open CVQKD.Channels CVQKD.Energy CVQKD.Security CVQKD.Parallel.Extraction
variable {K : ℕ} {C : Constellation m} {M : Mixing m}
  (P : Tests n m C M) (N : BlockChannel n E) (e : E) (he : ‖e‖ = 1)
  [SeparableSpace E]

def Tests.initial (K : ℕ) := P.field N e he K
  (canonicalInput n K (toTC (photonTruncate K (sourceInput C M N))))

end CVQKD.Discrete


