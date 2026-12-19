-- Prove2me | Definitions.hex_4b.hex_8e.Def_CVQKD_Discrete_Recovery_Physical
-- name    : CVQKD_Discrete_Recovery_Physical
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:41:20.806624+00:00
-- url     : https://prove2.me/theorems/4b8ec383-e4f2-58ee-944f-c6ee5fec80ff
-- title:
--   CVQKD definitions for Discrete / Recovery / Physical
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Discrete.Recovery.Physical` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Specialization to the physical recovery after trace-preserving photon compression. The channel is fixed by the supported input, while the comparison vector can be any vector of the full two-copy space. Specifically, it provides `sampleState` (1 declaration in total).
--
--   Mathematically, these definitions belong to the formalized continuous-variable quantum key distribution infrastructure layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Discrete.Recovery.Physical` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Recovery/Physical.lean#L33-L36

import Definitions.hex_1a.hex_21.Def_CVQKD_Discrete_InverseCompression
import Definitions.hex_46.hex_ae.Def_CVQKD_Discrete_Recovery_Instrument
import Definitions.hex_ba.hex_c8.Def_CVQKD_Discrete_Recovery_Integrated
import Definitions.hex_6c.hex_34.Def_CVQKD_Discrete_Recovery_RecordKets
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_f3.hex_1c.Def_CVQKD_Heterodyne_Bra
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_af.hex_b4.Def_CVQKD_TraceClass_Basic
import Definitions.hex_0c.hex_da.Def_CVQKD_TraceClass_Sandwich
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

/-! Specialization to the physical recovery after trace-preserving photon
compression. The channel is fixed by the supported input, while the
comparison vector can be any vector of the full two-copy space. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory CVQKD.Components CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Invariant ContinuousLinearMap
namespace CVQKD.Discrete

open CVQKD.TraceClass CVQKD.Operator CVQKD.Resolution

variable {n m l K : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E]

/-- Subnormalized Eve state at the original discrete/continuous record. -/
def sampleState (L : Levels m →L[ℂ] Levels m) (ρ : TC (Joint n E)) (r : Fin n → Fin m)
    (y : Outcome n) : TC E :=
  crossMap (eveBra (recordSample L r y)) (eveBra (recordSample L r y)) ρ

end CVQKD.Discrete


