-- Prove2me | Definitions.hex_1e.hex_e5.Def_CVQKD_Channels_PM
-- name    : CVQKD_Channels_PM
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:30:58.861348+00:00
-- url     : https://prove2.me/theorems/1ee54224-73ac-5b6e-ae5f-2766e4a77843
-- title:
--   CVQKD definitions for Channels / PM
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Channels.PM` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Direct mixed-state prepare-and-measure bridge for whole-block Schrödinger CPTP maps into Bob and arbitrary complete separable Eve. All states and record densities are the actual trace-class operators; no dilation is supplied. Specifically, it provides `BlockChannel`, `preparedDensity` (2 declarations in total).
--
--   Mathematically, these definitions belong to the block-channel models for arbitrary separable adversarial quantum systems layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Channels.PM` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Channels/PM.lean#L18-L78

import Definitions.hex_d0.hex_f5.Def_CVQKD_Channels_Normal
import Definitions.hex_94.hex_e0.Def_CVQKD_Energy_PhotonTruncation
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_f3.hex_1c.Def_CVQKD_Heterodyne_Bra
import Definitions.hex_2c.hex_84.Def_CVQKD_Heterodyne_Coherent
import Definitions.hex_62.hex_68.Def_CVQKD_Heterodyne_Density
import Definitions.hex_42.hex_ba.Def_CVQKD_Parallel_SourceReplacement_Law
import Definitions.hex_95.hex_0a.Def_CVQKD_Parallel_SourceReplacement_Regrouping
import Definitions.hex_27.hex_46.Def_CVQKD_Parallel_SourceReplacement_Vector
import Definitions.hex_fb.hex_93.Def_CVQKD_Purification_EveCutoff
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_52.hex_6f.Def_CVQKD_Purification_FullCopyTensor
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_02.hex_37.Def_CVQKD_TraceClass_Isometry
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_b0.hex_9c.Def_CVQKD_TraceClass_TraceNormApproximation
import Definitions.hex_f5.hex_92.Def_CVQKD_TraceClass_TraceNormMap
import Definitions.hex_b7.hex_e1.Def_CVQKD_VirtualSymmetry_CanonicalComparisonBase
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Mathlib.Order.Filter.AtTopBot.Prod

/-! Direct mixed-state prepare-and-measure bridge for whole-block Schrödinger
CPTP maps into Bob and arbitrary complete separable Eve. All states and record
densities are the actual trace-class operators; no dilation is supplied. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder ComplexConjugate Classical Topology
open MeasureTheory Filter TopologicalSpace
namespace CVQKD.Channels
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.VirtualSymmetry
open CVQKD.Parallel.SourceReplacement CVQKD.TraceClass CVQKD.TraceClass.HermitianTC
open ContinuousLinearMap InnerProductSpace
variable {E : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- A channel of the full transmitted block, retaining Bob and Eve. The map
may couple every signal and produce arbitrary mixed or infinite-rank output. -/
abbrev BlockChannel (n : ℕ) (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] :=
  SchrodingerCPTP (Space (Fin n)) (EveSpace (Occupation (Fin n)) E)

/-- Bob's actual heterodyne conditional Eve operator after a prepared state. -/
def preparedDensity (n : ℕ) (N : BlockChannel n E) (m y : Outcome n) : HermitianTC E :=
  sandwichMap (eveBra (opticalCoherent (conjugateRecord n y)))
    (N.hermitian (rankOneHermitian (opticalCoherent m)))

end CVQKD.Channels


