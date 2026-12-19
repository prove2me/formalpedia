-- Prove2me | Definitions.hex_6a.hex_fe.Def_CVQKD_Channels_Protocol
-- name    : CVQKD_Channels_Protocol
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:25:23.593006+00:00
-- url     : https://prove2.me/theorems/6afea6bc-b4d5-5d32-9b56-6d6ccd528588
-- title:
--   CVQKD Gaussian definitions for Channels / Protocol
-- statement:
--   This definition module provides the Lean 4 structures, constants, and structural APIs from `CVQKD.Channels.Protocol` within *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*. The literal protocol output in native Gaussian preparation coordinates. Every classical operation reads X = conjugate(M)/lambda and the unchanged Y; the density is the actual channel output under the native Gaussian modulation law. Equality is proved for each retained-Eve block, including every abort. Specifically, it provides `nativeKernel` (1 declaration in total).
--
--   Mathematically, these definitions belong to the whole-block trace-class CPTP attack channels and prepare-and-measure density models layer of the finite-key Gaussian-modulated CVQKD security proof without active symmetrisation, supplying reusable interfaces imported by downstream lemmas and the main composable security theorems `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid`.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Channels.Protocol` in `aleverrier/cvqkd` (commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/Channels/Protocol.lean#L17-L24

import Definitions.hex_1e.hex_e5.Def_CVQKD_Channels_PM
import Definitions.hex_8f.hex_d0.Def_CVQKD_Channels_PM_GaussExt
import Definitions.hex_4b.hex_d3.Def_CVQKD_Parallel_Reconciliation_PrehashKernel
import Definitions.hex_bf.hex_77.Def_CVQKD_Parallel_Reconciliation_PrehashSeeded
import Definitions.hex_6b.hex_cf.Def_CVQKD_Parallel_Reconciliation_PrehashVerification
import Definitions.hex_04.hex_15.Def_CVQKD_Parallel_Reconciliation_Protocol
import Definitions.hex_12.hex_89.Def_CVQKD_Parallel_Reconciliation_Protocol_GaussExt
import Definitions.hex_d7.hex_bb.Def_CVQKD_Parallel_SourceReplacement_Coordinates
import Definitions.hex_27.hex_46.Def_CVQKD_Parallel_SourceReplacement_Vector
import Definitions.hex_51.hex_f2.Def_CVQKD_Security_ClassicalRefinement
import Definitions.hex_40.hex_76.Def_CVQKD_Security_PublicKeys
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

/-! The literal protocol output in native Gaussian preparation coordinates.
Every classical operation reads X = conjugate(M)/lambda and the unchanged Y;
the density is the actual channel output under the native Gaussian modulation
law. Equality is proved for each retained-Eve block, including every abort. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder Classical
open MeasureTheory Filter TopologicalSpace
namespace CVQKD.Channels
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.VirtualSymmetry
open CVQKD.Parallel.SourceReplacement CVQKD.Parallel.Reconciliation
open CVQKD.Security

/-- The existing full-record kernel, evaluated at the protocol's rescaled
conjugated preparation record. The physical preparation itself remains M. -/
def nativeKernel {n : ℕ} {I : Type*} [Fintype I] (p : Parameter)
    (K : FiniteClassicalKernel (Records n) I) : FiniteClassicalKernel (Records n) I where
  weight i z := K.weight i ((recordPreparation n p).symm z)
  measurable i := (K.measurable i).comp (recordPreparation n p).symm.measurable
  nonneg i z := K.nonneg i ((recordPreparation n p).symm z)
  total_le_one z := K.total_le_one ((recordPreparation n p).symm z)

end CVQKD.Channels


