-- Prove2me | Definitions.hex_f6.hex_26.Def_CVQKD_SecondSimplification_SourcePM
-- name    : CVQKD_SecondSimplification_SourcePM
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:25:57.930966+00:00
-- url     : https://prove2.me/theorems/f626acc2-8716-5c76-ba5c-faca05ee34d7
-- title:
--   CVQKD Gaussian definitions for SecondSimplification / SourcePM
-- statement:
--   This definition module provides the Lean 4 structures, constants, and structural APIs from `CVQKD.SecondSimplification.SourcePM` within *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*. Actual native prepare-and-measure consumers of the trace-norm source limit. The physical channel, preparation law, retained records and final output definitions are unchanged. The old source-series compatibility bridge is not used to derive the replacement source or native output identities. Specifically, it provides `mixedTraceState` (1 declaration in total).
--
--   Mathematically, these definitions belong to the pre-postprocessing operator inequality, averaged trace pairings, and Gaussian reference reductions layer of the finite-key Gaussian-modulated CVQKD security proof without active symmetrisation, supplying reusable interfaces imported by downstream lemmas and the main composable security theorems `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid`.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.SecondSimplification.SourcePM` in `aleverrier/cvqkd` (commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/SecondSimplification/SourcePM.lean#L20-L23

import Definitions.hex_1e.hex_e5.Def_CVQKD_Channels_PM
import Definitions.hex_6a.hex_fe.Def_CVQKD_Channels_Protocol
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_95.hex_0a.Def_CVQKD_Parallel_SourceReplacement_Regrouping
import Definitions.hex_27.hex_46.Def_CVQKD_Parallel_SourceReplacement_Vector
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_cc.hex_87.Def_CVQKD_SecondSimplification_SourceLimit
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_f5.hex_92.Def_CVQKD_TraceClass_TraceNormMap

/-! Actual native prepare-and-measure consumers of the trace-norm source
limit. The physical channel, preparation law, retained records and final output
definitions are unchanged. The old source-series compatibility bridge is not
used to derive the replacement source or native output identities. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder ComplexConjugate Classical Topology
open MeasureTheory Filter TopologicalSpace
namespace CVQKD.SecondSimplification
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Channels CVQKD.Fock CVQKD.Purification CVQKD.Parallel.SourceReplacement CVQKD.VirtualSymmetry CVQKD.Heterodyne CVQKD.Security CVQKD.Parallel.Reconciliation ContinuousLinearMap
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] [SeparableSpace E]

def mixedTraceState (n : ℕ) (p : Parameter) (N : BlockChannel n E) :
    HermitianTC (EveSpace (Occupation (ABModes n)) E) :=
  sandwichMap (abEveSplit (E := E) n).symm.toLinearIsometry.toContinuousLinearMap
    (sourceTraceLimit n p N)

end CVQKD.SecondSimplification


