-- Prove2me | Definitions.hex_85.hex_13.Def_CVQKD_Batched_Theorem
-- name    : CVQKD_Batched_Theorem
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:30:12.375487+00:00
-- url     : https://prove2.me/theorems/85133b70-c1a1-53d0-93c6-91fd0a8c9e7f
-- title:
--   CVQKD Gaussian definitions for Batched / Theorem
-- statement:
--   This definition module provides the Lean 4 structures, constants, and structural APIs from `CVQKD.Batched.Theorem` within *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*. The compact v0.25 Theorem 6.1 with its exact constants and both conclusions. The only analytic premise here is the paper's global affine majorant; the rounded-tangent endpoint discharges it using the established analytic proof. Specifically, it provides `deltaFin`, `epsilonRed` (2 declarations in total).
--
--   Mathematically, these definitions belong to the batched prepare-and-measure flagged real/ideal states, correctness, and joint-key abort bounds layer of the finite-key Gaussian-modulated CVQKD security proof without active symmetrisation, supplying reusable interfaces imported by downstream lemmas and the main composable security theorems `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid`.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Batched.Theorem` in `aleverrier/cvqkd` (commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/Batched/Theorem.lean#L18-L26

import Definitions.hex_ec.hex_b3.Def_CVQKD_Batched_Native
import Definitions.hex_2d.hex_dc.Def_CVQKD_Batched_Protocol
import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo
import Definitions.hex_d8.hex_b5.Def_CVQKD_Compat_QuantumInfoGauss
import Definitions.hex_09.hex_72.Def_CVQKD_Energy_Definitions_GaussExt
import Definitions.hex_31.hex_f1.Def_CVQKD_Energy_RecordedTruncation
import Definitions.hex_62.hex_68.Def_CVQKD_Heterodyne_Density
import Definitions.hex_24.hex_18.Def_CVQKD_Heterodyne_Density_GaussExt
import Definitions.hex_7d.hex_0e.Def_CVQKD_HolevoScore_Certificate
import Definitions.hex_1f.hex_8b.Def_CVQKD_HolevoScore_Kernel_Adapter
import Definitions.hex_f8.hex_a6.Def_CVQKD_HolevoScore_Kernel_Output
import Definitions.hex_96.hex_d4.Def_CVQKD_HolevoScore_Kernel_Prehash
import Definitions.hex_c7.hex_e9.Def_CVQKD_HolevoScore_MajorantGradient
import Definitions.hex_85.hex_1b.Def_CVQKD_Integration_ThresholdFields
import Definitions.hex_da.hex_9a.Def_CVQKD_Parallel_Extraction_Blocks
import Definitions.hex_13.hex_47.Def_CVQKD_Parallel_Extraction_Collision
import Definitions.hex_8e.hex_25.Def_CVQKD_Parallel_Extraction_Whitening
import Definitions.hex_6f.hex_97.Def_CVQKD_Parallel_Reconciliation_PrehashActual
import Definitions.hex_4e.hex_79.Def_CVQKD_Parallel_Reconciliation_PrehashActual_GaussExt
import Definitions.hex_4b.hex_d3.Def_CVQKD_Parallel_Reconciliation_PrehashKernel
import Definitions.hex_4e.hex_dd.Def_CVQKD_Parallel_Reconciliation_PrehashReference
import Definitions.hex_bf.hex_77.Def_CVQKD_Parallel_Reconciliation_PrehashSeeded
import Definitions.hex_6b.hex_cf.Def_CVQKD_Parallel_Reconciliation_PrehashVerification
import Definitions.hex_04.hex_15.Def_CVQKD_Parallel_Reconciliation_Protocol
import Definitions.hex_12.hex_89.Def_CVQKD_Parallel_Reconciliation_Protocol_GaussExt
import Definitions.hex_a9.hex_32.Def_CVQKD_Purification_PhysicalFlagProperties
import Definitions.hex_77.hex_33.Def_CVQKD_Purification_PhysicalFlagProperties_GaussExt
import Definitions.hex_18.hex_ae.Def_CVQKD_SecondSimplification_ProjectedReduction
import Definitions.hex_f6.hex_26.Def_CVQKD_SecondSimplification_SourcePM
import Definitions.hex_28.hex_fa.Def_CVQKD_SecondSimplification_TraceNormIntegration
import Definitions.hex_51.hex_f2.Def_CVQKD_Security_ClassicalRefinement
import Definitions.hex_40.hex_76.Def_CVQKD_Security_PublicKeys
import Definitions.hex_c1.hex_47.Def_CVQKD_TraceClass_DensityOrder
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_18.hex_68.Def_CVQKD_TraceClass_TraceNormBlocks
import Definitions.hex_73.hex_75.Def_CVQKD_TraceClass_TraceNormBlocks_GaussExt
import Definitions.hex_53.hex_36.Def_CVQKD_TraceClass_TraceNormCharacterization
import Definitions.hex_a5.hex_99.Def_CVQKD_TraceClass_TraceNormFinite
import Definitions.hex_b8.hex_95.Def_CVQKD_VirtualSymmetry_CanonicalComparison
import Definitions.hex_5c.hex_c9.Def_CVQKD_VirtualSymmetry_ControlledTransport
import Definitions.hex_fc.hex_ea.Def_CVQKD_VirtualSymmetry_ControlledTransportMarginal
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_40.hex_a8.Def_CVQKD_VirtualSymmetry_Definitions_GaussExt
import Definitions.hex_77.hex_2a.Def_CVQKD_VirtualSymmetry_FlagUndo
import Definitions.hex_fc.hex_56.Def_CVQKD_VirtualSymmetry_GaussianReference
import Definitions.hex_ec.hex_85.Def_CVQKD_VirtualSymmetry_MeasuredRecovery
import Definitions.hex_d5.hex_f4.Def_CVQKD_VirtualSymmetry_MeasuredRecovery_GaussExt

/-! The compact v0.25 Theorem 6.1 with its exact constants and both conclusions.
The only analytic premise here is the paper's global affine majorant; the
rounded-tangent endpoint discharges it using the established analytic proof. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder Classical
open MeasureTheory Filter TopologicalSpace
namespace CVQKD.Batched
open CVQKD.HolevoScore CVQKD.SecondSimplification CVQKD.Amplitude CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.VirtualSymmetry CVQKD.Fock CVQKD.Operator CVQKD.Heterodyne CVQKD.Purification CVQKD.Parallel.Extraction CVQKD.Parallel.Reconciliation CVQKD.Parallel.Probability CVQKD.Security CVQKD.Integration CVQKD.Energy

def deltaFin (n cutoff : ℕ) (η t : ℝ) : ℝ :=
  ((2 + Real.sqrt 2) * Real.sqrt (n*t) + t) / Real.log 2 +
    Real.logb 2 (deFinettiCoefficient n cutoff η)

/-- `photonBallTail (2*n) (cutoff+1) R` is the proved rate-one Gamma lower
tail of shape `2*n+cutoff+1`; the photon cutoff is inclusive. -/
def epsilonRed (n cutoff : ℕ) (η A B t u : ℝ) : ℝ :=
  2 * Real.sqrt (photonBallTail (2*n) (cutoff+1) (n*(A+B))) +
    2 * Real.sqrt (deFinettiCoefficient n cutoff η * max (2*Real.exp (-t)) (Real.exp (-u)))

end CVQKD.Batched


