-- Prove2me | Definitions.hex_96.hex_d4.Def_CVQKD_HolevoScore_Kernel_Prehash
-- name    : CVQKD_HolevoScore_Kernel_Prehash
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:26:33.988913+00:00
-- url     : https://prove2.me/theorems/96d45174-e980-5708-9ba4-e1261cc91bba
-- title:
--   CVQKD Gaussian definitions for HolevoScore / Kernel / Prehash
-- statement:
--   This definition module provides the Lean 4 structures, constants, and structural APIs from `CVQKD.HolevoScore.Kernel.Prehash` within *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*. The actual good accepted pre-hashing witness: one full-record kernel is used for the real state and witness, while its operator bound follows from the literal soft reference law and finite syndrome/tag leakage. No hashing theorem or secrecy-distance composition is included. Specifically, it provides `LeakedMessage`, `goodSelection`, `goodSelection_le_one`, `goodSelection_measurable`, `goodSelection_nonneg`, `leakedMessage_card`, `prehashCoefficient`, `prehashReference` (8 declarations in total).
--
--   Mathematically, these definitions belong to the normalised tangent-score Holevo functionals, PSD rounding, and symbolic grid certificates layer of the finite-key Gaussian-modulated CVQKD security proof without active symmetrisation, supplying reusable interfaces imported by downstream lemmas and the main composable security theorems `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid`.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.HolevoScore.Kernel.Prehash` in `aleverrier/cvqkd` (commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/HolevoScore/Kernel/Prehash.lean#L24-L125

import Definitions.hex_a4.hex_1b.Def_CVQKD_HolevoScore_Kernel_Base
import Definitions.hex_7e.hex_d1.Def_CVQKD_HolevoScore_Kernel_Transition
import Definitions.hex_6f.hex_97.Def_CVQKD_Parallel_Reconciliation_PrehashActual
import Definitions.hex_4e.hex_79.Def_CVQKD_Parallel_Reconciliation_PrehashActual_GaussExt
import Definitions.hex_4b.hex_d3.Def_CVQKD_Parallel_Reconciliation_PrehashKernel
import Definitions.hex_82.hex_b7.Def_CVQKD_Parallel_Reconciliation_PrehashLeakage
import Definitions.hex_04.hex_15.Def_CVQKD_Parallel_Reconciliation_Protocol
import Definitions.hex_12.hex_89.Def_CVQKD_Parallel_Reconciliation_Protocol_GaussExt
import Definitions.hex_f0.hex_54.Def_CVQKD_Parallel_Reconciliation_Quantization
import Definitions.hex_4a.hex_25.Def_CVQKD_Parallel_Reconciliation_ReferenceChannel
import Definitions.hex_2a.hex_4e.Def_CVQKD_Parallel_Reconciliation_ReferenceGeometry
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_18.hex_68.Def_CVQKD_TraceClass_TraceNormBlocks
import Definitions.hex_73.hex_75.Def_CVQKD_TraceClass_TraceNormBlocks_GaussExt
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

/-! The actual good accepted pre-hashing witness: one full-record kernel is
used for the real state and witness, while its operator bound follows from the
literal soft reference law and finite syndrome/tag leakage. No hashing theorem
or secrecy-distance composition is included. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder Classical
open MeasureTheory Filter TopologicalSpace
namespace CVQKD.HolevoScore
open CVQKD.Parallel.Reconciliation
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.VirtualSymmetry ContinuousLinearMap
namespace KernelProtocol

variable {n m r : ℕ} {q : Quantization} {F : Type*} [Fintype F]
  [MeasurableSpace F] [MeasurableSingletonClass F]
  (P : KernelProtocol n m r q F)
  {L E : Type*} [MeasurableSpace L] {μ : Measure L} [IsProbabilityMeasure μ]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [SeparableSpace E]

/-- Exactly the data-dependent messages sent after C0. Unit ready/accept flags
record their fixed accepted-branch values and contribute no cardinality. -/
abbrev LeakedMessage (_P : KernelProtocol n m r q F) :=
  Syndrome m × VerificationTag r × Unit × Unit

/- The scoped unusedSectionVars settings retain the exact hypotheses of
the reviewed W4 handoff; they do not relax proof or axiom checking. -/
set_option linter.unusedSectionVars false in
theorem leakedMessage_card : Fintype.card P.LeakedMessage = 2 ^ (m + r) := by
  simp [LeakedMessage, pow_add]

/-- Actual good selection after the full soft honest extension. The finite
message is constrained to the literal syndrome and verification tag. -/
def goodSelection (z : RawTargets n) (_c : Announcement n q) (f : F)
    (msg : P.LeakedMessage) (xy : Records n) : ℝ :=
  if P.goodAccepted z xy ∧ P.syndrome z = msg.1 ∧ P.verification f z = msg.2.1 then 1 else 0

set_option linter.unusedSectionVars false in
theorem goodSelection_measurable (z : RawTargets n) (c : Announcement n q)
    (f : F) (msg : P.LeakedMessage) : Measurable (P.goodSelection z c f msg) := by
  apply Measurable.ite
  · exact (P.measurableSet_goodAccepted z).inter (MeasurableSet.const _)
  · exact measurable_const
  · exact measurable_const

set_option linter.unusedSectionVars false in
theorem goodSelection_nonneg (z : RawTargets n) (c : Announcement n q)
    (f : F) (msg : P.LeakedMessage) (xy : Records n) : 0 ≤ P.goodSelection z c f msg xy := by
  unfold goodSelection
  split_ifs <;> norm_num

set_option linter.unusedSectionVars false in
theorem goodSelection_le_one (z : RawTargets n) (c : Announcement n q)
    (f : F) (msg : P.LeakedMessage) (xy : Records n) : P.goodSelection z c f msg xy ≤ 1 := by
  unfold goodSelection
  split_ifs <;> norm_num

/-- Constructed reference on the entire pre-hashing public transcript. -/
def prehashReference (s : L → ℝ) (σ : L → HermitianTC E) (μ : Measure L)
    (Q : P.PublicTranscript) : HermitianTC E :=
  leakedReference (M := P.LeakedMessage) P.seedProbability
    (softReference n P.divisible q s σ μ) Q.1 Q.2.1 Q.2.2

/-- Exact fixed-length coefficient, written without truncated natural-number
subtraction when `m+r < 2*n`. -/
def prehashCoefficient (_P : KernelProtocol n m r q F) (A : ℝ) : ℝ := A * (2 : ℝ) ^ (m+r) / (2 : ℝ) ^ (2*n)

end KernelProtocol
end CVQKD.HolevoScore


