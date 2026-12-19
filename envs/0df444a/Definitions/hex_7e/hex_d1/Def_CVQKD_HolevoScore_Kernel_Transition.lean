-- Prove2me | Definitions.hex_7e.hex_d1.Def_CVQKD_HolevoScore_Kernel_Transition
-- name    : CVQKD_HolevoScore_Kernel_Transition
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:25:53.98398+00:00
-- url     : https://prove2.me/theorems/7ed124ac-975e-5126-8d95-dafac5be40e3
-- title:
--   CVQKD Gaussian definitions for HolevoScore / Kernel / Transition
-- statement:
--   This definition module provides the Lean 4 structures, constants, and structural APIs from `CVQKD.HolevoScore.Kernel.Transition` within *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*. A single actual trace-nonincreasing classical transition from full XYE records to private Z and the entire pre-hashing public transcript. The raw uniform target is private randomness; only F_ver is an independent public seed. The same kernel is applied to the real density and its full witness. Specifically, it provides `acceptedKernel`, `badKernel`, `goodKernel`, `jointSeedProbability`, `jointSeedProbability_nonneg`, `jointSeedProbability_sum`, `measurable_output` (7 declarations in total).
--
--   Mathematically, these definitions belong to the normalised tangent-score Holevo functionals, PSD rounding, and symbolic grid certificates layer of the finite-key Gaussian-modulated CVQKD security proof without active symmetrisation, supplying reusable interfaces imported by downstream lemmas and the main composable security theorems `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid`.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.HolevoScore.Kernel.Transition` in `aleverrier/cvqkd` (commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/HolevoScore/Kernel/Transition.lean#L20-L71

import Definitions.hex_a4.hex_1b.Def_CVQKD_HolevoScore_Kernel_Base
import Definitions.hex_9e.hex_e8.Def_CVQKD_Parallel_Reconciliation_AlgebraTable
import Definitions.hex_4b.hex_d3.Def_CVQKD_Parallel_Reconciliation_PrehashKernel
import Definitions.hex_bf.hex_77.Def_CVQKD_Parallel_Reconciliation_PrehashSeeded
import Definitions.hex_04.hex_15.Def_CVQKD_Parallel_Reconciliation_Protocol
import Definitions.hex_12.hex_89.Def_CVQKD_Parallel_Reconciliation_Protocol_GaussExt
import Definitions.hex_f0.hex_54.Def_CVQKD_Parallel_Reconciliation_Quantization
import Definitions.hex_4a.hex_25.Def_CVQKD_Parallel_Reconciliation_ReferenceChannel
import Definitions.hex_2a.hex_4e.Def_CVQKD_Parallel_Reconciliation_ReferenceGeometry
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

/-! A single actual trace-nonincreasing classical transition from full XYE
records to private Z and the entire pre-hashing public transcript. The raw
uniform target is private randomness; only F_ver is an independent public seed.
The same kernel is applied to the real density and its full witness. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Classical ComplexOrder
open MeasureTheory TopologicalSpace CVQKD.VirtualSymmetry
namespace CVQKD.HolevoScore
open CVQKD.Parallel.Reconciliation
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC
namespace KernelProtocol
variable {n m r : ℕ} {q : Quantization} {F : Type*} [Fintype F]
  [MeasurableSpace F] [MeasurableSingletonClass F]
  (P : KernelProtocol n m r q F)

/-- Fresh independent uniform target, followed by the independent verification seed. -/
def jointSeedProbability (a : RawTargets n × F) : ℝ :=
  ((2 : ℝ) ^ (2*n))⁻¹ * P.seedProbability a.2

/- The scoped unusedSectionVars settings retain the exact hypotheses of
the reviewed W4 handoff; they do not relax proof or axiom checking. -/
set_option linter.unusedSectionVars false in
theorem jointSeedProbability_nonneg (a : RawTargets n × F) :
    0 ≤ P.jointSeedProbability a :=
  mul_nonneg (inv_nonneg.mpr (pow_nonneg (by norm_num) _)) (P.seed_nonneg a.2)

set_option linter.unusedSectionVars false in
theorem jointSeedProbability_sum : ∑ a, P.jointSeedProbability a = 1 := by
  simp only [jointSeedProbability, Fintype.sum_prod_type, ← Finset.mul_sum, P.seed_sum, mul_one,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [rawTargets_card n P.divisible]
  push_cast
  exact inv_mul_cancel₀ (show (2 : ℝ) ^ (2*n) ≠ 0 by positivity)

set_option linter.unusedSectionVars false in
theorem measurable_output (z : RawTargets n) (f : F) : Measurable (P.output z f) := by
  exact measurable_const.prodMk
    (((measurable_announce n P.divisible q z).comp measurable_snd).prodMk
      (measurable_const.prodMk (measurable_const.prodMk
        (measurable_const.prodMk (measurable_const.prodMk measurable_const)))))

/-- Actual accepted output, including possible incorrect reconciliation. -/
def acceptedKernel : FiniteClassicalKernel (Outcome n × Outcome n)
    (RawTargets n × P.PublicTranscript) :=
  randomizedSelectionKernel P.jointSeedProbability P.jointSeedProbability_nonneg
    P.jointSeedProbability_sum (fun a => P.output a.1 a.2)
    (fun a => P.measurable_output a.1 a.2)
    (fun a => {p | P.accepted a.1 a.2 p}) (fun a => P.measurableSet_accepted a.1 a.2)

/-- The proof's good restriction uses exactly the same actual announcement,
message and acceptance functions; there is no witness-specific decoder. -/
def goodKernel : FiniteClassicalKernel (Outcome n × Outcome n)
    (RawTargets n × P.PublicTranscript) :=
  randomizedSelectionKernel P.jointSeedProbability P.jointSeedProbability_nonneg
    P.jointSeedProbability_sum (fun a => P.output a.1 a.2)
    (fun a => P.measurable_output a.1 a.2)
    (fun a => {p | P.goodAccepted a.1 p}) (fun a => P.measurableSet_goodAccepted a.1)

/-- Incorrect accepted reconciliation, a proof restriction of the actual output. -/
def badKernel : FiniteClassicalKernel (Outcome n × Outcome n)
    (RawTargets n × P.PublicTranscript) :=
  randomizedSelectionKernel P.jointSeedProbability P.jointSeedProbability_nonneg
    P.jointSeedProbability_sum (fun a => P.output a.1 a.2)
    (fun a => P.measurable_output a.1 a.2)
    (fun a => {p | P.accepted a.1 a.2 p ∧ P.guess a.1 p ≠ some a.1})
    (fun a => (P.measurableSet_accepted a.1 a.2).inter
      (((measurableSet_singleton (some a.1)).preimage (P.measurable_guess a.1)).compl))

end KernelProtocol
end CVQKD.HolevoScore


