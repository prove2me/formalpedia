-- Prove2me | Definitions.hex_42.hex_bf.Def_CVQKD_HolevoScore_Kernel_Correctness
-- name    : CVQKD_HolevoScore_Kernel_Correctness
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:26:24.963984+00:00
-- url     : https://prove2.me/theorems/42bfb3e1-ea57-5741-89c6-b3731f75f8a4
-- title:
--   CVQKD Gaussian definitions for HolevoScore / Kernel / Correctness
-- statement:
--   This definition module provides the Lean 4 structures, constants, and structural APIs from `CVQKD.HolevoScore.Kernel.Correctness` within *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*. Incorrect reconciliation for the actual fixed protocol. Its independent verification seed is sampled after the Option-valued guess, and the actual certified-box/Bob acceptance may depend arbitrarily on the full records. No independence of decoding and parameter estimation is used. Specifically, it provides `actualAcceptanceWeight`, `actualAcceptanceWeight_le_one` (2 declarations in total).
--
--   Mathematically, these definitions belong to the normalised tangent-score Holevo functionals, PSD rounding, and symbolic grid certificates layer of the finite-key Gaussian-modulated CVQKD security proof without active symmetrisation, supplying reusable interfaces imported by downstream lemmas and the main composable security theorems `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid`.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.HolevoScore.Kernel.Correctness` in `aleverrier/cvqkd` (commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/HolevoScore/Kernel/Correctness.lean#L20-L41

import Definitions.hex_a4.hex_1b.Def_CVQKD_HolevoScore_Kernel_Base
import Definitions.hex_7e.hex_d1.Def_CVQKD_HolevoScore_Kernel_Transition
import Definitions.hex_6b.hex_cf.Def_CVQKD_Parallel_Reconciliation_PrehashVerification
import Definitions.hex_f0.hex_54.Def_CVQKD_Parallel_Reconciliation_Quantization
import Definitions.hex_2a.hex_4e.Def_CVQKD_Parallel_Reconciliation_ReferenceGeometry
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions

/-! Incorrect reconciliation for the actual fixed protocol. Its independent
verification seed is sampled after the Option-valued guess, and the actual
certified-box/Bob acceptance may depend arbitrarily on the full records.
No independence of decoding and parameter estimation is used. -/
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

/-- Exactly the actual final acceptance predicate, viewed as a scalar mask. -/
def actualAcceptanceWeight (z : RawTargets n) (f : F) (xy : Records n) : ℝ :=
  if P.accepted z f xy then 1 else 0

/- The scoped unusedSectionVars settings retain the exact hypotheses of
the reviewed W4 handoff; they do not relax proof or axiom checking. -/

set_option linter.unusedSectionVars false in
theorem actualAcceptanceWeight_le_one (z : RawTargets n) (f : F) (xy : Records n) :
    P.actualAcceptanceWeight z f xy ≤ 1 := by
  unfold actualAcceptanceWeight
  split_ifs <;> norm_num

end KernelProtocol
end CVQKD.HolevoScore


