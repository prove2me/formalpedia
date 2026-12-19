-- Prove2me | Definitions.hex_1f.hex_8b.Def_CVQKD_HolevoScore_Kernel_Adapter
-- name    : CVQKD_HolevoScore_Kernel_Adapter
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:25:57.347785+00:00
-- url     : https://prove2.me/theorems/1f8bdfbb-743c-5eaf-8c66-daf8d375c097
-- title:
--   CVQKD Gaussian definitions for HolevoScore / Kernel / Adapter
-- statement:
--   This definition module provides the Lean 4 structures, constants, and structural APIs from `CVQKD.HolevoScore.Kernel.Adapter` within *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*. The literal score protocol instantiates the generic finite-kernel interface. Every event, energy, measurability and correct-target inclusion field is proved. Acceptance and the decoder agree definitionally on every record and guess. Specifically, it provides `statisticalTest`, `tests_imply_virtual`, `toKernel`, `toKernel_test` (4 declarations in total).
--
--   Mathematically, these definitions belong to the normalised tangent-score Holevo functionals, PSD rounding, and symbolic grid certificates layer of the finite-key Gaussian-modulated CVQKD security proof without active symmetrisation, supplying reusable interfaces imported by downstream lemmas and the main composable security theorems `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid`.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.HolevoScore.Kernel.Adapter` in `aleverrier/cvqkd` (commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/HolevoScore/Kernel/Adapter.lean#L13-L65

import Definitions.hex_80.hex_3b.Def_CVQKD_HolevoScore_Geometry
import Definitions.hex_a4.hex_1b.Def_CVQKD_HolevoScore_Kernel_Base
import Definitions.hex_3a.hex_b7.Def_CVQKD_HolevoScore_Protocol
import Definitions.hex_be.hex_16.Def_CVQKD_Invariant_Definitions
import Definitions.hex_4a.hex_2f.Def_CVQKD_Parallel_Reconciliation_Acceptance
import Definitions.hex_f0.hex_54.Def_CVQKD_Parallel_Reconciliation_Quantization
import Definitions.hex_02.hex_db.Def_CVQKD_Parallel_Reconciliation_Reconstruction
import Definitions.hex_4a.hex_25.Def_CVQKD_Parallel_Reconciliation_ReferenceChannel
import Definitions.hex_2a.hex_4e.Def_CVQKD_Parallel_Reconciliation_ReferenceGeometry
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

/-! The literal score protocol instantiates the generic finite-kernel interface.
Every event, energy, measurability and correct-target inclusion field is proved.
Acceptance and the decoder agree definitionally on every record and guess. -/
noncomputable section
open MeasureTheory CVQKD.VirtualSymmetry CVQKD.Parallel.Reconciliation
namespace CVQKD.HolevoScore.Protocol
variable {n m r : ℕ} {q : Quantization} {F : Type*} [Fintype F]
  (P : Protocol n m r q F)

theorem tests_imply_virtual (z : RawTargets n) (p : Records n)
    (hB : P.bobAccept p.2)
    (hAlice : P.certifiedAccept p.1 (announce n P.divisible q z p.2) z) :
    p ∈ P.score.acceptance n P.A P.B P.tau := by
  have hI := bob_norm_interval n P.divisible q P.B P.radiusMax_bound z p.2 hB
  have he := empiricalGram_mem_certifiedBox P.n_pos p.1 p.2
    (reconstruct n P.divisible q z (announce n P.divisible q z p.2)) hI.1 hI.2
    (reconstruction_error n P.divisible q P.B P.radiusMax_bound z p.2 hB)
  have hs := P.score.le_upper_of_mem_certifiedBox P.score_psd.2.1 n p.1
    (reconstruct n P.divisible q z (announce n P.divisible q z p.2))
    (bobLower n q (announce n P.divisible q z p.2))
    (bobUpper n q (announce n P.divisible q z p.2)) (reconstructionBudget n q P.B) he
  have hnR : (0 : ℝ) < n := by exact_mod_cast P.n_pos
  refine ⟨hAlice.1, (div_le_iff₀ hnR).mpr ?_, hs.trans hAlice.2⟩
  simpa only [bobAccept, mul_comm] using hB

def statisticalTest : StatisticalTest n P.divisible q where
  event := P.score.acceptance n P.A P.B P.tau
  measurable_event := P.score.measurableSet_acceptance n P.A P.B P.tau
  invariant := fun U z => P.score.acceptance_invariant n P.A P.B P.tau U z.1 z.2
  radius := (n : ℝ)*(P.A+P.B)
  radius_pos := mul_pos (Nat.cast_pos.mpr P.n_pos) (add_pos P.alice_upper_pos P.bob_upper_pos)
  energy_bound := fun _ h => P.score.acceptance_energy P.n_pos P.A P.B P.tau h
  bobAccept := P.bobAccept
  measurable_bob := P.measurableSet_bobAccept
  aliceAccept := P.certifiedAccept
  measurable_alice := P.measurableSet_certifiedAccept
  correct_inclusion := P.tests_imply_virtual

def toKernel : KernelProtocol n m r q F where
  divisible := P.divisible
  n_pos := P.n_pos
  verification_pos := P.verification_pos
  test := P.statisticalTest
  H := P.H
  decoder := P.decoder
  decoder_measurable := P.decoder_measurable
  verification := P.verification
  seedProbability := P.seedProbability
  seed_nonneg := P.seed_nonneg
  seed_sum := P.seed_sum
  twoUniversal := P.twoUniversal

@[simp] theorem toKernel_test : P.toKernel.test = P.statisticalTest := rfl

end CVQKD.HolevoScore.Protocol


