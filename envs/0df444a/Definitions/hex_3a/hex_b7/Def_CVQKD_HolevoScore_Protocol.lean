-- Prove2me | Definitions.hex_3a.hex_b7.Def_CVQKD_HolevoScore_Protocol
-- name    : CVQKD_HolevoScore_Protocol
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:25:41.533296+00:00
-- url     : https://prove2.me/theorems/3ab746ce-b20f-50c0-ac16-9ae9ff7acaa1
-- title:
--   CVQKD Gaussian definitions for HolevoScore / Protocol
-- statement:
--   This definition module provides the Lean 4 structures, constants, and structural APIs from `CVQKD.HolevoScore.Protocol` within *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*. One-score acceptance predicate with the unchanged finite announcement, code and deterministic decoder. The decoder cannot inspect the verification seed. Native ready/transcript ordering, independent seed sampling, output states and joint-key/abort security remain in the unfinished composition. Specifically, it provides `Protocol`, `bobAccept`, `certifiedAccept`, `continuous_upperScore`, `measurableSet_bobAccept`, `measurableSet_certifiedAccept`, `upperScore` (7 declarations in total).
--
--   Mathematically, these definitions belong to the normalised tangent-score Holevo functionals, PSD rounding, and symbolic grid certificates layer of the finite-key Gaussian-modulated CVQKD security proof without active symmetrisation, supplying reusable interfaces imported by downstream lemmas and the main composable security theorems `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid`.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.HolevoScore.Protocol` in `aleverrier/cvqkd` (commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/HolevoScore/Protocol.lean#L14-L86

import Definitions.hex_80.hex_3b.Def_CVQKD_HolevoScore_Geometry
import Definitions.hex_04.hex_15.Def_CVQKD_Parallel_Reconciliation_Protocol
import Definitions.hex_12.hex_89.Def_CVQKD_Parallel_Reconciliation_Protocol_GaussExt
import Definitions.hex_f0.hex_54.Def_CVQKD_Parallel_Reconciliation_Quantization
import Definitions.hex_02.hex_db.Def_CVQKD_Parallel_Reconciliation_Reconstruction
import Definitions.hex_4a.hex_25.Def_CVQKD_Parallel_Reconciliation_ReferenceChannel
import Definitions.hex_2a.hex_4e.Def_CVQKD_Parallel_Reconciliation_ReferenceGeometry
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

/-! One-score acceptance predicate with the unchanged finite announcement,
code and deterministic decoder. The decoder cannot inspect the verification
seed. Native ready/transcript ordering, independent seed sampling, output
states and joint-key/abort security remain in the unfinished composition. -/
noncomputable section
open scoped BigOperators Classical Matrix
open MeasureTheory CVQKD.VirtualSymmetry
namespace CVQKD.HolevoScore
open CVQKD.Parallel.Reconciliation

structure Protocol (n m r : ℕ) (q : Quantization) (F : Type*) [Fintype F] where
  divisible : 4 ∣ n
  n_pos : 0 < n
  verification_pos : 0 < r
  score : Score
  score_psd : score.psd
  score_nonzero : 0 < score.mA + score.mB
  A : ℝ
  B : ℝ
  tau : ℝ
  alice_upper_pos : 0 < A
  bob_upper_pos : 0 < B
  tau_pos : 0 < tau
  radiusMax_bound : Real.sqrt ((n : ℝ) * B) ≤ q.radiusMax
  H : Matrix (Fin m) (Fin (2*n)) (ZMod 2)
  decoder : Outcome n → Announcement n q → Syndrome m → Option (RawTargets n)
  decoder_measurable : ∀ c s, Measurable (fun X => decoder X c s)
  verification : F → RawTargets n → VerificationTag r
  seedProbability : F → ℝ
  seed_nonneg : ∀ f, 0 ≤ seedProbability f
  seed_sum : ∑ f, seedProbability f = 1
  twoUniversal : ∀ z z' : RawTargets n, z ≠ z' →
    (∑ f, if verification f z = verification f z' then seedProbability f else 0) ≤
      (2 : ℝ) ^ (-(r : ℤ))

namespace Protocol
variable {n m r : ℕ} {q : Quantization} {F : Type*} [Fintype F]
    (P : Protocol n m r q F)

/-- Alice's exact upper score from the existing finite reconstruction.
No upper reconstructed Bob-energy cap is imposed. -/
def upperScore (X : Outcome n) (c : Announcement n q) (zhat : RawTargets n) : ℝ :=
  P.score.upper (‖X‖ ^ 2 / n) (bobUpper n q c / n)
    ((inner ℂ X (reconstruct n P.divisible q zhat c)).re / n)
    ((inner ℂ X (reconstruct n P.divisible q zhat c)).im / n)
    (‖X‖ * reconstructionBudget n q P.B / n)

/-- Alice's local energy and score predicate; `accepted` also requires a
matching verification tag. The predicate does not model message timing. -/
def certifiedAccept (X : Outcome n) (c : Announcement n q) (zhat : RawTargets n) : Prop :=
  ‖X‖ ^ 2 / n ≤ P.A ∧ P.upperScore X c zhat ≤ P.tau

theorem continuous_upperScore (c : Announcement n q) (zhat : RawTargets n) :
    Continuous (fun X => P.upperScore X c zhat) := by
  unfold upperScore Score.upper
  fun_prop

theorem measurableSet_certifiedAccept (c : Announcement n q) (zhat : RawTargets n) :
    MeasurableSet {X | P.certifiedAccept X c zhat} := by
  change MeasurableSet ({X : Outcome n | ‖X‖ ^ 2 / n ≤ P.A} ∩
    {X | P.upperScore X c zhat ≤ P.tau})
  exact (measurableSet_le (by fun_prop) measurable_const).inter
    (measurableSet_le (P.continuous_upperScore c zhat).measurable measurable_const)

/-- Bob's inclusive continuous norm test. -/
def bobAccept (Y : Outcome n) : Prop := ‖Y‖ ^ 2 ≤ (n : ℝ) * P.B

theorem measurableSet_bobAccept : MeasurableSet {Y | P.bobAccept Y} :=
  measurableSet_le (measurable_norm.pow_const 2) measurable_const

end Protocol
end CVQKD.HolevoScore


