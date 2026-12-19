-- Prove2me | Definitions.hex_a4.hex_1b.Def_CVQKD_HolevoScore_Kernel_Base
-- name    : CVQKD_HolevoScore_Kernel_Base
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:25:36.491641+00:00
-- url     : https://prove2.me/theorems/a41b762d-23df-5fcb-ac37-d7e1b2af235c
-- title:
--   CVQKD Gaussian definitions for HolevoScore / Kernel / Base
-- statement:
--   This definition module provides the Lean 4 structures, constants, and structural APIs from `CVQKD.HolevoScore.Kernel.Base` within *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*. Minimal deterministic statistical-test interface for the unchanged finite message, verification, and hashing construction. The physical score adapter proves every interface field from its literal acceptance rule. Specifically, it provides `KernelProtocol`, `PublicTranscript`, `accepted`, `bobAccept`, `certifiedAccept`, `four_le_n`, `goodAccepted`, `goodAccepted_implies_virtual`, `guess`, `measurableSet_accepted`, and 8 further auxiliary declarations (18 declarations in total).
--
--   Mathematically, these definitions belong to the normalised tangent-score Holevo functionals, PSD rounding, and symbolic grid certificates layer of the finite-key Gaussian-modulated CVQKD security proof without active symmetrisation, supplying reusable interfaces imported by downstream lemmas and the main composable security theorems `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid`.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.HolevoScore.Kernel.Base` in `aleverrier/cvqkd` (commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/HolevoScore/Kernel/Base.lean#L12-L157

import Definitions.hex_9e.hex_e8.Def_CVQKD_Parallel_Reconciliation_AlgebraTable
import Definitions.hex_04.hex_15.Def_CVQKD_Parallel_Reconciliation_Protocol
import Definitions.hex_12.hex_89.Def_CVQKD_Parallel_Reconciliation_Protocol_GaussExt
import Definitions.hex_f0.hex_54.Def_CVQKD_Parallel_Reconciliation_Quantization
import Definitions.hex_4a.hex_25.Def_CVQKD_Parallel_Reconciliation_ReferenceChannel
import Definitions.hex_2a.hex_4e.Def_CVQKD_Parallel_Reconciliation_ReferenceGeometry
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_40.hex_a8.Def_CVQKD_VirtualSymmetry_Definitions_GaussExt
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

/-! Minimal deterministic statistical-test interface for the unchanged finite
message, verification, and hashing construction. The physical score adapter
proves every interface field from its literal acceptance rule. -/
noncomputable section
open scoped BigOperators Classical Matrix
open MeasureTheory CVQKD.VirtualSymmetry CVQKD.Parallel.Reconciliation
namespace CVQKD.HolevoScore

structure StatisticalTest (n : ℕ) (hn : 4 ∣ n) (q : Quantization) where
  event : Set (Records n)
  measurable_event : MeasurableSet event
  invariant : AcceptanceInvariant n event
  radius : ℝ
  radius_pos : 0 < radius
  energy_bound : ∀ p ∈ event, ‖p.1‖^2+‖p.2‖^2 ≤ radius
  bobAccept : Outcome n → Prop
  measurable_bob : MeasurableSet {Y | bobAccept Y}
  aliceAccept : Outcome n → Announcement n q → RawTargets n → Prop
  measurable_alice : ∀ c z, MeasurableSet {X | aliceAccept X c z}
  correct_inclusion : ∀ z p, bobAccept p.2 →
    aliceAccept p.1 (announce n hn q z p.2) z → p ∈ event

/-- Fixed public protocol data. The two-universal collision condition is an
explicit property of the chosen verification family, not an output-state
hypothesis. Neither the code nor the verification length depends on the data. -/
structure KernelProtocol (n m r : ℕ) (q : Quantization) (F : Type*) [Fintype F] where
  divisible : 4 ∣ n
  n_pos : 0 < n
  verification_pos : 0 < r
  test : StatisticalTest n divisible q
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

namespace KernelProtocol
variable {n m r : ℕ} {q : Quantization} {F : Type*} [Fintype F]
    (P : KernelProtocol n m r q F)

def syndrome (z : RawTargets n) : Syndrome m := binarySyndrome n m P.divisible P.H z

def guess (z : RawTargets n) (p : Outcome n × Outcome n) : Option (RawTargets n) :=
  P.decoder p.1 (announce n P.divisible q z p.2) (P.syndrome z)

/-- Decoder measurability on the actual full record follows from its fixed
measurable X dependence and the actual finite announcement map. -/
theorem measurable_guess (z : RawTargets n) : Measurable (P.guess z) := by
  have h : Measurable (fun p : Outcome n × Announcement n q =>
      P.decoder p.1 p.2 (P.syndrome z)) :=
    measurable_from_prod_countable_left (fun c => P.decoder_measurable c _)
  exact h.comp (measurable_fst.prodMk
    ((measurable_announce n P.divisible q z).comp measurable_snd))

/-- Alice's given finite-data test, evaluated only after verification. -/
def certifiedAccept (X : Outcome n) (c : Announcement n q) (zhat : RawTargets n) : Prop :=
  P.test.aliceAccept X c zhat

theorem measurableSet_certifiedAccept (c : Announcement n q) (zhat : RawTargets n) :
    MeasurableSet {X | P.certifiedAccept X c zhat} := P.test.measurable_alice c zhat

def bobAccept (Y : Outcome n) : Prop := P.test.bobAccept Y

theorem measurableSet_bobAccept : MeasurableSet {Y | P.bobAccept Y} := P.test.measurable_bob

/-- Actual accepted branch: guess first, then independent seed and tag, then
Alice's supplied statistical test. `none` never accepts. -/
def accepted (z : RawTargets n) (f : F) (p : Outcome n × Outcome n) : Prop :=
  P.bobAccept p.2 ∧ ∃ zhat, P.guess z p = some zhat ∧
    P.verification f zhat = P.verification f z ∧
    P.certifiedAccept p.1 (announce n P.divisible q z p.2) zhat

/-- The good branch is a mathematical restriction to the correct target;
there is no extra equality test performed by the parties. -/
def goodAccepted (z : RawTargets n) (p : Outcome n × Outcome n) : Prop :=
  P.bobAccept p.2 ∧ P.guess z p = some z ∧
    P.certifiedAccept p.1 (announce n P.divisible q z p.2) z

/-- With finite announcements, the X-dependent statistical predicate remains
measurable on full continuous records. -/
theorem measurableSet_actualCertified (z zhat : RawTargets n) :
    MeasurableSet {p : Outcome n × Outcome n |
      P.certifiedAccept p.1 (announce n P.divisible q z p.2) zhat} := by
  have he : {p : Outcome n × Outcome n |
      P.certifiedAccept p.1 (announce n P.divisible q z p.2) zhat} =
      ⋃ c : Announcement n q,
        {p | announce n P.divisible q z p.2 = c} ∩
          {p | P.certifiedAccept p.1 c zhat} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · intro h
      exact ⟨_, rfl, h⟩
    · rintro ⟨c, hc, h⟩
      simpa only [hc] using h
  rw [he]
  apply MeasurableSet.iUnion
  intro c
  exact ((measurableSet_singleton c).preimage
    ((measurable_announce n P.divisible q z).comp measurable_snd)).inter
      ((P.measurableSet_certifiedAccept c zhat).preimage measurable_fst)

theorem measurableSet_goodAccepted (z : RawTargets n) :
    MeasurableSet {p | P.goodAccepted z p} := by
  exact (P.measurableSet_bobAccept.preimage measurable_snd).inter
    (((measurableSet_singleton (some z)).preimage (P.measurable_guess z)).inter
      (P.measurableSet_actualCertified z z))

theorem measurableSet_accepted (z : RawTargets n) (f : F) :
    MeasurableSet {p | P.accepted z f p} := by
  apply (P.measurableSet_bobAccept.preimage measurable_snd).inter
  change MeasurableSet {p | ∃ zhat, _}
  simp only [Set.ofPred_exists]
  apply MeasurableSet.iUnion
  intro zhat
  exact ((measurableSet_singleton (some zhat)).preimage (P.measurable_guess z)).inter
    ((MeasurableSet.const _).inter (P.measurableSet_actualCertified z zhat))

/-- Correct reconciliation implies the supplied event by the deterministic
statistical test's proved inclusion. -/
theorem goodAccepted_implies_virtual (z : RawTargets n) (p : Records n)
    (h : P.goodAccepted z p) : p ∈ P.test.event :=
  P.test.correct_inclusion z p h.1 h.2.2

theorem four_le_n (P : KernelProtocol n m r q F) : 4 ≤ n := by
  have hd := Nat.mod_eq_zero_of_dvd P.divisible
  have hp := P.n_pos
  omega

/-- All data-dependent public messages, plus the independent public verification
seed. Ready and accept flags are fixed unit values on this accepted branch. -/
abbrev PublicTranscript (_P : KernelProtocol n m r q F) :=
  Announcement n q × F × Syndrome m × VerificationTag r × Unit × Unit

/-- A concrete pre-hashing output: Z remains private, whereas all public
announcements and the verification seed are explicitly retained. -/
def output (z : RawTargets n) (f : F) (p : Outcome n × Outcome n) :
    RawTargets n × P.PublicTranscript :=
  (z, announce n P.divisible q z p.2, f, P.syndrome z, P.verification f z, (), ())

end KernelProtocol
end CVQKD.HolevoScore


