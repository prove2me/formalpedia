-- Prove2me | Definitions.hex_2d.hex_dc.Def_CVQKD_Batched_Protocol
-- name    : CVQKD_Batched_Protocol
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:28:34.413698+00:00
-- url     : https://prove2.me/theorems/2ddc2e5a-12e5-55a7-975e-6e21ad479d38
-- title:
--   CVQKD Gaussian definitions for Batched / Protocol
-- statement:
--   This definition module provides the Lean 4 structures, constants, and structural APIs from `CVQKD.Batched.Protocol` within *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*. The v0.25 classical map. Bob's complete batch precedes Alice's fixed decoder. All rejections after that batch have one public form. The reused `KernelProtocol` contains fixed protocol data, not the old message schedule. Specifically, it provides `AbortTranscript`, `Batch`, `abortKernel`, `abortOutput`, `abortTranscriptSingleton`, `acceptedKernel`, `batch`, `decodedKernel`, `measurable_abortOutput`, `measurable_batch`, and 5 further auxiliary declarations (15 declarations in total).
--
--   Mathematically, these definitions belong to the batched prepare-and-measure flagged real/ideal states, correctness, and joint-key abort bounds layer of the finite-key Gaussian-modulated CVQKD security proof without active symmetrisation, supplying reusable interfaces imported by downstream lemmas and the main composable security theorems `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid`.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Batched.Protocol` in `aleverrier/cvqkd` (commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/Batched/Protocol.lean#L18-L169

import Definitions.hex_a4.hex_1b.Def_CVQKD_HolevoScore_Kernel_Base
import Definitions.hex_f8.hex_a6.Def_CVQKD_HolevoScore_Kernel_Output
import Definitions.hex_96.hex_d4.Def_CVQKD_HolevoScore_Kernel_Prehash
import Definitions.hex_7e.hex_d1.Def_CVQKD_HolevoScore_Kernel_Transition
import Definitions.hex_9e.hex_e8.Def_CVQKD_Parallel_Reconciliation_AlgebraTable
import Definitions.hex_4b.hex_d3.Def_CVQKD_Parallel_Reconciliation_PrehashKernel
import Definitions.hex_bf.hex_77.Def_CVQKD_Parallel_Reconciliation_PrehashSeeded
import Definitions.hex_6b.hex_cf.Def_CVQKD_Parallel_Reconciliation_PrehashVerification
import Definitions.hex_04.hex_15.Def_CVQKD_Parallel_Reconciliation_Protocol
import Definitions.hex_12.hex_89.Def_CVQKD_Parallel_Reconciliation_Protocol_GaussExt
import Definitions.hex_f0.hex_54.Def_CVQKD_Parallel_Reconciliation_Quantization
import Definitions.hex_4a.hex_25.Def_CVQKD_Parallel_Reconciliation_ReferenceChannel
import Definitions.hex_2a.hex_4e.Def_CVQKD_Parallel_Reconciliation_ReferenceGeometry
import Definitions.hex_51.hex_f2.Def_CVQKD_Security_ClassicalRefinement
import Definitions.hex_40.hex_76.Def_CVQKD_Security_PublicKeys
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

/-! The v0.25 classical map. Bob's complete batch precedes Alice's fixed
decoder. All rejections after that batch have one public form. The reused
`KernelProtocol` contains fixed protocol data, not the old message schedule. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Classical ComplexOrder
open MeasureTheory Filter TopologicalSpace
namespace CVQKD.Batched
open CVQKD.HolevoScore CVQKD.Parallel.Reconciliation CVQKD.VirtualSymmetry
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Security

variable {n m r : ℕ} {q : Quantization} {V : Type*} [Fintype V]
  [MeasurableSpace V] [MeasurableSingletonClass V]
  (P : KernelProtocol n m r q V)

/-- Precisely Bob's four public fields, in the order of Appendix A.3.
The soft information itself contains neither syndrome nor verification. -/
abbrev Batch (_P : KernelProtocol n m r q V) :=
  Announcement n q × Syndrome m × V × VerificationTag r

def batch (z : RawTargets n) (v : V) (xy : Records n) : Batch P :=
  (announce n P.divisible q z xy.2, P.syndrome z, v, P.verification v z)

omit [MeasurableSingletonClass V] in
theorem measurable_batch (z : RawTargets n) (v : V) : Measurable (batch P z v) :=
  ((measurable_announce n P.divisible q z).comp measurable_snd).prodMk
    (measurable_const.prodMk (measurable_const.prodMk measurable_const))

/-- Initial abort, or the entire batch followed by an undifferentiated reject.
The sum constructor is the rejection symbol; there is no private reason field. -/
abbrev AbortTranscript := Unit ⊕ Batch P

namespace LocalInst_CVQKD_Batched_Protocol
scoped instance sumSingleton {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSingletonClass A] [MeasurableSingletonClass B] :
    MeasurableSingletonClass (A ⊕ B) where
  measurableSet_singleton x := by
    cases x with
    | inl a => simpa only [Set.image_singleton] using
        (measurableSet_singleton a).inl_image (β := B)
    | inr b => simpa only [Set.image_singleton] using
        (measurableSet_singleton b).inr_image (α := A)
end LocalInst_CVQKD_Batched_Protocol
open scoped LocalInst_CVQKD_Batched_Protocol

instance abortTranscriptSingleton : MeasurableSingletonClass (AbortTranscript P) := by
  dsimp [AbortTranscript, Batch]
  infer_instance

def abortOutput (z : RawTargets n) (v : V) (xy : Records n) : AbortTranscript P :=
  if P.bobAccept xy.2 then Sum.inr (batch P z v xy) else Sum.inl ()

omit [MeasurableSingletonClass V] in
theorem measurable_abortOutput (z : RawTargets n) (v : V) :
    Measurable (abortOutput P z v) :=
  Measurable.ite (P.measurableSet_bobAccept.preimage measurable_snd)
    (measurable_inr.comp (measurable_batch P z v)) measurable_const

/-- The accepted private target and the actual batch. Acceptance is encoded by
the accepted branch of the complete output, so it needs no constant register. -/
def output (z : RawTargets n) (v : V) (xy : Records n) : RawTargets n × Batch P :=
  (z, batch P z v xy)

omit [MeasurableSingletonClass V] in
theorem measurable_output (z : RawTargets n) (v : V) : Measurable (output P z v) :=
  measurable_const.prodMk (measurable_batch P z v)

def acceptedKernel : FiniteClassicalKernel (Records n) (RawTargets n × Batch P) :=
  randomizedSelectionKernel P.jointSeedProbability P.jointSeedProbability_nonneg
    P.jointSeedProbability_sum (fun a => output P a.1 a.2)
    (fun a => measurable_output P a.1 a.2)
    (fun a => {xy | P.accepted a.1 a.2 xy}) (fun a => P.measurableSet_accepted a.1 a.2)

/-- New abort blocks are constructed on the original records. In particular,
they are not obtained by postprocessing the earlier decoder-failure output. -/
def abortKernel : FiniteClassicalKernel (Records n) (AbortTranscript P) :=
  randomizedSelectionKernel P.jointSeedProbability P.jointSeedProbability_nonneg
    P.jointSeedProbability_sum (fun a => abortOutput P a.1 a.2)
    (fun a => measurable_abortOutput P a.1 a.2)
    (fun a => {xy | P.accepted a.1 a.2 xy}ᶜ)
    (fun a => (P.measurableSet_accepted a.1 a.2).compl)

/-- Exact relabelling of accepted transcripts only: remove constant ready and
accept fields and reorder the batch. This is not a map of abort transcripts. -/
def transcriptEquiv : Batch P ≃ P.PublicTranscript where
  toFun Q := (Q.1, Q.2.2.1, Q.2.1, Q.2.2.2, (), ())
  invFun Q := (Q.1, Q.2.2.1, Q.2.1, Q.2.2.2.1)
  left_inv _ := rfl
  right_inv Q := by
    rcases Q with ⟨c,v,s,t,a,b⟩
    cases a
    cases b
    rfl

def rawTranscriptEquiv : (RawTargets n × Batch P) ≃ (RawTargets n × P.PublicTranscript) :=
  Equiv.prodCongr (Equiv.refl _) (transcriptEquiv P)

omit [MeasurableSpace V] [MeasurableSingletonClass V] in
theorem output_relabel (z : RawTargets n) (v : V) (xy : Records n) :
    rawTranscriptEquiv P (output P z v xy) = P.output z v xy := rfl

/-- Alice's actual candidate is retained privately until hashing. Neither this
candidate nor the analytical good/bad event is a public output register. -/
def decodedKernel : FiniteClassicalKernel (Records n)
    (RawTargets n × (RawTargets n × Batch P)) :=
  (acceptedKernel P).refineSome (fun i => P.guess i.1) (fun i => P.measurable_guess i.1)

end CVQKD.Batched


