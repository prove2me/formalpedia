-- Prove2me | Definitions.hex_c5.hex_fe.Def_CVQKD_HolevoScore_Kernel_Abort
-- name    : CVQKD_HolevoScore_Kernel_Abort
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:27:10.629485+00:00
-- url     : https://prove2.me/theorems/c5fedb0e-af96-5eaa-ba6c-0bf9b18c6921
-- title:
--   CVQKD Gaussian definitions for HolevoScore / Kernel / Abort
-- statement:
--   This definition module provides the Lean 4 structures, constants, and structural APIs from `CVQKD.HolevoScore.Kernel.Abort` within *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*. Actual abort transcripts in the existing authenticated-message order. Latent seeds are summed out until sent; no PA seed or key is released on abort. Verification rejection and box rejection share the same public reject message. Specifically, it provides `AbortTranscript`, `abortKernel`, `abortOutput`, `abortTranscriptSingleton`, `measurable_abortOutput` (5 declarations in total).
--
--   Mathematically, these definitions belong to the normalised tangent-score Holevo functionals, PSD rounding, and symbolic grid certificates layer of the finite-key Gaussian-modulated CVQKD security proof without active symmetrisation, supplying reusable interfaces imported by downstream lemmas and the main composable security theorems `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid`.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.HolevoScore.Kernel.Abort` in `aleverrier/cvqkd` (commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/HolevoScore/Kernel/Abort.lean#L18-L103

import Definitions.hex_a4.hex_1b.Def_CVQKD_HolevoScore_Kernel_Base
import Definitions.hex_d3.hex_06.Def_CVQKD_HolevoScore_Kernel_Joint
import Definitions.hex_7e.hex_d1.Def_CVQKD_HolevoScore_Kernel_Transition
import Definitions.hex_9e.hex_e8.Def_CVQKD_Parallel_Reconciliation_AlgebraTable
import Definitions.hex_4b.hex_d3.Def_CVQKD_Parallel_Reconciliation_PrehashKernel
import Definitions.hex_bf.hex_77.Def_CVQKD_Parallel_Reconciliation_PrehashSeeded
import Definitions.hex_04.hex_15.Def_CVQKD_Parallel_Reconciliation_Protocol
import Definitions.hex_12.hex_89.Def_CVQKD_Parallel_Reconciliation_Protocol_GaussExt
import Definitions.hex_f0.hex_54.Def_CVQKD_Parallel_Reconciliation_Quantization
import Definitions.hex_4a.hex_25.Def_CVQKD_Parallel_Reconciliation_ReferenceChannel
import Definitions.hex_2a.hex_4e.Def_CVQKD_Parallel_Reconciliation_ReferenceGeometry
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

/-! Actual abort transcripts in the existing authenticated-message order.
Latent seeds are summed out until sent; no PA seed or key is released on abort.
Verification rejection and box rejection share the same public reject message. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Classical ComplexOrder
open MeasureTheory Filter TopologicalSpace
namespace CVQKD.HolevoScore.KernelProtocol
open CVQKD.Parallel.Reconciliation
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.VirtualSymmetry

variable {n m r : ℕ} {q : Quantization} {V : Type*} [Fintype V]
  [MeasurableSpace V] [MeasurableSingletonClass V]
  (P : KernelProtocol n m r q V)

/-- Bob rejection; C0/S followed by failed ready; or C0/F_ver/S/tag/ready
followed by rejection. The sum constructor records which messages were sent. -/
abbrev AbortTranscript (_P : KernelProtocol n m r q V) :=
  Unit ⊕ ((Announcement n q × Syndrome m) ⊕
    (Announcement n q × V × Syndrome m × VerificationTag r × Unit))

namespace LocalInst_CVQKD_HolevoScore_Kernel_Abort
scoped instance sumSingleton {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSingletonClass A] [MeasurableSingletonClass B] :
    MeasurableSingletonClass (A ⊕ B) where
  measurableSet_singleton x := by
    cases x with
    | inl a =>
      simpa only [Set.image_singleton] using
        (show MeasurableSet (Sum.inl '' ({a} : Set A) : Set (A ⊕ B)) from
          (measurableSet_singleton a).inl_image)
    | inr b =>
      simpa only [Set.image_singleton] using
        (show MeasurableSet (Sum.inr '' ({b} : Set B) : Set (A ⊕ B)) from
          (measurableSet_singleton b).inr_image)
end LocalInst_CVQKD_HolevoScore_Kernel_Abort
open scoped LocalInst_CVQKD_HolevoScore_Kernel_Abort

instance abortTranscriptSingleton : MeasurableSingletonClass P.AbortTranscript := by
  dsimp [AbortTranscript]
  infer_instance

/-- Public transcript on a rejected execution. The verification seed is
absent before ready, and the PA seed is absent throughout the abort branch. -/
def abortOutput (z : RawTargets n) (v : V) (xy : Records n) : P.AbortTranscript :=
  if P.bobAccept xy.2 then
    if P.guess z xy = none then
      Sum.inr (Sum.inl (announce n P.divisible q z xy.2, P.syndrome z))
    else
      Sum.inr (Sum.inr (announce n P.divisible q z xy.2, v,
        P.syndrome z, P.verification v z, ()))
  else Sum.inl ()

omit [MeasurableSingletonClass V] in
theorem measurable_abortOutput (z : RawTargets n) (v : V) : Measurable (P.abortOutput z v) := by
  have hc : Measurable (fun xy : Records n => announce n P.divisible q z xy.2) :=
    (measurable_announce n P.divisible q z).comp measurable_snd
  apply Measurable.ite (P.measurableSet_bobAccept.preimage measurable_snd)
  · apply Measurable.ite ((measurableSet_singleton none).preimage (P.measurable_guess z))
    · exact measurable_inr.comp (measurable_inl.comp (hc.prodMk measurable_const))
    · exact measurable_inr.comp (measurable_inr.comp
        (hc.prodMk (measurable_const.prodMk (measurable_const.prodMk
          (measurable_const.prodMk measurable_const)))))
  · exact measurable_const

/-- Actual abort kernel, preserving the complete transcript that was sent. -/
def abortKernel : FiniteClassicalKernel (Records n) P.AbortTranscript :=
  randomizedSelectionKernel P.jointSeedProbability P.jointSeedProbability_nonneg
    P.jointSeedProbability_sum (fun a => P.abortOutput a.1 a.2)
    (fun a => P.measurable_abortOutput a.1 a.2)
    (fun a => {xy | P.accepted a.1 a.2 xy}ᶜ)
    (fun a => (P.measurableSet_accepted a.1 a.2).compl)

end CVQKD.HolevoScore.KernelProtocol


