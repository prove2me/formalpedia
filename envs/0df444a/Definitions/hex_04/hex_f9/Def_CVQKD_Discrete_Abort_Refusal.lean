-- Prove2me | Definitions.hex_04.hex_f9.Def_CVQKD_Discrete_Abort_Refusal
-- name    : CVQKD_Discrete_Abort_Refusal
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:29:07.030384+00:00
-- url     : https://prove2.me/theorems/04f97660-a7c9-5116-8da6-b40d956aad2a
-- title:
--   CVQKD definitions for Discrete / Abort / Refusal
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Discrete.Abort.Refusal` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Specifically, it provides `abort`, `partition`, `refusalWeight`, `refusalWeight_measurable`, `refusalWeight_nonneg`, `Refusal` (6 declarations in total).
--
--   Mathematically, these definitions belong to the flagged real-versus-ideal protocol outputs incorporating abort branches and verification tags layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Discrete.Abort.Refusal` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Abort/Refusal.lean#L25-L74

import Definitions.hex_1e.hex_a5.Def_CVQKD_Discrete_Abort_Decision
import Definitions.hex_2b.hex_01.Def_CVQKD_Discrete_Abort_Verification
import Definitions.hex_33.hex_f6.Def_CVQKD_Discrete_Matching_Charge
import Definitions.hex_fa.hex_89.Def_CVQKD_Discrete_Matching_Code
import Definitions.hex_40.hex_69.Def_CVQKD_Discrete_Protocol_Block
import Definitions.hex_e9.hex_f0.Def_CVQKD_Discrete_Protocol_Readout
import Definitions.hex_2a.hex_32.Def_CVQKD_Discrete_Protocol_Verification
import Definitions.hex_8b.hex_14.Def_CVQKD_Discrete_Recovery_Profile
import Definitions.hex_da.hex_9a.Def_CVQKD_Parallel_Extraction_Blocks
import Definitions.hex_9e.hex_e8.Def_CVQKD_Parallel_Reconciliation_AlgebraTable
import Definitions.hex_4b.hex_d3.Def_CVQKD_Parallel_Reconciliation_PrehashKernel
import Definitions.hex_04.hex_15.Def_CVQKD_Parallel_Reconciliation_Protocol
import Definitions.hex_f0.hex_54.Def_CVQKD_Parallel_Reconciliation_Quantization
import Definitions.hex_4a.hex_25.Def_CVQKD_Parallel_Reconciliation_ReferenceChannel
import Definitions.hex_2a.hex_4e.Def_CVQKD_Parallel_Reconciliation_ReferenceGeometry
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory Filter TopologicalSpace InnerProductSpace ContinuousLinearMap
open CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Components CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator CVQKD.Resolution
namespace CVQKD.Discrete

variable {I J : Type*} {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [CompleteSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

open CVQKD.Invariant CVQKD.Parallel.Reconciliation
variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [MeasurableSpace X] {μ : Measure X} [Fintype J] {n m l : ℕ}
open CVQKD.Channels CVQKD.Energy CVQKD.Security CVQKD.Parallel.Extraction
variable {V Tag Key F : Type*} [Fintype V] [Fintype Tag] [Fintype Key] [Fintype F]
  [DecidableEq Tag] [DecidableEq Key] {q : Quantization} {t : ℕ}

variable (D : Code n m t q) (T : ScoreTest n m l)
  (w : V → ℝ) (hw : ProbabilityWeights w) (tag : V → RawTargets n → Tag)

abbrev Refusal (n t : ℕ) (q : Quantization) (V Tag : Type*) :=
  Unit ⊕ (Message n t q ⊕ Public n t q V Tag)

def Code.refusalWeight : Refusal n t q V Tag → Sample n m → ℝ :=
  Sum.elim (fun _ => D.preReject)
    (Sum.elim (D.decoderReject T) (rejectedVerification (D.kernel T) w tag))

omit [Fintype V] [Fintype Tag] in
theorem Code.refusalWeight_measurable (a : Refusal n t q V Tag) :
    Measurable (D.refusalWeight T w tag a) := by
  rcases a with _ | j | j
  · exact Measurable.ite (D.measurable.preimage measurable_fst) measurable_const measurable_const
  · exact D.decoderReject_measurable T j
  · exact Finset.measurable_fun_sum _ fun _ _ => ((D.kernel T).measurable _).mul_const _

omit [Fintype Tag] in
include hw in
theorem Code.refusalWeight_nonneg (a : Refusal n t q V Tag) (x : Sample n m) :
    0 ≤ D.refusalWeight T w tag a x := by
  rcases a with _ | j | j
  · change 0 ≤ D.preReject x
    unfold Code.preReject
    split <;> norm_num
  · change 0 ≤ D.decoderReject T j x
    apply Finset.sum_nonneg
    intro z _
    split_ifs <;> positivity
  · change 0 ≤ rejectedVerification (D.kernel T) w tag j x
    apply Finset.sum_nonneg
    intro _ _
    exact mul_nonneg ((D.kernel T).nonneg _ _) (by unfold rejectTag; split <;> simp [hw.1])

theorem Code.partition (x : Sample n m) :
    (∑ i, (D.checked T w hw tag).weight i x) + (∑ a, D.refusalWeight T w tag a x) = 1 := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  conv_lhs => rhs; lhs; rw [Fintype.sum_unique]
  change (∑ i, (verified (D.kernel T) w hw tag).weight i x) +
    (D.preReject x + ((∑ j, D.decoderReject T j x) +
    (∑ i, rejectedVerification (D.kernel T) w tag i x))) = 1
  have h := verified_partition (D.kernel T) w hw tag x
  linarith only [h, D.decoder_partition T x]

def Code.abort : FiniteClassicalKernel (Sample n m) (Refusal n t q V Tag) where
  weight := D.refusalWeight T w tag
  measurable := D.refusalWeight_measurable T w tag
  nonneg := D.refusalWeight_nonneg T w hw tag
  total_le_one x := by
    have h := D.partition T w hw tag x
    exact le_of_add_le_of_nonneg_right h.le
      (Finset.sum_nonneg fun i _ => (D.checked T w hw tag).nonneg i x)

end CVQKD.Discrete


