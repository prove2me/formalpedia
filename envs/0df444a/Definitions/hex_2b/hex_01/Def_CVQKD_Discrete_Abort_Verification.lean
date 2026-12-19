-- Prove2me | Definitions.hex_2b.hex_01.Def_CVQKD_Discrete_Abort_Verification
-- name    : CVQKD_Discrete_Abort_Verification
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:28:17.798851+00:00
-- url     : https://prove2.me/theorems/2b0169fe-5a58-5b12-8bbd-f5cd7bf81a30
-- title:
--   CVQKD definitions for Discrete / Abort / Verification
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Discrete.Abort.Verification` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Specifically, it provides `rejectTag`, `rejectedVerification`, `verified_partition`, `verify_partition` (4 declarations in total).
--
--   Mathematically, these definitions belong to the flagged real-versus-ideal protocol outputs incorporating abort branches and verification tags layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Discrete.Abort.Verification` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Abort/Verification.lean#L26-L56

import Definitions.hex_44.hex_41.Def_CVQKD_Discrete_Projection_Physical
import Definitions.hex_f5.hex_fc.Def_CVQKD_Discrete_Projection_Witness
import Definitions.hex_2a.hex_32.Def_CVQKD_Discrete_Protocol_Verification
import Definitions.hex_da.hex_9a.Def_CVQKD_Parallel_Extraction_Blocks
import Definitions.hex_4b.hex_d3.Def_CVQKD_Parallel_Reconciliation_PrehashKernel
import Definitions.hex_04.hex_15.Def_CVQKD_Parallel_Reconciliation_Protocol
import Definitions.hex_40.hex_76.Def_CVQKD_Security_PublicKeys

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

/-- The announced seed and Bob's tag remain public on a mismatch. -/
def rejectTag {Z : Type*} (p : V → ℝ) (v : V → Z → Tag) (a b : Z) (i : V × Tag) : ℝ :=
  if v i.1 a ≠ v i.1 b ∧ v i.1 b = i.2 then p i.1 else 0

theorem verify_partition {Z : Type*} (p : V → ℝ) (hp : ProbabilityWeights p)
    (v : V → Z → Tag) (a b : Z) :
    (∑ i, verifyWeight p v a b i) + (∑ i, rejectTag p v a b i) = 1 := by
  rw [← Finset.sum_add_distrib, Fintype.sum_prod_type, ← hp.2]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : v j a = v j b <;> simp [verifyWeight, rejectTag, h]

variable {Z : Type*} [Fintype Z] (B : FiniteClassicalKernel X ((Z × Z) × J))

def rejectedVerification (p : V → ℝ) (v : V → Z → Tag) (i : J × V × Tag) (x : X) : ℝ :=
  ∑ ab : Z × Z, B.weight (ab,i.1) x * rejectTag p v ab.1 ab.2 i.2

theorem verified_partition (p : V → ℝ) (hp : ProbabilityWeights p) (v : V → Z → Tag) (x : X) :
    (∑ i, (verified B p hp v).weight i x) + (∑ i, rejectedVerification B p v i x) =
    ∑ i, B.weight i x := by
  unfold rejectedVerification
  rw [Finset.sum_comm (s := (Finset.univ : Finset (J × V × Tag)))]
  conv_lhs => lhs; rw [Fintype.sum_prod_type]
  conv_rhs => rw [Fintype.sum_prod_type]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro ab _
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp only [verified, ← Finset.mul_sum, ← mul_add, verify_partition p hp, mul_one]

end CVQKD.Discrete


