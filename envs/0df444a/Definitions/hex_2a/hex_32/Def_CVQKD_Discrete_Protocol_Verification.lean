-- Prove2me | Definitions.hex_2a.hex_32.Def_CVQKD_Discrete_Protocol_Verification
-- name    : CVQKD_Discrete_Protocol_Verification
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:05:31.187293+00:00
-- url     : https://prove2.me/theorems/2a32a018-7ade-5f2e-96c1-aa4a46af91d1
-- title:
--   CVQKD definitions for Discrete / Protocol / Verification
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Discrete.Protocol.Verification` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Specifically, it provides `errorWeight`, `verified`, `verifyWeight`, `verify_le`, `verify_total` (5 declarations in total).
--
--   Mathematically, these definitions belong to the discrete-modulation prepare-and-measure CVQKD protocol parameters, constellations, and classical acceptance tests layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Discrete.Protocol.Verification` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Protocol/Verification.lean#L19-L65

import Definitions.hex_c0.hex_46.Def_CVQKD_Discrete_Protocol_Reduction
import Definitions.hex_da.hex_9a.Def_CVQKD_Parallel_Extraction_Blocks
import Definitions.hex_13.hex_47.Def_CVQKD_Parallel_Extraction_Collision
import Definitions.hex_8e.hex_25.Def_CVQKD_Parallel_Extraction_Whitening
import Definitions.hex_4b.hex_d3.Def_CVQKD_Parallel_Reconciliation_PrehashKernel
import Definitions.hex_40.hex_76.Def_CVQKD_Security_PublicKeys
import Definitions.hex_53.hex_36.Def_CVQKD_TraceClass_TraceNormCharacterization
import Definitions.hex_a5.hex_99.Def_CVQKD_TraceClass_TraceNormFinite
import Mathlib.Analysis.SpecialFunctions.Log.Base

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
open scoped BigOperators ComplexOrder Classical ENNReal
open MeasureTheory Filter TopologicalSpace CVQKD.Security
open CVQKD.Parallel.Extraction CVQKD.Parallel.Reconciliation
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC
namespace CVQKD.Discrete

variable {X J Z V Tag : Type*} [MeasurableSpace X] [Fintype J] [Fintype Z]
  [Fintype V] [Fintype Tag] [DecidableEq Tag]

/-- A fresh public verification seed and the public tag. The input pair is
already fixed before drawing this seed. -/
def verifyWeight (p : V → ℝ) (v : V → Z → Tag) (a b : Z) (i : V × Tag) : ℝ :=
  if v i.1 a = v i.1 b ∧ v i.1 b = i.2 then p i.1 else 0

omit [Fintype Z] in
theorem verify_total (p : V → ℝ) (v : V → Z → Tag) (a b : Z) :
    (∑ i, verifyWeight p v a b i) =
      ∑ j, p j * if v j a = v j b then 1 else 0 := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : v j a = v j b <;> simp [verifyWeight,h]

omit [Fintype Z] in
theorem verify_le (p : V → ℝ) (hp : ProbabilityWeights p) (v : V → Z → Tag) (a b : Z) :
    (∑ i, verifyWeight p v a b i) ≤ 1 := by
  rw [verify_total]
  refine le_trans ?_ hp.2.le
  apply Finset.sum_le_sum
  intro j _
  split_ifs <;> simp [hp.1 j]

/-- Arbitrary finite public transcript J and raw guesses Z × Z, in Alice,
Bob order. Missing weight aborts. The transcript gains both seed and tag. -/
def verified (R : FiniteClassicalKernel X ((Z × Z) × J))
    (p : V → ℝ) (hp : ProbabilityWeights p) (v : V → Z → Tag) :
    FiniteClassicalKernel X ((Z × Z) × (J × V × Tag)) where
  weight i x := R.weight (i.1,i.2.1) x * verifyWeight p v i.1.1 i.1.2 i.2.2
  measurable _ := (R.measurable _).mul_const _
  nonneg i x := mul_nonneg (R.nonneg _ x) (by unfold verifyWeight; split <;> simp [hp.1])
  total_le_one x := by
    refine le_trans ?_ (R.total_le_one x)
    conv_lhs => rw [Fintype.sum_prod_type]
    conv_rhs => rw [Fintype.sum_prod_type]
    apply Finset.sum_le_sum
    intro ab _
    rw [Fintype.sum_prod_type]
    apply Finset.sum_le_sum
    intro j _
    dsimp only
    rw [← Finset.mul_sum]
    exact mul_le_of_le_one_right (R.nonneg _ _) (verify_le p hp v ab.1 ab.2)

variable [DecidableEq Z]

def errorWeight (i : (Z × Z) × J) : ℝ := if i.1.1 = i.1.2 then 0 else 1

end CVQKD.Discrete


