-- Prove2me | Definitions.hex_bd.hex_29.Def_CVQKD_Discrete_Matching_Matched
-- name    : CVQKD_Discrete_Matching_Matched
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:15:12.269647+00:00
-- url     : https://prove2.me/theorems/bd2949c3-5274-5b43-b53c-b0654db1e1c0
-- title:
--   CVQKD definitions for Discrete / Matching / Matched
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Discrete.Matching.Matched` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Specifically, it provides `correctR`, `correctRaw`, `correctRaw_eq` (3 declarations in total).
--
--   Mathematically, these definitions belong to the reconciliation coding, Bob's pretest, Alice's certification, cell decompositions, and leakage accounting layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Discrete.Matching.Matched` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Matching/Matched.lean#L22-L43

import Definitions.hex_c6.hex_87.Def_CVQKD_Discrete_Matching_ErrorBranch
import Definitions.hex_d9.hex_59.Def_CVQKD_Discrete_Matching_FullData
import Definitions.hex_b9.hex_fc.Def_CVQKD_Discrete_Protocol_Raw
import Definitions.hex_4b.hex_d3.Def_CVQKD_Parallel_Reconciliation_PrehashKernel
import Definitions.hex_44.hex_87.Def_CVQKD_Security_FiniteKeys
import Definitions.hex_60.hex_d6.Def_CVQKD_TraceClass_Blocks
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_18.hex_68.Def_CVQKD_TraceClass_TraceNormBlocks

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
open scoped BigOperators ComplexOrder Classical ENNReal
open MeasureTheory Filter TopologicalSpace CVQKD.Security
open CVQKD.Parallel.Extraction CVQKD.Parallel.Reconciliation
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC
namespace CVQKD.Discrete

variable {Z J V Tag Key F A E : Type*} [Fintype Z] [Fintype J] [Fintype V] [Fintype Tag]
  [Fintype Key] [Fintype F] [Fintype A] [DecidableEq Tag] [DecidableEq Key] [Nonempty Key]
  [DecidableEq Z] [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [SeparableSpace E]
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (R : FiniteClassicalKernel X ((Z × Z) × J))

def correctR : FiniteClassicalKernel X (Z × J) where
  weight i := R.weight ((i.1,i.1),i.2)
  measurable i := R.measurable _
  nonneg i := R.nonneg _
  total_le_one x := by
    refine le_trans ?_ (R.total_le_one x)
    simp only [Fintype.sum_prod_type]
    apply Finset.sum_le_sum
    intro a _
    exact Finset.single_le_sum (f := fun b => ∑ j, R.weight ((a,b),j) x)
      (fun i _ => Finset.sum_nonneg fun j _ => R.nonneg _ x) (Finset.mem_univ a)

def correctRaw (μ : Measure X) (f : X → HermitianTC E) (z : Z) :=
  diagonalAssembly (fun j => (correctR R).mapDensity f μ (z,j))

omit [SeparableSpace E] in
theorem correctRaw_eq (μ : Measure X) (f : X → HermitianTC E) :
    bobMarginal (matching (rawPair R μ f)) = correctRaw R μ f := by
  funext z
  simp only [bobMarginal, matching,copyKey,Finset.sum_ite_eq',
    Finset.mem_univ,if_true]
  rfl

end CVQKD.Discrete


