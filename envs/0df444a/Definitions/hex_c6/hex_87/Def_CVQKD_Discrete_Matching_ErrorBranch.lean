-- Prove2me | Definitions.hex_c6.hex_87.Def_CVQKD_Discrete_Matching_ErrorBranch
-- name    : CVQKD_Discrete_Matching_ErrorBranch
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:14:54.989487+00:00
-- url     : https://prove2.me/theorems/c68752cd-464f-5056-a8b8-2502c990c6dc
-- title:
--   CVQKD definitions for Discrete / Matching / ErrorBranch
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Discrete.Matching.ErrorBranch` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Specifically, it provides `block_marginal_le`, `ideal_distance`, `matching` (3 declarations in total).
--
--   Mathematically, these definitions belong to the reconciliation coding, Bob's pretest, Alice's certification, cell decompositions, and leakage accounting layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Discrete.Matching.ErrorBranch` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Matching/ErrorBranch.lean#L18-L50

import Definitions.hex_91.hex_7b.Def_CVQKD_Discrete_Protocol_JointFilter
import Definitions.hex_4c.hex_82.Def_CVQKD_Discrete_Protocol_Security
import Definitions.hex_da.hex_9a.Def_CVQKD_Parallel_Extraction_Blocks
import Definitions.hex_44.hex_87.Def_CVQKD_Security_FiniteKeys
import Definitions.hex_60.hex_d6.Def_CVQKD_TraceClass_Blocks
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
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

/-- The diagonal raw branch is a proof device. No comparison of the
private strings is added to the protocol. -/
def matching (ρ : Z × Z → HermitianTC E) := copyKey (fun z => ρ (z,z))

omit [SeparableSpace E] [DecidableEq Key] [Nonempty Key] in
theorem block_marginal_le (ρ σ : Key × Key → HermitianTC E) :
    blockNorm (fun b => bobMarginal ρ b - bobMarginal σ b) ≤
      blockNorm (fun i => ρ i - σ i) := by
  unfold blockNorm bobMarginal
  simp_rw [← Finset.sum_sub_distrib]
  rw [Fintype.sum_prod_type, Finset.sum_comm (f := fun a b => ‖ρ (a,b) - σ (a,b)‖)]
  exact Finset.sum_le_sum (fun _ _ => norm_sum_le _ _)

omit [SeparableSpace E] in
theorem ideal_distance (ρ σ : Key × Key → HermitianTC E) :
    ‖diagonalAssembly (correlatedIdeal ρ) - diagonalAssembly (correlatedIdeal σ)‖ ≤
      blockNorm (fun i => ρ i - σ i) := by
  rw [← diagonalAssembly_sub,correlatedIdeal,correlatedIdeal,← copyKey_sub,
    copyKey_norm,← uniformKey_sub,diagonalAssembly_norm]
  exact (uniformKey_blockNorm_le _).trans (block_marginal_le ρ σ)

end CVQKD.Discrete


