-- Prove2me | Definitions.hex_c9.hex_36.Def_CVQKD_Purification_Flagged
-- name    : CVQKD_Purification_Flagged
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:23:09.568516+00:00
-- url     : https://prove2.me/theorems/c9361e70-dea7-5c72-9c12-d267edcf5cf8
-- title:
--   CVQKD definitions for Purification / Flagged
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Purification.Flagged` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Specifically, it provides `finiteFlagged`, `finiteFlagged_classical`, `finiteFlagged_marginal`, `finiteFlagged_positive`, `flaggedRecovery`, `flaggedRecovery_spec` (6 declarations in total).
--
--   Mathematically, these definitions belong to the purification, Haar twirling, and completely positive map constructions layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Purification.Flagged` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Purification/Flagged.lean#L13-L70

import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_e6.hex_b8.Def_CVQKD_Purification_CanonicalVector
import Definitions.hex_c8.hex_ce.Def_CVQKD_Purification_FiniteEnsemble
import Definitions.hex_9a.hex_a1.Def_CVQKD_Purification_FlagClassical
import Definitions.hex_73.hex_fd.Def_CVQKD_Purification_OccupationCutoff
import Definitions.hex_dc.hex_bc.Def_CVQKD_Purification_Recovery
import Definitions.hex_89.hex_a1.Def_CVQKD_Purification_Vectorization
import Definitions.hex_af.hex_b4.Def_CVQKD_TraceClass_Basic
import Definitions.hex_60.hex_d6.Def_CVQKD_TraceClass_Blocks
import Definitions.hex_a4.hex_eb.Def_CVQKD_TraceClass_Choi
import Definitions.hex_3e.hex_4c.Def_CVQKD_TraceClass_LocalAction
import Definitions.hex_f8.hex_06.Def_CVQKD_TraceClass_OutputAction
import Definitions.hex_64.hex_26.Def_CVQKD_TraceClass_PartialTrace
import Definitions.hex_9d.hex_c3.Def_CVQKD_TraceClass_Tensor
import Mathlib.Data.Matrix.Basis

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace CVQKD.Purification
open CVQKD.TraceClass Matrix
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Exact finite flagged extension of the one fixed channel ensemble. E is
an arbitrary complete Hilbert space and the input may have infinite rank. -/
def finiteFlagged (n K : ℕ) (rho : TC (Blocks (ABIndex n K) E)) :
    TC (Blocks (ABIndex n K) (Blocks (Flag n K) E)) :=
  ∑ j : Flag n K, ((fixedEnsemble n K).weight j : ℂ) •
    tag j (localCross (ensembleMatrix n K j) (ensembleMatrix n K j) rho)

theorem finiteFlagged_marginal (n K : ℕ) (rho : TC (Blocks (ABIndex n K) E)) :
    marginal (finiteFlagged n K rho) = physicalTwirl n K (marginal rho) := by
  simp only [finiteFlagged, map_sum, map_smul, marginal_tag, marginal_localCross]
  exact (fixedEnsemble_channel n K _).symm

theorem finiteFlagged_positive (n K : ℕ) (rho : TC (Blocks (ABIndex n K) E))
    (hr : rho.val.IsPositive) : (finiteFlagged n K rho).val.IsPositive := by
  have hj (j : Flag n K) :
      (((fixedEnsemble n K).weight j : ℂ) •
        (tag j (localCross (ensembleMatrix n K j) (ensembleMatrix n K j) rho)).val).IsPositive :=
    (tag_positive j _ (localCross_positive _ rho hr)).smul_of_nonneg
      (by exact_mod_cast (fixedEnsemble n K).weight_nonneg j)
  simp only [finiteFlagged, Submodule.coe_sum, Submodule.coe_smul]
  exact ContinuousLinearMap.isPositive_sum _ (fun j _ => hj j)

theorem finiteFlagged_classical (n K : ℕ) (rho : TC (Blocks (ABIndex n K) E)) :
    OutputFlagDiagonal (finiteFlagged n K rho) := by
  exact outputFlagDiagonalSubmodule.sum_mem (fun j _ =>
    outputFlagDiagonalSubmodule.smul_mem _ (tag_flagDiagonal j _))

def flaggedRecovery (n K : ℕ) (rho : TC (Blocks (ABIndex n K) E)) (e0 : E) :
    Matrix (ABIndex n K) (ABIndex n K) ℂ →ₗ[ℂ] TC (Blocks (Flag n K) E) :=
  recoveryMatrixMap (finiteFlagged n K rho) (flagFallback (fallbackFlag n K) e0)

/-- Complete flagged canonical recovery for arbitrary mixed trace-class E.
The output flag is classical for every source input, including off-support inputs. -/
theorem flaggedRecovery_spec (n K : ℕ) (rho : TC (Blocks (ABIndex n K) E))
    (hr : rho.val.IsPositive) (e0 : E) (he0 : ‖e0‖ = 1) :
    CompletelyPositive (flaggedRecovery n K rho e0) ∧
    TracePreserving (flaggedRecovery n K rho e0) ∧
    (∀ X, FlagDiagonal (flaggedRecovery n K rho e0 X)) ∧
    amplification (flaggedRecovery n K rho e0)
      (vecRankOne (canonicalMatrix (physicalTwirl n K (marginal rho)))) = finiteFlagged n K rho := by
  have hs := finiteFlagged_positive n K rho hr
  refine ⟨recoveryMatrixMap_cp _ hs _ (flagFallback_positive _ _),
    recoveryMatrixMap_tp _ hs _ (flagFallback_trace _ _ he0), ?_, ?_⟩
  · intro X
    exact recovery_flagDiagonal _ (finiteFlagged_classical n K rho) _ (flagFallback_diagonal _ _) X
  · have h := recovery_canonical (finiteFlagged n K rho) hs (flagFallback (fallbackFlag n K) e0)
    rwa [finiteFlagged_marginal] at h

end CVQKD.Purification


