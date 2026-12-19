-- Prove2me | Definitions.hex_9a.hex_a1.Def_CVQKD_Purification_FlagClassical
-- name    : CVQKD_Purification_FlagClassical
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:17:35.645716+00:00
-- url     : https://prove2.me/theorems/9aa10e34-bcdc-5f3f-ae25-37fece3b6622
-- title:
--   CVQKD definitions for Purification / FlagClassical
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Purification.FlagClassical` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Specifically, it provides `choiMap_flagDiagonal`, `flagDiagonalSubmodule`, `flagFallback`, `flagFallback_diagonal`, `flagFallback_positive`, `flagFallback_trace`, `localCross_flagDiagonal`, `outputFlagDiagonalSubmodule`, `recovery_flagDiagonal`, `tensorTC_flagDiagonal` (10 declarations in total).
--
--   Mathematically, these definitions belong to the purification, Haar twirling, and completely positive map constructions layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Purification.FlagClassical` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Purification/FlagClassical.lean#L12-L84

import Definitions.hex_dc.hex_bc.Def_CVQKD_Purification_Recovery
import Definitions.hex_84.hex_07.Def_CVQKD_Purification_SupportInverse
import Definitions.hex_89.hex_a1.Def_CVQKD_Purification_Vectorization
import Definitions.hex_af.hex_b4.Def_CVQKD_TraceClass_Basic
import Definitions.hex_60.hex_d6.Def_CVQKD_TraceClass_Blocks
import Definitions.hex_a4.hex_eb.Def_CVQKD_TraceClass_Choi
import Definitions.hex_ec.hex_3e.Def_CVQKD_TraceClass_Finite
import Definitions.hex_3e.hex_4c.Def_CVQKD_TraceClass_LocalAction
import Definitions.hex_f8.hex_06.Def_CVQKD_TraceClass_OutputAction
import Definitions.hex_64.hex_26.Def_CVQKD_TraceClass_PartialTrace
import Definitions.hex_0c.hex_da.Def_CVQKD_TraceClass_Sandwich
import Definitions.hex_9d.hex_c3.Def_CVQKD_TraceClass_Tensor

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace CVQKD.Purification
open CVQKD.TraceClass Matrix
variable {I J E : Type*} [Fintype I] [Fintype J]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

def flagDiagonalSubmodule : Submodule ℂ (TC (Blocks J E)) where
  carrier := FlagDiagonal
  zero_mem' := by intro j k _; exact map_zero (crossMap (coord (F := E) j) (coord (F := E) k))
  add_mem' := by
    intro T S hT hS j k hjk
    rw [block_add, hT j k hjk, hS j k hjk, add_zero]
  smul_mem' := by
    intro c T hT j k hjk
    rw [block_smul, hT j k hjk]
    apply Subtype.ext
    exact smul_zero c

def outputFlagDiagonalSubmodule : Submodule ℂ (TC (Blocks I (Blocks J E))) where
  carrier := OutputFlagDiagonal
  zero_mem' := by
    intro a b
    change block 0 a b ∈ flagDiagonalSubmodule
    rw [show block (0 : TC (Blocks I (Blocks J E))) a b = 0 from
      map_zero (crossMap (coord (F := Blocks J E) a) (coord (F := Blocks J E) b))]
    exact Submodule.zero_mem _
  add_mem' := by
    intro T S hT hS a b
    rw [block_add]
    exact flagDiagonalSubmodule.add_mem (hT a b) (hS a b)
  smul_mem' := by
    intro c T hT a b
    rw [block_smul]
    exact flagDiagonalSubmodule.smul_mem c (hT a b)

theorem localCross_flagDiagonal (A B : Matrix I I ℂ) (T : TC (Blocks I (Blocks J E)))
    (hT : OutputFlagDiagonal T) : OutputFlagDiagonal (localCross A B T) := by
  intro l m
  rw [block_localCross]
  exact flagDiagonalSubmodule.sum_mem (fun a _ => flagDiagonalSubmodule.sum_mem
    (fun b _ => flagDiagonalSubmodule.smul_mem _ (hT a b)))

theorem tensorTC_flagDiagonal (A : Matrix I I ℂ) (zeta : TC (Blocks J E)) (hz : FlagDiagonal zeta) :
    OutputFlagDiagonal (tensorTC A zeta) := by
  intro a b
  rw [block_tensorTC]
  exact flagDiagonalSubmodule.smul_mem _ hz

theorem choiMap_flagDiagonal (T : TC (Blocks I (Blocks J E))) (hT : OutputFlagDiagonal T)
    (X : Matrix I I ℂ) : FlagDiagonal (choiMap T X) := by
  rw [choiMap_apply]
  exact flagDiagonalSubmodule.sum_mem (fun a _ => flagDiagonalSubmodule.sum_mem
    (fun b _ => flagDiagonalSubmodule.smul_mem _ (hT a b)))

theorem recovery_flagDiagonal [DecidableEq I] (sigma : TC (Blocks I (Blocks J E)))
    (hs : OutputFlagDiagonal sigma) (zeta : TC (Blocks J E)) (hz : FlagDiagonal zeta)
    (X : Matrix I I ℂ) : FlagDiagonal (recoveryMatrixMap sigma zeta X) := by
  apply choiMap_flagDiagonal
  exact outputFlagDiagonalSubmodule.add_mem (localCross_flagDiagonal _ _ sigma hs)
    (tensorTC_flagDiagonal _ zeta hz)

/-- A definite flag-basis fallback, used on every unused Schmidt direction. -/
def flagFallback (j : J) (e : E) : TC (Blocks J E) :=
  crossMap (TraceClass.insert (F := E) j) (TraceClass.insert (F := E) j) (rankOneTC e e)

theorem flagFallback_positive (j : J) (e : E) : (flagFallback j e).val.IsPositive :=
  (InnerProductSpace.isPositive_rankOne_self e).conj_adjoint (TraceClass.insert (F := E) j)

theorem flagFallback_trace (j : J) (e : E) (he : ‖e‖ = 1) : trace (flagFallback j e) = 1 := by
  rw [flagFallback, trace_insertSame, trace_rankOneTC, inner_self_eq_norm_sq_to_K, he]
  norm_num

theorem flagFallback_diagonal (j : J) (e : E) : FlagDiagonal (flagFallback j e) := by
  classical
  intro a b hab
  rw [flagFallback, block_insertCross]
  split_ifs with ha hb
  · exact (hab (ha.trans hb.symm)).elim
  all_goals rfl

end CVQKD.Purification


