-- Prove2me | Definitions.hex_18.hex_68.Def_CVQKD_TraceClass_TraceNormBlocks
-- name    : CVQKD_TraceClass_TraceNormBlocks
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:16:56.778964+00:00
-- url     : https://prove2.me/theorems/18682f02-bd76-5caf-9237-2867b7b4990a
-- title:
--   CVQKD definitions for TraceClass / TraceNormBlocks
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.TraceClass.TraceNormBlocks` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Actual trace norm of finite classical flag blocks, with arbitrary Hilbert entries. All sums are finite and no completeness in operator norm is asserted. Specifically, it provides `block_diagonalAssembly`, `diagonalAssembly`, `diagonalAssemblyCLM`, `diagonalAssemblyCLM_apply`, `diagonalAssembly_norm`, `diagonalAssembly_positive`, `diagonalAssembly_sub`, `diagonalAssembly_trace`, `diagonalBlock`, `diagonalBlock_diagonalAssembly`, and 5 further auxiliary declarations (15 declarations in total).
--
--   Mathematically, these definitions belong to the Hermitian trace-class operators, positive cones, trace functionals, and trace-norm bridges layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.TraceClass.TraceNormBlocks` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/TraceClass/TraceNormBlocks.lean#L14-L131

import Definitions.hex_af.hex_b4.Def_CVQKD_TraceClass_Basic
import Definitions.hex_60.hex_d6.Def_CVQKD_TraceClass_Blocks
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_f8.hex_06.Def_CVQKD_TraceClass_OutputAction
import Definitions.hex_64.hex_26.Def_CVQKD_TraceClass_PartialTrace
import Definitions.hex_0c.hex_da.Def_CVQKD_TraceClass_Sandwich
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_f5.hex_92.Def_CVQKD_TraceClass_TraceNormMap

/-! Actual trace norm of finite classical flag blocks, with arbitrary Hilbert
entries. All sums are finite and no completeness in operator norm is asserted. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder ComplexConjugate Classical
namespace CVQKD.TraceClass.HermitianTC
open CVQKD.Operator ContinuousLinearMap
variable {J E : Type*} [Fintype J]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

def diagonalBlock (j : J) : HermitianTC (Blocks J E) →L[ℝ] HermitianTC E :=
  sandwichCLM (coord j)

@[simp] theorem diagonalBlock_toTC (j : J) (T : HermitianTC (Blocks J E)) :
    toTC (diagonalBlock j T) = block (toTC T) j j := rfl

theorem diagonalBlock_positive (j : J) {T : HermitianTC (Blocks J E)} (hT : Positive T) :
    Positive (diagonalBlock j T) := by
  change (block (toTC T) j j).val.IsPositive
  exact hT.conj_adjoint (coord j)

 def blockInsertIsometry (j : J) : E →ₗᵢ[ℂ] Blocks J E :=
  (TraceClass.insert j).toLinearMap.isometryOfInner (fun e f => by
    classical
    simp [insert_apply])

 theorem blockInsertIsometry_clm (j : J) :
    (blockInsertIsometry (E := E) j).toContinuousLinearMap = TraceClass.insert j := rfl

/-- Assemble actual operators in definite classical flag blocks. -/
def diagonalAssembly (T : J → HermitianTC E) : HermitianTC (Blocks J E) :=
  ∑ j, sandwichMap (TraceClass.insert j) (T j)

def diagonalAssemblyCLM : (J → HermitianTC E) →L[ℝ] HermitianTC (Blocks J E) :=
  ∑ j : J, (sandwichCLM (TraceClass.insert j)).comp (ContinuousLinearMap.proj j)

@[simp] theorem diagonalAssemblyCLM_apply (T : J → HermitianTC E) :
    diagonalAssemblyCLM T = diagonalAssembly T := by
  simp only [diagonalAssemblyCLM, _root_.sum_apply, comp_apply,
    ContinuousLinearMap.proj_apply]
  rfl

@[simp] theorem diagonalAssembly_sub (T S : J → HermitianTC E) :
    diagonalAssembly (fun j => T j - S j) = diagonalAssembly T - diagonalAssembly S := by
  simp only [diagonalAssembly, map_sub, Finset.sum_sub_distrib]

@[simp] theorem block_diagonalAssembly (T : J → HermitianTC E) (a b : J) :
    block (toTC (diagonalAssembly T)) a b = if a = b then toTC (T a) else 0 := by
  classical
  simp only [diagonalAssembly, map_sum, sandwichMap, liftPositive_toTC, block_sum]
  simp [block_insertCross, eq_comm]

@[simp] theorem diagonalBlock_diagonalAssembly (T : J → HermitianTC E) (j : J) :
    diagonalBlock j (diagonalAssembly T) = T j := by
  apply operator_injective
  change (block (toTC (diagonalAssembly T)) j j).val = (toTC (T j)).val
  rw [block_diagonalAssembly, if_pos rfl]

theorem diagonalAssembly_positive (T : J → HermitianTC E) (hT : ∀ j, Positive (T j)) :
    Positive (diagonalAssembly T) := by
  unfold diagonalAssembly Positive
  rw [map_sum]
  exact isPositive_sum Finset.univ (fun j _ => sandwichMap_positive _ (hT j))

theorem realTrace_eq_sum_diagonalBlock (T : HermitianTC (Blocks J E)) :
    realTrace T = ∑ j, realTrace (diagonalBlock j T) := by
  have h := congrArg Complex.re (trace_eq_sum_block (toTC T))
  change (trace (toTC T)).re = ∑ j, (trace (toTC (diagonalBlock j T))).re
  simp only [diagonalBlock_toTC]
  simpa only [Complex.re_sum] using h

@[simp] theorem diagonalAssembly_trace (T : J → HermitianTC E) :
    realTrace (diagonalAssembly T) = ∑ j, realTrace (T j) := by
  rw [realTrace_eq_sum_diagonalBlock]
  simp only [diagonalBlock_diagonalAssembly]

/-- Exact additive trace norm of classical blocks, without a flag factor. -/
@[simp] theorem diagonalAssembly_norm (T : J → HermitianTC E) :
    ‖diagonalAssembly T‖ = ∑ j, ‖T j‖ := by
  apply le_antisymm
  · calc
      _ ≤ ∑ j, ‖sandwichMap (TraceClass.insert j) (T j)‖ := by
        change ‖∑ j, sandwichMap (TraceClass.insert j) (T j)‖ ≤ _
        exact norm_sum_le _ _
      _ = _ := by
        apply Finset.sum_congr rfl
        intro j _
        have h := sandwichMap_isometry_norm (blockInsertIsometry j) (T j)
        rw [blockInsertIsometry_clm] at h
        exact h
  · apply le_traceNorm
    intro A B hA hB hT
    have hj (j : J) : ‖T j‖ ≤
        realTrace (diagonalBlock j A) + realTrace (diagonalBlock j B) := by
      apply traceNorm_le_decomposition (diagonalBlock_positive j hA) (diagonalBlock_positive j hB)
      rw [← map_sub, ← hT, diagonalBlock_diagonalAssembly]
    calc
      _ ≤ ∑ j, (realTrace (diagonalBlock j A) + realTrace (diagonalBlock j B)) :=
        Finset.sum_le_sum (fun j _ => hj j)
      _ = _ := by rw [Finset.sum_add_distrib, ← realTrace_eq_sum_diagonalBlock,
        ← realTrace_eq_sum_diagonalBlock]

end CVQKD.TraceClass.HermitianTC


