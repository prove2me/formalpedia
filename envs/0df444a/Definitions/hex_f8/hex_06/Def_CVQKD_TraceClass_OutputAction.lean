-- Prove2me | Definitions.hex_f8.hex_06.Def_CVQKD_TraceClass_OutputAction
-- name    : CVQKD_TraceClass_OutputAction
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:16:09.913016+00:00
-- url     : https://prove2.me/theorems/f8069cb2-e409-5532-875c-7f63ccf83b44
-- title:
--   CVQKD definitions for TraceClass / OutputAction
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.TraceClass.OutputAction` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Specifically, it provides `FlagDiagonal`, `OutputFlagDiagonal`, `block_insertCross`, `block_outputCross`, `marginal_tag`, `onOutput`, `onOutput_adjoint`, `onOutput_apply`, `onOutput_insert`, `tag`, and 3 further auxiliary declarations (13 declarations in total).
--
--   Mathematically, these definitions belong to the Hermitian trace-class operators, positive cones, trace functionals, and trace-norm bridges layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.TraceClass.OutputAction` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/TraceClass/OutputAction.lean#L12-L90

import Definitions.hex_af.hex_b4.Def_CVQKD_TraceClass_Basic
import Definitions.hex_60.hex_d6.Def_CVQKD_TraceClass_Blocks
import Definitions.hex_a4.hex_eb.Def_CVQKD_TraceClass_Choi
import Definitions.hex_64.hex_26.Def_CVQKD_TraceClass_PartialTrace
import Definitions.hex_0c.hex_da.Def_CVQKD_TraceClass_Sandwich

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder ComplexConjugate
namespace CVQKD.TraceClass
open CVQKD.Operator ContinuousLinearMap
variable {I J E F : Type*} [Fintype I] [Fintype J]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- A bounded map acts on the Hilbert output in every finite-register entry. -/
def onOutput (A : E →L[ℂ] F) : Blocks I E →L[ℂ] Blocks I F :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : I => F)).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi (fun i => A ∘L coord i)

omit [Fintype I] [CompleteSpace E] [CompleteSpace F] in
@[simp] theorem onOutput_apply (A : E →L[ℂ] F) (v : Blocks I E) (i : I) :
    onOutput A v i = A (v i) := rfl

theorem onOutput_adjoint (A : E →L[ℂ] F) :
    (onOutput (I := I) A).adjoint = onOutput A.adjoint := by
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_right ℂ
  intro w
  rw [adjoint_inner_left]
  simp only [PiLp.inner_apply, onOutput_apply, adjoint_inner_left]

theorem onOutput_insert (A : E →L[ℂ] F) (i : I) (f : E) :
    onOutput A (insert i f) = insert i (A f) := by
  classical
  ext a
  by_cases h : a = i <;> simp [onOutput_apply, insert_apply, h]

theorem block_outputCross (A B : E →L[ℂ] F) (T : TC (Blocks I E)) (a b : I) :
    block (crossMap (onOutput A) (onOutput B) T) a b = crossMap A B (block T a b) := by
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro f
  simp only [block_apply, crossMap_val, comp_apply, onOutput_adjoint,
    onOutput_insert, onOutput_apply]

theorem block_insertCross [DecidableEq I] (a b i j : I) (T : TC F) :
    block (crossMap (insert a) (insert b) T) i j =
      if i = a then if j = b then T else 0 else 0 := by
  classical
  by_cases hi : i = a <;> by_cases hj : j = b
  all_goals
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro f
    simp [block_apply, crossMap_val, comp_apply, insert_adjoint, coord_apply, insert_apply, hi, hj, eq_comm]
  split_ifs <;> simp_all

theorem trace_insertSame (a : I) (T : TC F) : trace (crossMap (insert a) (insert a) T) = trace T := by
  classical
  rw [trace_eq_sum_block, Finset.sum_eq_single a]
  · rw [block_insertCross, if_pos rfl, if_pos rfl]
  · intro b _ hba
    rw [block_insertCross, if_neg hba, map_zero]
  · simp

/-- Attach a definite classical flag, retaining the entire E operator. -/
def tag (j : J) : TC (Blocks I E) →ₗ[ℂ] TC (Blocks I (Blocks J E)) :=
  crossMap (onOutput (insert (F := E) j)) (onOutput (insert (F := E) j))

theorem tag_positive (j : J) (T : TC (Blocks I E)) (hT : T.val.IsPositive) :
    (tag j T).val.IsPositive := hT.conj_adjoint (onOutput (I := I) (insert (F := E) j))

theorem marginal_tag (j : J) (T : TC (Blocks I E)) : marginal (tag j T) = marginal T := by
  ext a b
  change trace (block (crossMap (onOutput (insert j)) (onOutput (insert j)) T) a b) = _
  rw [block_outputCross, trace_insertSame]
  rfl

/-- A classical flag means every off-diagonal flag block vanishes. -/
def FlagDiagonal (T : TC (Blocks J E)) : Prop := ∀ j k, j ≠ k → block T j k = 0

def OutputFlagDiagonal (T : TC (Blocks I (Blocks J E))) : Prop :=
  ∀ a b, FlagDiagonal (block T a b)

theorem tag_flagDiagonal (j : J) (T : TC (Blocks I E)) : OutputFlagDiagonal (tag j T) := by
  classical
  intro a b k l hkl
  change block (block (crossMap (onOutput (insert j)) (onOutput (insert j)) T) a b) k l = 0
  rw [block_outputCross, block_insertCross]
  split_ifs with hk hl
  · exact (hkl (hk.trans hl.symm)).elim
  all_goals rfl

end CVQKD.TraceClass


