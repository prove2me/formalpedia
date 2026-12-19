-- Prove2me | Definitions.hex_a4.hex_eb.Def_CVQKD_TraceClass_Choi
-- name    : CVQKD_TraceClass_Choi
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:14:52.113778+00:00
-- url     : https://prove2.me/theorems/a4eba3ae-f006-5201-b705-b889962ef702
-- title:
--   CVQKD definitions for TraceClass / Choi
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.TraceClass.Choi` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Input-first Choi correspondence with finite input and arbitrary complete Hilbert output. Complete positivity is tested at every finite ancillary size. Specifically, it provides `CompletelyPositive`, `TracePreserving`, `amplification`, `amplification_choi_factorization`, `amplification_choi_vector`, `assemble`, `block_amplification`, `block_assemble`, `choiMap`, `choiMap_apply`, and 3 further auxiliary declarations (13 declarations in total).
--
--   Mathematically, these definitions belong to the Hermitian trace-class operators, positive cones, trace functionals, and trace-norm bridges layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.TraceClass.Choi` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/TraceClass/Choi.lean#L14-L109

import Definitions.hex_af.hex_b4.Def_CVQKD_TraceClass_Basic
import Definitions.hex_60.hex_d6.Def_CVQKD_TraceClass_Blocks
import Definitions.hex_3e.hex_4c.Def_CVQKD_TraceClass_LocalAction
import Definitions.hex_48.hex_50.Def_CVQKD_TraceClass_MarginalPositive
import Definitions.hex_64.hex_26.Def_CVQKD_TraceClass_PartialTrace
import Definitions.hex_0c.hex_da.Def_CVQKD_TraceClass_Sandwich

/-! Input-first Choi correspondence with finite input and arbitrary complete
Hilbert output. Complete positivity is tested at every finite ancillary size. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ENNReal ComplexOrder ComplexConjugate MatrixOrder Matrix.Norms.L2Operator
namespace CVQKD.TraceClass
open CVQKD.Operator ContinuousLinearMap Matrix
variable {I L F : Type*} [Fintype I] [Fintype L]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- Assemble a finite block matrix of actual trace-class F operators. -/
def assemble (M : Matrix I I (TC F)) : TC (Blocks I F) :=
  ∑ a, ∑ b, crossMap (insert a) (insert b) (M a b)

@[simp] theorem block_assemble (M : Matrix I I (TC F)) (a b : I) :
    block (assemble M) a b = M a b := by
  classical
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro f
  change (assemble M).val (insert b f) a = (M a b).val f
  simp only [assemble, Submodule.coe_sum, crossMap_val, _root_.sum_apply,
    ContinuousLinearMap.comp_apply, insert_adjoint, coord_apply, blocks_sum_apply, insert_apply]
  simp [apply_ite]

/-- Input-first contraction: no transpose or conjugation of X is inserted. -/
def choiMap (J : TC (Blocks I F)) : Matrix I I ℂ →ₗ[ℂ] TC F where
  toFun X := ∑ a, ∑ b, X a b • block J a b
  map_add' X Y := by simp [Matrix.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c X := by simp [Matrix.smul_apply, smul_smul, Finset.smul_sum]

@[simp] theorem choiMap_apply (J : TC (Blocks I F)) (X : Matrix I I ℂ) :
    choiMap J X = ∑ a, ∑ b, X a b • block J a b := rfl

/-- The actual finite ancillary amplification, assembled as operator blocks. -/
def amplification (R : Matrix I I ℂ →ₗ[ℂ] TC F) (X : Matrix (L × I) (L × I) ℂ) :
    TC (Blocks L F) := assemble (fun l m => R (fun a b => X (l, a) (m, b)))

omit [Fintype I] in
@[simp] theorem block_amplification (R : Matrix I I ℂ →ₗ[ℂ] TC F)
    (X : Matrix (L × I) (L × I) ℂ) (l m : L) :
    block (amplification R X) l m = R (fun a b => X (l,a) (m,b)) := block_assemble _ _ _

/-- Complete positivity on arbitrary finite ancillas, with an unrestricted
trace-class Hilbert-space output at every amplification. -/
def CompletelyPositive (R : Matrix I I ℂ →ₗ[ℂ] TC F) : Prop :=
  ∀ (L : Type) [Fintype L] [DecidableEq L] (X : Matrix (L × I) (L × I) ℂ),
    X.PosSemidef → (amplification R X).val.IsPositive

def TracePreserving (R : Matrix I I ℂ →ₗ[ℂ] TC F) : Prop :=
  ∀ X, trace (R X) = X.trace

theorem choiMap_trace (J : TC (Blocks I F)) (X : Matrix I I ℂ) :
    trace (choiMap J X) = ∑ a, ∑ b, X a b * marginal J a b := by
  simp [choiMap_apply, map_sum, map_smul, marginal_apply]

theorem choiMap_tracePreserving [DecidableEq I] (J : TC (Blocks I F)) (hJ : marginal J = 1) :
    TracePreserving (choiMap J) := by
  intro X
  rw [choiMap_trace, hJ]
  simp [Matrix.one_apply, Matrix.trace]

/-- Exact positive-square-root factorization of every finite amplification.
Only X is a finite matrix; the positive Choi operator J need not have finite rank. -/
theorem amplification_choi_factorization [DecidableEq I] [DecidableEq L]
    (J : TC (Blocks I F)) (B : Matrix (L × I) (L × I) ℂ) :
    amplification (choiMap J) (B * Bᴴ) =
      ∑ t, localCross (fun l a => B (l,a) t) (fun l a => B (l,a) t) J := by
  apply block_ext
  intro l m
  rw [block_amplification, choiMap_apply]
  simp only [block_sum, block_localCross, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Finset.sum_smul, RCLike.star_def]
  calc
    _ = ∑ a, ∑ t, ∑ b, (B (l,a) t * conj (B (m,b) t)) • block J a b := by
      apply Finset.sum_congr rfl
      intro a _
      exact Finset.sum_comm
    _ = _ := Finset.sum_comm

theorem choiMap_completelyPositive [DecidableEq I] (J : TC (Blocks I F)) (hJ : J.val.IsPositive) :
    CompletelyPositive (choiMap J) := by
  intro L _ _ X hX
  let B := CFC.sqrt X
  have hB : B * Bᴴ = X := by
    rw [(CFC.sqrt_nonneg X).posSemidef.isHermitian.eq]
    exact CFC.sqrt_mul_sqrt_self X hX.nonneg
  rw [← hB, amplification_choi_factorization]
  simp only [Submodule.coe_sum]
  exact isPositive_sum (T := fun t : L × I =>
      (localCross (fun l a => B (l,a) t) (fun l a => B (l,a) t) J).val)
    Finset.univ (fun t _ => localCross_positive _ J hJ)

/-- Literal vectorization is sent to the C sandwich of the input-first Choi
operator. This identity holds for every C and every trace-class J. -/
theorem amplification_choi_vector (J : TC (Blocks I F)) (C : Matrix I I ℂ) :
    amplification (choiMap J) (fun ab cd : I × I => C ab.1 ab.2 * conj (C cd.1 cd.2)) =
      localCross C C J := by
  apply block_ext
  intro l m
  rw [block_amplification, choiMap_apply, block_localCross]

end CVQKD.TraceClass


