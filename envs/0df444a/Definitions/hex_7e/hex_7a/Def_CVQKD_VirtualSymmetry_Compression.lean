-- Prove2me | Definitions.hex_7e.hex_7a.Def_CVQKD_VirtualSymmetry_Compression
-- name    : CVQKD_VirtualSymmetry_Compression
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:21:15.152584+00:00
-- url     : https://prove2.me/theorems/7e7a87c1-0470-567e-962d-741559805dae
-- title:
--   CVQKD definitions for VirtualSymmetry / Compression
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.VirtualSymmetry.Compression` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Fixed isometric-copy compression. The discarded complement is sent to a fixed state, on all trace-class inputs and with every finite retained register. Specifically, it provides `compression`, `compression_apply`, `compression_positive`, `compression_trace`, `copyProjection`, `copyProjection_adjoint`, `copyProjection_idempotent`, `copyResidual`, `copyResidual_adjoint`, `copyResidual_comp_inclusion`, and 17 further auxiliary declarations (27 declarations in total).
--
--   Mathematically, these definitions belong to the virtual Gaussian symmetrization and passive symplectic/unitary invariance layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.VirtualSymmetry.Compression` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/VirtualSymmetry/Compression.lean#L19-L379

import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_44.hex_52.Def_CVQKD_Operator_PositiveTrace
import Definitions.hex_d2.hex_56.Def_CVQKD_Purification_CutoffAction
import Definitions.hex_73.hex_fd.Def_CVQKD_Purification_OccupationCutoff
import Definitions.hex_af.hex_b4.Def_CVQKD_TraceClass_Basic
import Definitions.hex_60.hex_d6.Def_CVQKD_TraceClass_Blocks
import Definitions.hex_ec.hex_3e.Def_CVQKD_TraceClass_Finite
import Definitions.hex_02.hex_37.Def_CVQKD_TraceClass_Isometry
import Definitions.hex_f8.hex_06.Def_CVQKD_TraceClass_OutputAction
import Definitions.hex_64.hex_26.Def_CVQKD_TraceClass_PartialTrace
import Definitions.hex_0c.hex_da.Def_CVQKD_TraceClass_Sandwich
import Definitions.hex_9d.hex_c3.Def_CVQKD_TraceClass_Tensor
import Definitions.hex_f5.hex_92.Def_CVQKD_TraceClass_TraceNormMap

/-! Fixed isometric-copy compression. The discarded complement is sent to a
fixed state, on all trace-class inputs and with every finite retained register. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder ComplexConjugate MatrixOrder Matrix.Norms.L2Operator
namespace CVQKD.VirtualSymmetry
open CVQKD.TraceClass CVQKD.Operator ContinuousLinearMap

variable {Q H : Type*}
  [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The fixed copied subspace projection. -/
def copyProjection (i : Q →ₗᵢ[ℂ] H) : H →L[ℂ] H :=
  i.toContinuousLinearMap ∘L i.toContinuousLinearMap.adjoint

/-- Its orthogonal complement; this never depends on an attack's Schmidt support. -/
def copyResidual (i : Q →ₗᵢ[ℂ] H) : H →L[ℂ] H := 1 - copyProjection i

@[simp] theorem copyProjection_adjoint (i : Q →ₗᵢ[ℂ] H) :
    (copyProjection i).adjoint = copyProjection i := by
  simp [copyProjection, adjoint_comp]

@[simp] theorem copyProjection_idempotent (i : Q →ₗᵢ[ℂ] H) :
    copyProjection i ∘L copyProjection i = copyProjection i := by
  change i.toContinuousLinearMap ∘L
    (i.toContinuousLinearMap.adjoint ∘L i.toContinuousLinearMap) ∘L
      i.toContinuousLinearMap.adjoint = _
  rw [i.adjoint_comp_self]
  ext x
  rfl

@[simp] theorem copyResidual_adjoint (i : Q →ₗᵢ[ℂ] H) :
    (copyResidual i).adjoint = copyResidual i := by simp [copyResidual]

@[simp] theorem copyResidual_comp_inclusion (i : Q →ₗᵢ[ℂ] H) :
    copyResidual i ∘L i.toContinuousLinearMap = 0 := by
  simp only [copyResidual, sub_comp, copyProjection, comp_assoc, i.adjoint_comp_self]
  ext x
  simp

@[simp] theorem copyResidual_comp_projection (i : Q →ₗᵢ[ℂ] H) :
    copyResidual i ∘L copyProjection i = 0 := by
  simp only [copyResidual, sub_comp, copyProjection_idempotent]
  ext x
  simp

@[simp] theorem copyResidual_idempotent (i : Q →ₗᵢ[ℂ] H) :
    copyResidual i ∘L copyResidual i = copyResidual i := by
  conv_lhs => rhs; rw [copyResidual]
  rw [comp_sub, copyResidual_comp_projection, sub_zero]
  ext x
  rfl

@[simp] theorem inclusion_adjoint_comp_residual (i : Q →ₗᵢ[ℂ] H) :
    i.toContinuousLinearMap.adjoint ∘L copyResidual i = 0 := by
  have h := congrArg ContinuousLinearMap.adjoint (copyResidual_comp_inclusion i)
  simpa only [adjoint_comp, copyResidual_adjoint, map_zero] using h

 theorem split_completeness (i : Q →ₗᵢ[ℂ] H) :
    (copyProjection i).adjoint ∘L copyProjection i +
      (copyResidual i).adjoint ∘L copyResidual i = 1 := by
  rw [copyProjection_adjoint, copyResidual_adjoint, copyProjection_idempotent]
  simp only [copyResidual, comp_sub, sub_comp, copyProjection_idempotent]
  ext x
  simp only [add_apply, sub_apply, comp_apply, one_apply_eq_self]
  abel

 def copySplitMap (i : Q →ₗᵢ[ℂ] H) : H →L[ℂ] Blocks (Fin 2) H :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 2 => H)).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi ![copyProjection i, copyResidual i]

 theorem copySplitMap_inner (i : Q →ₗᵢ[ℂ] H) (x y : H) :
    inner ℂ (copySplitMap i x) (copySplitMap i y) = inner ℂ x y := by
  change (∑ j : Fin 2, inner ℂ ((![copyProjection i, copyResidual i] j) x)
    ((![copyProjection i, copyResidual i] j) y)) = _
  rw [Fin.sum_univ_two]
  change inner ℂ (copyProjection i x) (copyProjection i y) +
    inner ℂ (copyResidual i x) (copyResidual i y) = _
  rw [← adjoint_inner_right, ← adjoint_inner_right, ← inner_add_right]
  change inner ℂ x (((copyProjection i).adjoint ∘L copyProjection i +
    (copyResidual i).adjoint ∘L copyResidual i) y) = _
  rw [split_completeness]
  rfl

 def copySplitIsometry (i : Q →ₗᵢ[ℂ] H) : H →ₗᵢ[ℂ] Blocks (Fin 2) H :=
  (copySplitMap i).toLinearMap.isometryOfInner (copySplitMap_inner i)

 theorem copySplit_block (i : Q →ₗᵢ[ℂ] H) (T : TC H) (j : Fin 2) :
    block (crossMap (copySplitIsometry i).toContinuousLinearMap
      (copySplitIsometry i).toContinuousLinearMap T) j j =
      crossMap (![copyProjection i, copyResidual i] j)
        (![copyProjection i, copyResidual i] j) T := by
  change crossMap (coord (F := H) j) (coord (F := H) j) (crossMap _ _ T) = _
  rw [crossMap_comp]
  rfl

/-- Exact complementary trace splitting, for arbitrary complex trace-class T. -/
theorem copy_trace_split (i : Q →ₗᵢ[ℂ] H) (T : TC H) :
    trace (crossMap i.toContinuousLinearMap.adjoint i.toContinuousLinearMap.adjoint T) +
      trace (crossMap (copyResidual i) (copyResidual i) T) = trace T := by
  have h := trace_isometry (copySplitIsometry i) T
  rw [trace_eq_sum_block, Fin.sum_univ_two, copySplit_block, copySplit_block] at h
  have hfirst := trace_isometry i
    (crossMap i.toContinuousLinearMap.adjoint i.toContinuousLinearMap.adjoint T)
  rw [crossMap_comp] at hfirst
  change trace (crossMap (copyProjection i) (copyProjection i) T) = _ at hfirst
  simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, hfirst] using h

/-- Full complex-linear channel: the entire orthogonal complement is replaced
by ζ, without dividing by a state trace or a passing probability. -/
def compression (i : Q →ₗᵢ[ℂ] H) (ζ : TC Q) : TC H →ₗ[ℂ] TC Q :=
  crossMap i.toContinuousLinearMap.adjoint i.toContinuousLinearMap.adjoint +
    (trace.comp (crossMap (copyResidual i) (copyResidual i))).smulRight ζ

@[simp] theorem compression_apply (i : Q →ₗᵢ[ℂ] H) (ζ : TC Q) (T : TC H) :
    compression i ζ T =
      crossMap i.toContinuousLinearMap.adjoint i.toContinuousLinearMap.adjoint T +
        trace (crossMap (copyResidual i) (copyResidual i) T) • ζ := rfl

theorem compression_trace (i : Q →ₗᵢ[ℂ] H) (ζ : TC Q) (hζ : trace ζ = 1) (T : TC H) :
    trace (compression i ζ T) = trace T := by
  rw [compression_apply, map_add, map_smul, hζ]
  simpa only [smul_eq_mul, mul_one] using copy_trace_split i T

theorem compression_positive (i : Q →ₗᵢ[ℂ] H) (ζ : TC Q) (hζ : ζ.val.IsPositive)
    (T : TC H) (hT : T.val.IsPositive) : (compression i ζ T).val.IsPositive := by
  have hr : (crossMap (copyResidual i) (copyResidual i) T).val.IsPositive :=
    hT.conj_adjoint (copyResidual i)
  rw [compression_apply, Submodule.coe_add, Submodule.coe_smul, trace_positive _ hr]
  apply (hT.conj_adjoint i.toContinuousLinearMap.adjoint).add
  apply hζ.smul_of_nonneg
  exact_mod_cast ENNReal.toReal_nonneg

section Photon
open CVQKD.Fock CVQKD.Purification
variable (M : Type*) [Fintype M] [DecidableEq M] (K : ℕ)

/-- The vacuum coordinate in the fixed canonical photon space Q_K. -/
def cutoffVacuum : EuclideanSpace ℂ (CutoffIndex M K) :=
  EuclideanSpace.basisFun (CutoffIndex M K) ℂ ⟨0, by simp⟩

omit [DecidableEq M] in
theorem cutoffVacuum_norm : ‖cutoffVacuum M K‖ = 1 :=
  (EuclideanSpace.basisFun (CutoffIndex M K) ℂ).orthonormal.norm_eq_one _

/-- The one fixed replacement state, independent of the attack and component. -/
def cutoffVacuumState : TC (EuclideanSpace ℂ (CutoffIndex M K)) :=
  rankOneTC (cutoffVacuum M K) (cutoffVacuum M K)

omit [DecidableEq M] in
theorem cutoffVacuumState_positive : (cutoffVacuumState M K).val.IsPositive :=
  InnerProductSpace.isPositive_rankOne_self _

omit [DecidableEq M] in
theorem cutoffVacuumState_trace : trace (cutoffVacuumState M K) = 1 := by
  rw [cutoffVacuumState, trace_rankOneTC, inner_self_eq_norm_sq_to_K, cutoffVacuum_norm]
  norm_num

/-- Actual fixed photon compression on all full Fock-space trace-class inputs. -/
def photonCompression : TC (Space M) →ₗ[ℂ] TC (EuclideanSpace ℂ (CutoffIndex M K)) :=
  compression (cutoffInclude M K) (cutoffVacuumState M K)

theorem photonCompression_positive (T : TC (Space M)) (hT : T.val.IsPositive) :
    (photonCompression M K T).val.IsPositive :=
  compression_positive _ _ (cutoffVacuumState_positive M K) T hT

theorem photonCompression_trace (T : TC (Space M)) :
    trace (photonCompression M K T) = trace T :=
  compression_trace _ _ (cutoffVacuumState_trace M K) T

end Photon
end CVQKD.VirtualSymmetry


