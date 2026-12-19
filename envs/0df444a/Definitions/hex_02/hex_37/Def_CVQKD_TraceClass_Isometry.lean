-- Prove2me | Definitions.hex_02.hex_37.Def_CVQKD_TraceClass_Isometry
-- name    : CVQKD_TraceClass_Isometry
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:09:04.011175+00:00
-- url     : https://prove2.me/theorems/02372fd2-27cf-5f4f-976f-4adb5c10a04d
-- title:
--   CVQKD definitions for TraceClass / Isometry
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.TraceClass.Isometry` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Specifically, it provides `contraction_positiveTrace_le`, `crossMap_comp`, `crossMap_one`, `crossMap_rankOne`, `isometry_norm_le`, `isometry_positiveTrace`, `trace_isometry` (7 declarations in total).
--
--   Mathematically, these definitions belong to the Hermitian trace-class operators, positive cones, trace functionals, and trace-norm bridges layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.TraceClass.Isometry` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/TraceClass/Isometry.lean#L12-L74

import Definitions.hex_44.hex_52.Def_CVQKD_Operator_PositiveTrace
import Definitions.hex_af.hex_b4.Def_CVQKD_TraceClass_Basic
import Definitions.hex_ec.hex_3e.Def_CVQKD_TraceClass_Finite
import Definitions.hex_0c.hex_da.Def_CVQKD_TraceClass_Sandwich

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ENNReal
namespace CVQKD.TraceClass
open CVQKD.Operator ContinuousLinearMap
variable {H G L : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]

theorem crossMap_comp (A B : G →L[ℂ] L) (C D : H →L[ℂ] G) (T : TC H) :
    crossMap A B (crossMap C D T) = crossMap (A ∘L C) (B ∘L D) T := by
  apply Subtype.ext
  simp only [crossMap_val, adjoint_comp, comp_assoc]

theorem crossMap_one (T : TC H) : crossMap 1 1 T = T := by
  apply Subtype.ext
  ext x
  simp [crossMap_val]

theorem crossMap_rankOne (A B : H →L[ℂ] G) (x y : H) :
    crossMap A B (rankOneTC x y) = rankOneTC (A x) (B y) := by
  apply Subtype.ext
  ext z
  simp [crossMap_val, rankOneTC, adjoint_inner_right]

omit [CompleteSpace H] [CompleteSpace G] in
theorem isometry_norm_le (A : H →ₗᵢ[ℂ] G) : ‖A.toContinuousLinearMap‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  simp

theorem contraction_positiveTrace_le (B : H →L[ℂ] G) (hB : ‖B‖ ≤ 1)
    {S : H →L[ℂ] H} (hS : S.IsPositive) :
    positiveOperatorTrace (sandwich B S) ≤ positiveOperatorTrace S := by
  apply (positiveTrace_sandwich_le B hS).trans
  have hn : ENNReal.ofReal (‖B‖ ^ 2) ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    nlinarith [norm_nonneg B]
  simpa [mul_comm] using mul_le_mul_right hn (positiveOperatorTrace S)

theorem isometry_positiveTrace (A : H →ₗᵢ[ℂ] G) {T : H →L[ℂ] H} (hT : T.IsPositive) :
    positiveOperatorTrace (sandwich A.toContinuousLinearMap T) = positiveOperatorTrace T := by
  apply le_antisymm (contraction_positiveTrace_le _ (isometry_norm_le A) hT)
  have hi : sandwich A.toContinuousLinearMap.adjoint (sandwich A.toContinuousLinearMap T) = T := by
    change (A.toContinuousLinearMap.adjoint ∘L A.toContinuousLinearMap) ∘L T ∘L
      (A.toContinuousLinearMap.adjoint ∘L A.toContinuousLinearMap.adjoint.adjoint) = T
    rw [adjoint_adjoint, A.adjoint_comp_self]
    ext x
    rfl
  have h := contraction_positiveTrace_le A.toContinuousLinearMap.adjoint
    (by simpa using isometry_norm_le A) (sandwich_positive A.toContinuousLinearMap hT)
  rwa [hi] at h

theorem trace_isometry (A : H →ₗᵢ[ℂ] G) (T : TC H) :
    trace (crossMap A.toContinuousLinearMap A.toContinuousLinearMap T) = trace T := by
  have h : ∀ (S : H →L[ℂ] H) (hS : S ∈ operators H),
      trace (crossMap A.toContinuousLinearMap A.toContinuousLinearMap ⟨S,hS⟩) = trace ⟨S,hS⟩ := by
    intro S hS
    induction hS using Submodule.span_induction with
    | mem S hS =>
      rw [trace_positive _ (sandwich_positive _ hS.1), trace_positive _ hS.1]
      congr 1
      exact congrArg ENNReal.toReal (isometry_positiveTrace A hS.1)
    | zero => change trace (crossMap _ _ 0) = trace 0; simp
    | add S T hS hT ihS ihT =>
      change trace (crossMap _ _ (⟨S,hS⟩ + ⟨T,hT⟩)) = trace (⟨S,hS⟩ + ⟨T,hT⟩)
      simp only [map_add, ihS, ihT]
    | smul c S hS ih =>
      change trace (crossMap _ _ (c • (⟨S,hS⟩ : TC H))) = trace (c • (⟨S,hS⟩ : TC H))
      simp only [map_smul, ih]
  exact h T.val T.property

end CVQKD.TraceClass


