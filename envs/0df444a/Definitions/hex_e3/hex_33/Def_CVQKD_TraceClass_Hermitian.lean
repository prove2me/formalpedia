-- Prove2me | Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
-- name    : CVQKD_TraceClass_Hermitian
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:09:02.971854+00:00
-- url     : https://prove2.me/theorems/e33379d7-5777-54d3-ac59-ca2e12ac6141
-- title:
--   CVQKD definitions for TraceClass / Hermitian
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.TraceClass.Hermitian` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. The real vector space underlying the Hermitian trace class. This is a separate type: its later trace norm does not change the operator norm on `TC`. The positive cone and trace are those of the actual bounded operators. Specifically, it provides `HermitianTC`, `Positive`, `add`, `smul`, `trace_nonneg`, `instAddCommGroup`, `instModuleReal`, `mem_iff_selfAdjoint`, `ofPositive`, `operator`, and 11 further auxiliary declarations (21 declarations in total).
--
--   Mathematically, these definitions belong to the Hermitian trace-class operators, positive cones, trace functionals, and trace-norm bridges layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.TraceClass.Hermitian` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/TraceClass/Hermitian.lean#L15-L162

import Definitions.hex_44.hex_52.Def_CVQKD_Operator_PositiveTrace
import Definitions.hex_af.hex_b4.Def_CVQKD_TraceClass_Basic
import Definitions.hex_ec.hex_3e.Def_CVQKD_TraceClass_Finite
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! The real vector space underlying the Hermitian trace class. This is a
separate type: its later trace norm does not change the operator norm on `TC`.
The positive cone and trace are those of the actual bounded operators. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ENNReal ComplexOrder ComplexConjugate
namespace CVQKD.TraceClass
open CVQKD.Operator ContinuousLinearMap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def hermitianOperators (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    Submodule ℝ (H →L[ℂ] H) := Submodule.span ℝ (finitePositive H)

def HermitianTC (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] : Type _ :=
  hermitianOperators H

namespace HermitianTC
instance : AddCommGroup (HermitianTC H) := inferInstanceAs (AddCommGroup (hermitianOperators H))
instance : Module ℝ (HermitianTC H) := inferInstanceAs (Module ℝ (hermitianOperators H))

def operator : HermitianTC H →ₗ[ℝ] (H →L[ℂ] H) := (hermitianOperators H).subtype

omit [CompleteSpace H] in
theorem operator_injective : Function.Injective (operator (H := H)) := Subtype.val_injective

omit [CompleteSpace H] in
theorem operator_mem (T : HermitianTC H) : operator T ∈ operators H := by
  rcases T with ⟨T, hT⟩
  change T ∈ operators H
  induction hT using Submodule.span_induction with
  | mem T hT => exact Submodule.subset_span hT
  | zero => exact (operators H).zero_mem
  | add T S _ _ ihT ihS => exact (operators H).add_mem ihT ihS
  | smul c T _ ih =>
    exact ((operators H).restrictScalars ℝ).smul_mem c ih

theorem operator_adjoint (T : HermitianTC H) : (operator T).adjoint = operator T := by
  rcases T with ⟨T, hT⟩
  change T.adjoint = T
  induction hT using Submodule.span_induction with
  | mem T hT => exact hT.1.isSymmetric.clm_adjoint_eq
  | zero => simp
  | add T S _ _ ihT ihS => simp only [map_add, ihT, ihS]
  | smul c T _ ih =>
    change star (c • T) = c • T
    rw [star_smul, star_trivial]
    exact congrArg (c • ·) ih

def toTC : HermitianTC H →ₗ[ℝ] TC H where
  toFun T := ⟨operator T, operator_mem T⟩
  map_add' T S := Subtype.ext (operator.map_add T S)
  map_smul' c T := Subtype.ext (operator.map_smul c T)

def realTrace : HermitianTC H →ₗ[ℝ] ℝ :=
  Complex.reLm.comp ((trace (H := H)).restrictScalars ℝ |>.comp toTC)

def Positive (T : HermitianTC H) : Prop := (operator T).IsPositive

omit [CompleteSpace H] in
theorem positive_zero : Positive (0 : HermitianTC H) := isPositive_zero

omit [CompleteSpace H] in
theorem Positive.add {T S : HermitianTC H} (hT : Positive T) (hS : Positive S) :
    Positive (T + S) := by
  unfold Positive
  rw [map_add]
  exact ContinuousLinearMap.IsPositive.add hT hS

theorem positive_real_smul {T : H →L[ℂ] H} (hT : T.IsPositive) {c : ℝ} (hc : 0 ≤ c) :
    (c • T).IsPositive := by
  rw [← nonneg_iff_isPositive]
  exact smul_nonneg hc ((nonneg_iff_isPositive T).mpr hT)

theorem Positive.smul {T : HermitianTC H} (hT : Positive T) {c : ℝ} (hc : 0 ≤ c) :
    Positive (c • T) := by
  unfold Positive
  rw [map_smul]
  exact positive_real_smul hT hc

theorem Positive.trace_nonneg {T : HermitianTC H} (hT : Positive T) : 0 ≤ realTrace T := by
  change 0 ≤ (trace (toTC T)).re
  rw [trace_positive (toTC T) hT, Complex.ofReal_re]
  exact ENNReal.toReal_nonneg

theorem positive_trace (T : HermitianTC H) (hT : Positive T) :
    realTrace T = (positiveOperatorTrace (operator T)).toReal := by
  change (trace (toTC T)).re = _
  rw [trace_positive (toTC T) hT, Complex.ofReal_re]
  rfl

def ofPositive (T : TC H) (hT : T.val.IsPositive) : HermitianTC H :=
  ⟨T.val, Submodule.subset_span ⟨hT, (positive_mem_iff hT).mp T.property⟩⟩

@[simp] theorem operator_ofPositive (T : TC H) (hT : T.val.IsPositive) :
    operator (ofPositive T hT) = T.val := rfl

/-- Positive differences span the real space. No infinite-dimensional
spectral decomposition is assumed in this construction. -/
theorem positive_decomposition (T : HermitianTC H) :
    ∃ A B : HermitianTC H, Positive A ∧ Positive B ∧ T = A - B := by
  suffices ∀ (S : H →L[ℂ] H), S ∈ hermitianOperators H →
      ∃ A B : HermitianTC H, Positive A ∧ Positive B ∧ S = operator (A - B) by
    obtain ⟨A, B, hA, hB, h⟩ := this (operator T) T.property
    exact ⟨A, B, hA, hB, operator_injective h⟩
  intro S hS
  induction hS using Submodule.span_induction with
  | mem S hS =>
    let A : HermitianTC H := ⟨S, Submodule.subset_span hS⟩
    exact ⟨A, 0, hS.1, positive_zero, by simp only [sub_zero]; rfl⟩
  | zero => exact ⟨0, 0, positive_zero, positive_zero, by simp⟩
  | add S T _ _ ihS ihT =>
    obtain ⟨A, B, hA, hB, rfl⟩ := ihS
    obtain ⟨C, D, hC, hD, rfl⟩ := ihT
    refine ⟨A + C, B + D, hA.add hC, hB.add hD, ?_⟩
    simp only [map_add, map_sub]
    abel
  | smul c S _ ih =>
    obtain ⟨A, B, hA, hB, rfl⟩ := ih
    by_cases hc : 0 ≤ c
    · refine ⟨c • A, c • B, hA.smul hc, hB.smul hc, ?_⟩
      simp only [map_sub, map_smul, smul_sub]
    · refine ⟨(-c) • B, (-c) • A, hB.smul (by linarith), hA.smul (by linarith), ?_⟩
      simp only [map_sub, map_smul, smul_sub, neg_smul, map_neg]
      abel

/-- The real span is exactly the self-adjoint part of the previously
constructed complex trace class. -/
theorem mem_iff_selfAdjoint {T : H →L[ℂ] H} :
    T ∈ hermitianOperators H ↔ T ∈ operators H ∧ T.adjoint = T := by
  constructor
  · intro h
    exact ⟨operator_mem ⟨T, h⟩, operator_adjoint ⟨T, h⟩⟩
  · rintro ⟨hT, hself⟩
    obtain ⟨m, f, g, hg⟩ := (Submodule.mem_span_set').mp hT
    have hadj := congrArg (fun S : H →L[ℂ] H => S.adjoint) hg
    have he : T = ∑ i, (f i).re • (g i).val := by
      calc
        T = (1 / 2 : ℂ) • (T + T.adjoint) := by rw [hself]; module
        _ = (1 / 2 : ℂ) • ((∑ i, f i • (g i).val) +
            ∑ i, starRingEnd ℂ (f i) • (g i).val) := by
          rw [← hg, map_sum]
          congr 2
          apply Finset.sum_congr rfl
          intro i _
          rw [map_smulₛₗ, (g i).property.1.isSymmetric.clm_adjoint_eq]
        _ = _ := by
          rw [← Finset.sum_add_distrib, Finset.smul_sum]
          apply Finset.sum_congr rfl
          intro i _
          rw [← add_smul, smul_smul, RCLike.real_smul_eq_coe_smul (K := ℂ)]
          congr 1
          apply Complex.ext
          · simp
            ring
          · simp
    rw [he]
    exact Submodule.sum_mem _ fun i _ =>
      (hermitianOperators H).smul_mem _ (Submodule.subset_span (g i).property)

end HermitianTC
end CVQKD.TraceClass


