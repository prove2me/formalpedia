-- Prove2me | Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
-- name    : CVQKD_TraceClass_TraceNorm
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:09:54.163894+00:00
-- url     : https://prove2.me/theorems/623422ae-933c-52f8-aea5-dbc4ef26dcc6
-- title:
--   CVQKD definitions for TraceClass / TraceNorm
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.TraceClass.TraceNorm` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. The base norm on the actual Hermitian trace class. The construction uses positive differences; a later module identifies it with all finite orthonormal compressions, and hence the usual unhalved trace norm. Specifically, it provides `operator_norm_le`, `traceNorm_eq`, `unit_diagonal_le`, `abs_trace_le_traceNorm`, `costs_bddBelow`, `costs_nonempty`, `costs_nonneg`, `decompositionCosts`, `exists_decomposition_lt`, `instNorm`, and 15 further auxiliary declarations (25 declarations in total).
--
--   Mathematically, these definitions belong to the Hermitian trace-class operators, positive cones, trace functionals, and trace-norm bridges layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.TraceClass.TraceNorm` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/TraceClass/TraceNorm.lean#L14-L181

import Definitions.hex_44.hex_52.Def_CVQKD_Operator_PositiveTrace
import Definitions.hex_af.hex_b4.Def_CVQKD_TraceClass_Basic
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Mathlib.Analysis.InnerProductSpace.Rayleigh

/-! The base norm on the actual Hermitian trace class. The construction
uses positive differences; a later module identifies it with all finite
orthonormal compressions, and hence the usual unhalved trace norm. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ENNReal ComplexOrder ComplexConjugate
namespace CVQKD.TraceClass.HermitianTC
open CVQKD.Operator ContinuousLinearMap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem Positive.unit_diagonal_le {T : HermitianTC H} (hT : Positive T)
    {x : H} (hx : ‖x‖ = 1) : (inner ℂ x (operator T x)).re ≤ realTrace T := by
  have hv : Orthonormal ℂ (fun _ : Fin 1 => x) := by
    rw [orthonormal_iff_ite]
    intro i j
    have : i = j := Subsingleton.elim _ _
    simp [this, inner_self_eq_norm_sq_to_K, hx]
  have h := finite_orthonormal_diagonal_le_trace (operator T) (fun _ : Fin 1 => x) hv
  simp only [Fin.sum_univ_one] at h
  have hfin := (positive_mem_iff hT).mp (operator_mem T)
  have hr := ENNReal.toReal_mono hfin h
  rw [ENNReal.toReal_ofReal (positive_diagonal_nonneg hT x), ← positive_trace T hT] at hr
  exact hr

theorem Positive.operator_norm_le {T : HermitianTC H} (hT : Positive T) :
    ‖operator T‖ ≤ realTrace T := by
  rw [(operator T).norm_eq_iSup_rayleighQuotient hT.isSymmetric]
  apply ciSup_le
  intro x
  by_cases hx : x = 0
  · simpa [hx, rayleighQuotient, reApplyInnerSelf_apply] using hT.trace_nonneg
  let c : ℂ := (‖x‖⁻¹ : ℝ)
  have hc : c ≠ 0 := by simp [c, hx]
  have hunit : ‖c • x‖ = 1 := by simp [c, norm_smul, hx]
  rw [← (operator T).rayleigh_smul x hc]
  change |(inner ℂ (operator T (c • x)) (c • x)).re / ‖c • x‖ ^ 2| ≤ _
  rw [hunit, one_pow, div_one]
  have hre : (inner ℂ (operator T (c • x)) (c • x)).re =
      (inner ℂ (c • x) (operator T (c • x))).re := inner_re_symm (𝕜 := ℂ) _ _
  rw [hre, abs_of_nonneg (positive_diagonal_nonneg hT _)]
  exact hT.unit_diagonal_le hunit

def decompositionCosts (T : HermitianTC H) : Set ℝ :=
  {r | ∃ A B : HermitianTC H, Positive A ∧ Positive B ∧ T = A - B ∧
    r = realTrace A + realTrace B}

theorem costs_nonempty (T : HermitianTC H) : (decompositionCosts T).Nonempty := by
  obtain ⟨A, B, hA, hB, h⟩ := positive_decomposition T
  exact ⟨_, A, B, hA, hB, h, rfl⟩

theorem costs_nonneg {T : HermitianTC H} {r : ℝ} (hr : r ∈ decompositionCosts T) : 0 ≤ r := by
  obtain ⟨A, B, hA, hB, _, rfl⟩ := hr
  exact add_nonneg hA.trace_nonneg hB.trace_nonneg

theorem costs_bddBelow (T : HermitianTC H) : BddBelow (decompositionCosts T) :=
  ⟨0, fun _ hr => costs_nonneg hr⟩

def traceNorm (T : HermitianTC H) : ℝ := sInf (decompositionCosts T)

theorem traceNorm_nonneg (T : HermitianTC H) : 0 ≤ traceNorm T :=
  le_csInf (costs_nonempty T) fun _ hr => costs_nonneg hr

theorem traceNorm_le_decomposition {T A B : HermitianTC H}
    (hA : Positive A) (hB : Positive B) (h : T = A - B) :
    traceNorm T ≤ realTrace A + realTrace B :=
  csInf_le (costs_bddBelow T) ⟨A, B, hA, hB, h, rfl⟩

theorem le_traceNorm {T : HermitianTC H} {c : ℝ}
    (h : ∀ A B : HermitianTC H, Positive A → Positive B → T = A - B →
      c ≤ realTrace A + realTrace B) : c ≤ traceNorm T := by
  apply le_csInf (costs_nonempty T)
  rintro r ⟨A, B, hA, hB, hT, rfl⟩
  exact h A B hA hB hT

theorem operator_norm_le_traceNorm (T : HermitianTC H) : ‖operator T‖ ≤ traceNorm T := by
  apply le_traceNorm
  intro A B hA hB h
  rw [h, map_sub]
  exact (norm_sub_le _ _).trans (add_le_add hA.operator_norm_le hB.operator_norm_le)

theorem abs_trace_le_traceNorm (T : HermitianTC H) : |realTrace T| ≤ traceNorm T := by
  apply le_traceNorm
  intro A B hA hB h
  rw [h, map_sub]
  exact (abs_sub _ _).trans (by rw [abs_of_nonneg hA.trace_nonneg, abs_of_nonneg hB.trace_nonneg])

theorem Positive.traceNorm_eq {T : HermitianTC H} (hT : Positive T) :
    traceNorm T = realTrace T := by
  apply le_antisymm
  · simpa using traceNorm_le_decomposition hT positive_zero (sub_zero T).symm
  · simpa only [abs_of_nonneg hT.trace_nonneg] using abs_trace_le_traceNorm T

@[simp] theorem traceNorm_zero : traceNorm (0 : HermitianTC H) = 0 := by
  simpa using positive_zero.traceNorm_eq (H := H)

theorem traceNorm_eq_zero_iff (T : HermitianTC H) : traceNorm T = 0 ↔ T = 0 := by
  constructor
  · intro h
    apply operator_injective
    rw [map_zero]
    exact norm_eq_zero.mp (le_antisymm (h ▸ operator_norm_le_traceNorm T) (norm_nonneg _))
  · rintro rfl
    exact traceNorm_zero

theorem exists_decomposition_lt {T : HermitianTC H} {r : ℝ} (hr : traceNorm T < r) :
    ∃ A B : HermitianTC H, Positive A ∧ Positive B ∧ T = A - B ∧
      realTrace A + realTrace B < r := by
  obtain ⟨s, hs, hsr⟩ := exists_lt_of_csInf_lt (costs_nonempty T) hr
  obtain ⟨A, B, hA, hB, hT, rfl⟩ := hs
  exact ⟨A, B, hA, hB, hT, hsr⟩

theorem traceNorm_add_le (T S : HermitianTC H) :
    traceNorm (T + S) ≤ traceNorm T + traceNorm S := by
  apply le_of_forall_pos_lt_add
  intro ε hε
  obtain ⟨A, B, hA, hB, hT, hcostT⟩ :=
    exists_decomposition_lt (T := T) (by linarith : traceNorm T < traceNorm T + ε / 2)
  obtain ⟨C, D, hC, hD, hS, hcostS⟩ :=
    exists_decomposition_lt (T := S) (by linarith : traceNorm S < traceNorm S + ε / 2)
  have h := traceNorm_le_decomposition (hA.add hC) (hB.add hD)
    (by rw [hT, hS]; abel : T + S = (A + C) - (B + D))
  simp only [map_add] at h
  linarith

theorem traceNorm_neg (T : HermitianTC H) : traceNorm (-T) = traceNorm T := by
  have h : ∀ S : HermitianTC H, traceNorm (-S) ≤ traceNorm S := by
    intro S
    apply le_traceNorm
    intro A B hA hB hS
    simpa only [add_comm] using traceNorm_le_decomposition hB hA
      (by rw [hS]; abel : -S = B - A)
  exact le_antisymm (h T) (by simpa only [neg_neg] using h (-T))

theorem traceNorm_smul_nonneg_le {c : ℝ} (hc : 0 ≤ c) (T : HermitianTC H) :
    traceNorm (c • T) ≤ c * traceNorm T := by
  rcases eq_or_lt_of_le hc with rfl | hc
  · simp
  apply le_of_forall_pos_lt_add
  intro ε hε
  obtain ⟨A, B, hA, hB, hT, hcost⟩ := exists_decomposition_lt (T := T)
    (by exact lt_add_of_pos_right _ (div_pos hε hc) : traceNorm T < traceNorm T + ε / c)
  have h := traceNorm_le_decomposition (hA.smul hc.le) (hB.smul hc.le)
    (by rw [hT, smul_sub] : c • T = c • A - c • B)
  simp only [map_smul, smul_eq_mul] at h
  have hh := mul_lt_mul_of_pos_left hcost hc
  simp only [mul_add] at hh
  rw [mul_div_cancel₀ _ hc.ne'] at hh
  linarith

theorem traceNorm_smul_nonneg {c : ℝ} (hc : 0 ≤ c) (T : HermitianTC H) :
    traceNorm (c • T) = c * traceNorm T := by
  rcases eq_or_lt_of_le hc with rfl | hc
  · simp
  apply le_antisymm (traceNorm_smul_nonneg_le hc.le T)
  have h := traceNorm_smul_nonneg_le (inv_nonneg.mpr hc.le) (c • T)
  rw [inv_smul_smul₀ hc.ne'] at h
  exact (le_inv_mul_iff₀ hc).mp h

theorem traceNorm_smul (c : ℝ) (T : HermitianTC H) :
    traceNorm (c • T) = |c| * traceNorm T := by
  by_cases hc : 0 ≤ c
  · rw [abs_of_nonneg hc, traceNorm_smul_nonneg hc]
  · rw [abs_of_neg (lt_of_not_ge hc)]
    calc
      traceNorm (c • T) = traceNorm ((-c) • (-T)) := by simp
      _ = (-c) * traceNorm (-T) := traceNorm_smul_nonneg (by linarith) _
      _ = _ := by rw [traceNorm_neg]

instance : Norm (HermitianTC H) := ⟨traceNorm⟩

theorem traceNormCore : NormedSpace.Core ℝ (HermitianTC H) where
  norm_nonneg := traceNorm_nonneg
  norm_smul c T := by change traceNorm (c • T) = ‖c‖ * traceNorm T; rw [traceNorm_smul, Real.norm_eq_abs]
  norm_triangle := traceNorm_add_le
  norm_eq_zero_iff := traceNorm_eq_zero_iff

instance : NormedAddCommGroup (HermitianTC H) := NormedAddCommGroup.ofCore traceNormCore
instance : NormedSpace ℝ (HermitianTC H) := NormedSpace.ofCore traceNormCore

end CVQKD.TraceClass.HermitianTC


