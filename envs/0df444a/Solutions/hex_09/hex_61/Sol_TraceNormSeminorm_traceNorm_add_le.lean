-- Prove2me | solution 1 for TraceNormSeminorm.traceNorm_add_le
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-16T02:32:06.02291+00:00
-- url     : https://prove2.me/submissions/aae7cd63-0be8-4da1-962f-4105907783f8

import Mathlib
import Definitions.hex_fb.hex_b4.Def_QAlgorithms_Defs_Basic
import Definitions.hex_7e.hex_36.Def_QAlgorithms_Defs_Channel
import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information
import Definitions.hex_0f.hex_8e.Def_QAlgorithms_Defs_Measurement
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_d7.hex_72.Def_QAlgorithms_Defs_QuantumInformation
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual

set_option autoImplicit false

open QAlgorithms
open scoped Matrix ComplexConjugate ComplexOrder MatrixOrder NNReal

noncomputable section

namespace LIBTN

variable {n : Type} [Fintype n] [DecidableEq n]

/-- Bridge: the mission's `cfc Real.sqrt` and Mathlib's `CFC.sqrt` agree on PSD input. -/
theorem cfc_sqrt_eq (X : Matrix n n ℂ) (hX : X.PosSemidef) :
    cfc Real.sqrt X = CFC.sqrt X := by
  have h : (0 : Matrix n n ℂ) ≤ X := hX.nonneg
  have e : cfc Real.sqrt X = cfc (fun x : ℝ => ((NNReal.sqrt x.toNNReal : ℝ≥0) : ℝ)) X := by
    refine cfc_congr ?_
    intro x hx
    have hx0 : 0 ≤ x := spectrum_nonneg_of_nonneg h hx
    simp only []
    rw [Real.coe_sqrt, Real.coe_toNNReal x hx0]
  rw [e, ← cfc_nnreal_eq_real NNReal.sqrt X h, ← CFC.sqrt_eq_cfc]

/-- Bridge between the two stacks' trace norms on square matrices. -/
theorem traceNorm_bridge (M : Matrix n n ℂ) :
    WildeQIT.traceNorm M = QAlgorithms.traceNorm M := by
  rw [WildeQIT.traceNorm, QAlgorithms.traceNorm,
    cfc_sqrt_eq _ (Matrix.posSemidef_conjTranspose_mul_self M)]

/-- A unitary is a contraction. -/
theorem unitary_contraction {U : Matrix n n ℂ} (hU : U ∈ Matrix.unitaryGroup n ℂ) :
    Uᴴ * U ≤ 1 := le_of_eq (Matrix.mem_unitaryGroup_iff'.mp hU)

/-- **The trace norm satisfies the triangle inequality.** -/
theorem traceNorm_add_le (M N : Matrix n n ℂ) :
    QAlgorithms.traceNorm (M + N) ≤ QAlgorithms.traceNorm M + QAlgorithms.traceNorm N := by
  obtain ⟨U, hU, hUeq⟩ := (BenyOreshkov.AQEC.traceNorm_dual (M + N)).1.1
  have hc := unitary_contraction hU
  have h1 := (BenyOreshkov.AQEC.traceNorm_dual M).2 U hc
  have h2 := (BenyOreshkov.AQEC.traceNorm_dual N).2 U hc
  rw [traceNorm_bridge] at h1 h2
  rw [← traceNorm_bridge, hUeq, Matrix.add_mul, Matrix.trace_add]
  exact le_trans (norm_add_le _ _) (add_le_add h1 h2)

/-- **The trace norm is absolutely homogeneous.** -/
theorem traceNorm_smul (c : ℂ) (M : Matrix n n ℂ) :
    QAlgorithms.traceNorm (c • M) = ‖c‖ * QAlgorithms.traceNorm M := by
  refine le_antisymm ?_ ?_
  · obtain ⟨U, hU, hUeq⟩ := (BenyOreshkov.AQEC.traceNorm_dual (c • M)).1.1
    have hb := (BenyOreshkov.AQEC.traceNorm_dual M).2 U (unitary_contraction hU)
    rw [traceNorm_bridge] at hb
    rw [← traceNorm_bridge, hUeq, Matrix.smul_mul, Matrix.trace_smul, norm_smul]
    exact mul_le_mul_of_nonneg_left hb (norm_nonneg c)
  · obtain ⟨U, hU, hUeq⟩ := (BenyOreshkov.AQEC.traceNorm_dual M).1.1
    have hub := (BenyOreshkov.AQEC.traceNorm_dual (c • M)).1.2
    have hmem : ‖((c • M) * U).trace‖ ∈
        {t : ℝ | ∃ V ∈ Matrix.unitaryGroup n ℂ, t = ‖((c • M) * V).trace‖} := ⟨U, hU, rfl⟩
    have := hub hmem
    rw [traceNorm_bridge] at this
    rw [Matrix.smul_mul, Matrix.trace_smul, norm_smul] at this
    have hq : QAlgorithms.traceNorm M = ‖(M * U).trace‖ := by
      rw [← traceNorm_bridge]; exact hUeq
    rwa [hq]

end LIBTN

theorem solution {n : Type} [Fintype n] [DecidableEq n] (M N : Matrix n n ℂ) :
    QAlgorithms.traceNorm (M + N) ≤ QAlgorithms.traceNorm M + QAlgorithms.traceNorm N :=
  LIBTN.traceNorm_add_le M N

end
