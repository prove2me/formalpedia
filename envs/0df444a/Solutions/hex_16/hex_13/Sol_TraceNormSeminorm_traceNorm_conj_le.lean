-- Prove2me | solution 1 for TraceNormSeminorm.traceNorm_conj_le
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-16T02:37:35.03758+00:00
-- url     : https://prove2.me/submissions/fe3ccc0e-70a0-4759-b4cf-458767e91444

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
open scoped Matrix ComplexConjugate ComplexOrder MatrixOrder NNReal Matrix.Norms.L2Operator

noncomputable section

namespace LIBHD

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

theorem specNorm_eq (A : Matrix n n ℂ) : specNorm A = ‖A‖ := rfl

/-- An operator-norm contraction is a contraction in the Loewner sense. -/
theorem contraction_of_norm_le_one {A : Matrix n n ℂ} (h : ‖A‖ ≤ 1) : Aᴴ * A ≤ 1 := by
  have hps : (Aᴴ * A).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self A
  refine (CStarAlgebra.norm_le_one_iff_of_nonneg (Aᴴ * A) hps.nonneg).mp ?_
  rw [Matrix.l2_opNorm_conjTranspose_mul_self]
  nlinarith [norm_nonneg A]

/-- The trace norm is nonnegative. -/
theorem traceNorm_nonneg (M : Matrix n n ℂ) : 0 ≤ QAlgorithms.traceNorm M := by
  have h0 := (BenyOreshkov.AQEC.traceNorm_dual M).1.1
  obtain ⟨U, _, hUeq⟩ := h0
  rw [← traceNorm_bridge, hUeq]
  exact norm_nonneg _

/-- **Hoelder bound: conjugation scales the trace norm by the squared operator norm.** -/
theorem traceNorm_conj_le (B M : Matrix n n ℂ) :
    QAlgorithms.traceNorm (B * M * Bᴴ) ≤ specNorm B ^ 2 * QAlgorithms.traceNorm M := by
  rw [specNorm_eq]
  rcases eq_or_lt_of_le (norm_nonneg B) with hB | hB
  · have hB0 : B = 0 := norm_eq_zero.mp hB.symm
    subst hB0
    rw [show ((0 : Matrix n n ℂ) * M * (0 : Matrix n n ℂ)ᴴ) = 0 by simp]
    rw [show QAlgorithms.traceNorm (0 : Matrix n n ℂ) = 0 by
      simp [QAlgorithms.traceNorm, cfc_zero]]
    simp
  · obtain ⟨U, hU, hUeq⟩ := (BenyOreshkov.AQEC.traceNorm_dual (B * M * Bᴴ)).1.1
    have hsq : (0:ℝ) < ‖B‖ ^ 2 := by positivity
    set A : Matrix n n ℂ := (((‖B‖ ^ 2)⁻¹ : ℝ) : ℂ) • (Bᴴ * U * B) with hA
    have hUB : ‖U * B‖ = ‖B‖ := CStarRing.norm_coe_unitary_mul ⟨U, hU⟩ B
    have hmid : ‖Bᴴ * U * B‖ ≤ ‖B‖ ^ 2 := by
      rw [show Bᴴ * U * B = Bᴴ * (U * B) by noncomm_ring]
      refine le_trans (norm_mul_le _ _) ?_
      rw [hUB, Matrix.l2_opNorm_conjTranspose]
      rw [sq]
    have hnormA : ‖A‖ ≤ 1 := by
      rw [hA, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      rw [inv_mul_le_iff₀ hsq, mul_one]
      exact hmid
    have hbound := (BenyOreshkov.AQEC.traceNorm_dual M).2 A (contraction_of_norm_le_one hnormA)
    rw [traceNorm_bridge] at hbound
    have hcyc : (B * M * Bᴴ * U).trace = (M * (Bᴴ * U * B)).trace := by
      rw [show B * M * Bᴴ * U = B * (M * Bᴴ * U) by noncomm_ring, Matrix.trace_mul_comm,
        show M * Bᴴ * U * B = M * (Bᴴ * U * B) by noncomm_ring]
    have hcan : ((‖B‖ ^ 2 : ℝ) : ℂ) * ((((‖B‖ ^ 2)⁻¹ : ℝ) : ℂ)) = 1 := by
      rw [← Complex.ofReal_mul, mul_inv_cancel₀ (ne_of_gt hsq), Complex.ofReal_one]
    have hscale : (M * (Bᴴ * U * B)).trace = ((‖B‖ ^ 2 : ℝ) : ℂ) * (M * A).trace := by
      rw [hA, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
      conv_rhs => rw [← mul_assoc, hcan, one_mul]
    rw [← traceNorm_bridge, hUeq, hcyc, hscale, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (le_of_lt hsq)]
    exact mul_le_mul_of_nonneg_left hbound (le_of_lt hsq)

end LIBHD

theorem solution {n : Type} [Fintype n] [DecidableEq n] (B M : Matrix n n ℂ) :
    QAlgorithms.traceNorm (B * M * Bᴴ) ≤ specNorm B ^ 2 * QAlgorithms.traceNorm M :=
  LIBHD.traceNorm_conj_le B M

end
