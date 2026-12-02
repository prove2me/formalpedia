-- Prove2me | Definitions.hex_86.hex_e2.Def_SquareMaximality_Rectangle_Kernel
-- name    : SquareMaximality_Rectangle_Kernel
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T12:56:21.658959+00:00
-- url     : https://prove2.me/theorems/86e257ec-5919-5006-bff4-323b6681f8ed
-- title:
--   Kernel
-- statement:
--   Definitions and structural lemmas for Kernel, from Jiechen Zhang (novou/square-maximality-palomar; see pinned Apache-2.0 LICENSE)'s pinned Square maximality for spanning trees of square-lattice graphs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Rectangle/Kernel.lean

import Definitions.hex_1c.hex_ca.Def_SquareMaximality_Rectangle_Concrete
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Theorems.hex_76.hex_54.Thm_SquareMaximality_Rectangle_AnalyticInputs_alpha_pos
import Theorems.hex_fe.hex_2d.Thm_SquareMaximality_inducedGrid_adj
import Theorems.hex_f4.hex_58.Thm_SquareMaximality_inducedGrid_adj_iff
import Theorems.hex_e5.hex_d1.Thm_SquareMaximality_inducedGrid_vertex_card
import Theorems.hex_c3.hex_02.Thm_SquareMaximality_rectangle_card
import Theorems.hex_a0.hex_65.Thm_SquareMaximality_squareLattice_adj
import Theorems.hex_e5.hex_4e.Thm_SquareMaximality_translateFinset_rectangle_to_origin
attribute [local simp] SquareMaximality.inducedGrid_adj
attribute [local simp] SquareMaximality.inducedGrid_adj_iff
attribute [local simp] SquareMaximality.inducedGrid_vertex_card
attribute [local simp] SquareMaximality.rectangle_card
attribute [local simp] SquareMaximality.squareLattice_adj
attribute [local simp] SquareMaximality.translateFinset_rectangle_to_origin


set_option autoImplicit true
set_option autoImplicit false
namespace SquareMaximality.Rectangle.Kernel
open Set
open Concrete
noncomputable def gap (x : ℝ) : ℝ :=
  Real.sin ((Real.pi / 2) * x) - Real.sinh (alpha * x)
noncomputable def gapDeriv (x : ℝ) : ℝ :=
  (Real.pi / 2) * Real.cos ((Real.pi / 2) * x) -
    alpha * Real.cosh (alpha * x)
noncomputable def gapDeriv2 (x : ℝ) : ℝ :=
  -(Real.pi / 2) ^ 2 * Real.sin ((Real.pi / 2) * x) -
    alpha ^ 2 * Real.sinh (alpha * x)
theorem hasDerivAt_gap (x : ℝ) : HasDerivAt gap (gapDeriv x) x := by
  have htrig : HasDerivAt (fun y : ℝ => (Real.pi / 2) * y) (Real.pi / 2) x :=
    by simpa only [id_eq, mul_one] using (hasDerivAt_id x).const_mul (Real.pi / 2)
  have hhyp : HasDerivAt (fun y : ℝ => alpha * y) alpha x :=
    by simpa only [id_eq, mul_one] using (hasDerivAt_id x).const_mul alpha
  unfold gap gapDeriv
  convert htrig.sin.sub hhyp.sinh using 1 <;> first | rfl | ring
theorem hasDerivAt_gapDeriv (x : ℝ) :
    HasDerivAt gapDeriv (gapDeriv2 x) x := by
  have htrig : HasDerivAt (fun y : ℝ => (Real.pi / 2) * y) (Real.pi / 2) x :=
    by simpa only [id_eq, mul_one] using (hasDerivAt_id x).const_mul (Real.pi / 2)
  have hhyp : HasDerivAt (fun y : ℝ => alpha * y) alpha x :=
    by simpa only [id_eq, mul_one] using (hasDerivAt_id x).const_mul alpha
  have hcos := (htrig.cos).const_mul (Real.pi / 2)
  have hcosh := (hhyp.cosh).const_mul alpha
  unfold gapDeriv gapDeriv2
  convert hcos.sub hcosh using 1 <;> first | rfl | ring
theorem continuous_gap : Continuous gap := by
  rw [continuous_iff_continuousAt]
  exact fun x => (hasDerivAt_gap x).continuousAt
theorem gap_concave : ConcaveOn ℝ (Icc (0 : ℝ) 1) gap := by
  apply concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc 0 1)
    continuous_gap.continuousOn
    (fun x _ => (hasDerivAt_gap x).hasDerivWithinAt)
    (fun x _ => (hasDerivAt_gapDeriv x).hasDerivWithinAt)
  intro x hx
  rw [interior_Icc, mem_Ioo] at hx
  have htrigArg : 0 ≤ (Real.pi / 2) * x ∧
      (Real.pi / 2) * x ≤ Real.pi := by
    constructor <;> nlinarith [Real.pi_pos]
  have hsin : 0 ≤ Real.sin ((Real.pi / 2) * x) :=
    Real.sin_nonneg_of_nonneg_of_le_pi htrigArg.1 htrigArg.2
  have hsinh : 0 ≤ Real.sinh (alpha * x) :=
    Real.sinh_nonneg_iff.2 (mul_nonneg alpha_pos.le hx.1.le)
  simp only [gapDeriv2]
  have h₁ : 0 ≤ (Real.pi / 2) ^ 2 * Real.sin ((Real.pi / 2) * x) :=
    mul_nonneg (sq_nonneg _) hsin
  have h₂ : 0 ≤ alpha ^ 2 * Real.sinh (alpha * x) :=
    mul_nonneg (sq_nonneg _) hsinh
  linarith
@[simp]
theorem gap_zero : gap 0 = 0 := by simp [gap]
@[simp]
theorem gap_one : gap 1 = 0 := by simp [gap, alpha]
theorem gap_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : 0 ≤ gap x := by
  have h := gap_concave.ge_on_segment'
    (show (0 : ℝ) ∈ Icc 0 1 by constructor <;> norm_num)
    (show (1 : ℝ) ∈ Icc 0 1 by constructor <;> norm_num)
    (a := 1 - x) (b := x) (by linarith) hx0 (by ring)
  simpa using h
theorem sinh_le_sin {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.sinh (alpha * x) ≤ Real.sin ((Real.pi / 2) * x) := by
  exact sub_nonneg.mp (gap_nonneg hx0 hx1)
theorem cosh_add_cos_le_two {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.cosh (2 * alpha * x) + Real.cos (Real.pi * x) ≤ 2 := by
  have htrigArg : 0 ≤ (Real.pi / 2) * x ∧
      (Real.pi / 2) * x ≤ Real.pi := by
    constructor <;> nlinarith [Real.pi_pos]
  have hsin : 0 ≤ Real.sin ((Real.pi / 2) * x) :=
    Real.sin_nonneg_of_nonneg_of_le_pi htrigArg.1 htrigArg.2
  have hsinh : 0 ≤ Real.sinh (alpha * x) :=
    Real.sinh_nonneg_iff.2 (mul_nonneg alpha_pos.le hx0)
  have hsquares : Real.sinh (alpha * x) ^ 2 ≤
      Real.sin ((Real.pi / 2) * x) ^ 2 :=
    (sq_le_sq₀ hsinh hsin).2 (sinh_le_sin hx0 hx1)
  have hcosh : Real.cosh (2 * alpha * x) =
      1 + 2 * Real.sinh (alpha * x) ^ 2 := by
    rw [show 2 * alpha * x = 2 * (alpha * x) by ring, Real.cosh_two_mul]
    nlinarith [Real.cosh_sq_sub_sinh_sq (alpha * x)]
  have hcos : Real.cos (Real.pi * x) =
      1 - 2 * Real.sin ((Real.pi / 2) * x) ^ 2 := by
    rw [show Real.pi * x = 2 * ((Real.pi / 2) * x) by ring,
      Real.cos_two_mul]
    nlinarith [Real.sin_sq ((Real.pi / 2) * x)]
  rw [hcosh, hcos]
  linarith
theorem kernel_chord_lower_real {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    2 * alpha * x ≤ kernel x := by
  have hrhs : 0 ≤ 2 * alpha * x :=
    mul_nonneg (mul_nonneg (by norm_num) alpha_pos.le) hx0
  have harg : 1 ≤ 2 - Real.cos (Real.pi * x) := by
    linarith [Real.cos_le_one (Real.pi * x)]
  have hcosh : Real.cosh (2 * alpha * x) ≤
      2 - Real.cos (Real.pi * x) := by
    linarith [cosh_add_cos_le_two hx0 hx1]
  have harcosh :=
    (Real.arcosh_le_arcosh (Real.cosh_pos _) (lt_of_lt_of_le zero_lt_one harg)).2 hcosh
  rw [Real.arcosh_cosh hrhs] at harcosh
  exact harcosh
theorem kernel_chord_lower {a j : ℕ} (ha : 0 < a) (hj : 0 < j) (hja : j < a) :
    2 * alpha * ((j : ℝ) / (a : ℝ)) ≤
      kernel ((j : ℝ) / (a : ℝ)) := by
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hj0 : (0 : ℝ) ≤ (j : ℝ) / (a : ℝ) := by positivity
  have hjaR : (j : ℝ) ≤ (a : ℝ) := by exact_mod_cast (Nat.le_of_lt hja)
  have hj1 : (j : ℝ) / (a : ℝ) ≤ 1 := (div_le_one₀ haR).2 hjaR
  exact kernel_chord_lower_real hj0 hj1
structure Inputs (κ : ℝ) where
  logDeterminant : ℕ → ℕ → ℝ
  base : ℕ → ℝ
  matrixTreeLog : ∀ {a t : ℕ}, 0 < a → 0 < t →
    Real.log (tauRect a t : ℝ) = logDeterminant a t
  rectangularProductLog : ∀ {a t : ℕ}, 0 < a → 0 < t →
    logDeterminant a t = Concrete.logProduct base a t
  epsilon_nonneg : ∀ {a : ℕ}, 0 < a → 0 ≤ Concrete.epsilon κ a
  epsilon_scaled_antitone : ∀ {a b : ℕ}, 0 < a → a ≤ b →
    (a : ℝ) * Concrete.epsilon κ b ≤ (b : ℝ) * Concrete.epsilon κ a
namespace Inputs
variable {κ : ℝ} (h : Inputs κ)
noncomputable def toConcreteInputs (h : Inputs κ) : Concrete.Inputs κ where
  logDeterminant := h.logDeterminant
  base := h.base
  matrixTreeLog := h.matrixTreeLog
  rectangularProductLog := h.rectangularProductLog
  epsilon_nonneg := h.epsilon_nonneg
  epsilon_scaled_antitone := h.epsilon_scaled_antitone
  kernel_chord_lower := fun ha hj hja => kernel_chord_lower ha hj hja
end Inputs
end SquareMaximality.Rectangle.Kernel


