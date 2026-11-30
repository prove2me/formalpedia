-- Prove2me | Definitions.hex_1d.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DifferentiableAtGP
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_DifferentiableAtGP
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T11:46:12.694967+00:00
-- url     : https://prove2.me/theorems/1de9db88-1ba1-499a-be35-c1a181f69991
-- title:
--   Differentiable At GP
-- statement:
--   Definitions and structural lemmas for Differentiable At GP, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DifferentiableAtGP.lean

import Mathlib
import Definitions.hex_bd.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Imports
import Definitions.hex_74.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasQIff
import Definitions.hex_39.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MultipliableAndSgNeZero
import Theorems.hex_da.hex_79.Thm_GlobalTheory_Sieg_Model_hasProd_geom

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped UpperHalfPlane MatrixGroups Manifold
open GlobalTheory.Sieg GlobalTheory.QFam GlobalTheory.Sieg.Model Filter Topology
namespace GlobalTheory.Sieg.DlogOne
def gP (q a : ℂ) : ℂ := ∏' m : ℕ, (1 - q ^ (m + 1) * a)
def gS (q a : ℂ) : ℂ := ∑' m : ℕ, q ^ (m + 1) * a / (1 - q ^ (m + 1) * a)
theorem gP_ne_zero {q : ℂ} (hq : ‖q‖ < 1) {a : ℂ} (h : ∀ m : ℕ, 1 - q ^ (m + 1) * a ≠ 0) : gP q a ≠ 0 := by
  obtain ⟨P, hP, pP⟩ := hasProd_geom hq a h
  rwa [gP, pP.tprod_eq]
open scoped UpperHalfPlane MatrixGroups Manifold in
open Filter Topology in
theorem _root_.GlobalTheory.Sieg.DlogOne.summable_lambert {q : ℂ} (hq : ‖q‖ < 1) (a : ℂ) :
    Summable fun m : ℕ => q ^ (m + 1) / (1 - q ^ (m + 1) * a) := by
  have hq0 : Tendsto (fun m : ℕ => q ^ (m + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).comp (tendsto_add_atTop_nat 1)
  have hden : Tendsto (fun m : ℕ => (1 - q ^ (m + 1) * a)⁻¹) atTop (𝓝 1) := by
    have : Tendsto (fun m : ℕ => 1 - q ^ (m + 1) * a) atTop (𝓝 (1 - 0 * a)) :=
      tendsto_const_nhds.sub (hq0.mul tendsto_const_nhds)
    simpa using this.inv₀ (by simp)
  have hsum : Summable fun m : ℕ => ‖q‖ ^ (m + 1) := by
    simpa [pow_succ] using (summable_geometric_of_lt_one (norm_nonneg _) hq).mul_right ‖q‖
  refine summable_of_isBigO_nat hsum ?_
  have h1 : (fun m : ℕ => (1 - q ^ (m + 1) * a)⁻¹) =O[atTop] (fun _ => (1 : ℝ)) :=
    hden.isBigO_one ℝ
  have h2 : (fun m : ℕ => q ^ (m + 1)) =O[atTop] (fun m : ℕ => ‖q‖ ^ (m + 1)) :=
    Asymptotics.isBigO_of_le _ fun m => by simp [norm_pow]
  simpa [div_eq_mul_inv] using h2.mul h1
theorem multLoc {q : ℂ} (hq : ‖q‖ < 1) (R : ℝ) :
    MultipliableLocallyUniformlyOn (fun (m : ℕ) (a : ℂ) => 1 - q ^ (m + 1) * a) (Metric.ball 0 R) := by
  simp only [sub_eq_add_neg]
  refine (((summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (norm_nonneg _)
        hq)).mul_right R).multipliableLocallyUniformlyOn_nat_one_add Metric.isOpen_ball
        (.of_forall fun n z hz ↦ ?_) (fun _ ↦ by fun_prop)
  rw [norm_neg, norm_mul, norm_pow]
  have : ‖z‖ ≤ R := (mem_ball_zero_iff.1 hz).le
  gcongr
theorem differentiableAt_gP {q : ℂ} (hq : ‖q‖ < 1) (a : ℂ) : DifferentiableAt ℂ (gP q) a := by
  have ha : a ∈ Metric.ball (0 : ℂ) (‖a‖ + 1) := by simp
  have := (multLoc hq (‖a‖ + 1)).hasProdLocallyUniformlyOn.differentiableOn
    (.of_forall fun _ ↦ by simpa [Finset.prod_fn] using
      DifferentiableOn.finsetProd (fun _ _ ↦ by fun_prop)) Metric.isOpen_ball
  exact this.differentiableAt (Metric.isOpen_ball.mem_nhds ha)
def LD (f : ℂ → ℂ) (L z : ℂ) : Prop := HasDerivAt f (L * f z) z
theorem LD.gP {q : ℂ} (hq : ‖q‖ < 1) {f : ℂ → ℂ} {L z : ℂ} (hf : LD f L z)
    (h : ∀ m : ℕ, 1 - q ^ (m + 1) * f z ≠ 0) : LD (fun w => gP q (f w)) (-(L * gS q (f z))) z := by
  have ha : f z ∈ Metric.ball (0 : ℂ) (‖f z‖ + 1) := by simp
  have e : ∀ m : ℕ, logDeriv (fun a : ℂ => 1 - q ^ (m + 1) * a) (f z) =
      -(q ^ (m + 1) / (1 - q ^ (m + 1) * f z)) := by
    intro m
    simp [logDeriv_apply, neg_div]
  have hne := gP_ne_zero hq h
  have key := logDeriv_tprod_eq_tsum Metric.isOpen_ball ha (f := fun (m : ℕ) (a : ℂ) => 1 - q ^ (m + 1) * a) h
    (fun _ => by fun_prop) (by simpa only [e] using (summable_lambert hq (f z)).neg) (multLoc hq _) hne
  simp only [e, tsum_neg] at key
  have key' : deriv (DlogOne.gP q) (f z) / DlogOne.gP q (f z) = -∑' m : ℕ, q ^ (m + 1) / (1 - q ^ (m + 1) * f z) := key
  rw [div_eq_iff hne] at key'
  have := (differentiableAt_gP hq (f z)).hasDerivAt.comp z hf
  have e2 : gS q (f z) = (∑' m : ℕ, q ^ (m + 1) / (1 - q ^ (m + 1) * f z)) * f z := by
    rw [gS, ← tsum_mul_right]; exact tsum_congr fun m => by ring
  refine HasDerivAt.congr_deriv this ?_
  rw [key', e2]; ring
def E (q t : ℂ) : ℂ := -(t / (1 - t)) - gS q t + gS q t⁻¹
def u (x : Fin 2 → ℚ) (τ : ℍ) (n : ℤ) : ℂ := ee (((x 0 + n : ℚ) : ℂ) * τ + x 1)
end GlobalTheory.Sieg.DlogOne
namespace GlobalTheory.Sieg
open DlogOne
end GlobalTheory.Sieg


