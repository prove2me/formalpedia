-- Prove2me | Definitions.hex_88.hex_36.Def_Hadamard_OrderOne_SummabilityMultiplicity
-- name    : Hadamard_OrderOne_SummabilityMultiplicity
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T11:19:11.508802+00:00
-- url     : https://prove2.me/theorems/8836856a-c8eb-415c-adb6-47467bf87a46
-- title:
--   Summability Multiplicity
-- statement:
--   Definitions and structural lemmas for Summability Multiplicity, from Nicholas Bulka (nicholasbulka/li-criterion-rh-equivalence-lean; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Li's criterion for the Riemann Hypothesis development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean/blob/35df682f3b709ffe5fbcfdd452dfa964bd622b87/Hadamard/OrderOne/SummabilityMultiplicity.lean

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Data.Finset.Max
import Mathlib.Order.Filter.AtTopBot.Basic
import Definitions.hex_c3.hex_7d.Def_Hadamard_OrderOne_TailEstimates
import Theorems.hex_83.hex_ee.Thm_Hadamard_OrderOne_card_zerosBallFinset
import Theorems.hex_90.hex_a8.Thm_Hadamard_OrderOne_mem_divisor_support_of_zero
import Theorems.hex_38.hex_38.Thm_Hadamard_OrderOne_mem_zerosBallFinset_iff
import Theorems.hex_d4.hex_5d.Thm_Hadamard_canonicalProductPartial_empty
import Theorems.hex_aa.hex_ae.Thm_Hadamard_canonicalProduct_at_zero
attribute [local simp] Hadamard.OrderOne.card_zerosBallFinset
attribute [local simp] Hadamard.OrderOne.mem_zerosBallFinset_iff
attribute [local simp] Hadamard.canonicalProductPartial_empty
attribute [local simp] Hadamard.canonicalProduct_at_zero


set_option autoImplicit false
open scoped BigOperators
namespace Hadamard
open Complex Filter Metric MeromorphicOn Real
namespace OrderOne
theorem zerosBallFinite_of_entire
    {f : ℂ → ℂ} (hf_entire : Differentiable ℂ f)
    (Z : ZeroSet f) [Countable Z.Zero]
    (h_zeros_only : ∀ s : ℂ, f s = 0 ↔ ∃ ρ : Z.Zero, s = Z.z ρ)
    (h_inj : Function.Injective Z.z)
    (h_z_ne_zero : ∀ ρ : Z.Zero, Z.z ρ ≠ 0)
    (n : ℕ) : ({ρ : Z.Zero | ‖Z.z ρ‖ ≤ (2 : ℝ) ^ n} : Set Z.Zero).Finite := by
  classical
  have hf0 : f 0 ≠ 0 := by
    intro hf0
    rcases (h_zeros_only 0).1 hf0 with ⟨ρ, hρ⟩
    exact (h_z_ne_zero ρ) (by simp [hρ])
  have hRpos : 0 < (2 : ℝ) ^ n := by positivity
  have hD :
      ((MeromorphicOn.divisor f (closedBall (0 : ℂ) |(2 : ℝ) ^ n|)).support : Set ℂ).Finite :=
    (MeromorphicOn.divisor f (closedBall (0 : ℂ) |(2 : ℝ) ^ n|)).finiteSupport
      (isCompact_closedBall (0 : ℂ) |(2 : ℝ) ^ n|)
  have hImage :
      (Z.z '' ({ρ : Z.Zero | ‖Z.z ρ‖ ≤ (2 : ℝ) ^ n} : Set Z.Zero))
        ⊆ (MeromorphicOn.divisor f (closedBall (0 : ℂ) |(2 : ℝ) ^ n|)).support := by
    intro u hu
    rcases hu with ⟨ρ, hρ, rfl⟩
    have hu_mem : Z.z ρ ∈ closedBall (0 : ℂ) |(2 : ℝ) ^ n| := by
      simpa [Metric.mem_closedBall, dist_eq_norm, abs_of_pos hRpos, Set.mem_ofPred_eq] using hρ
    exact
      mem_divisor_support_of_zero (f := f) hf_entire (u := Z.z ρ) (R := (2 : ℝ) ^ n) hu_mem hf0
        (Z.isZero ρ)
  exact
    Set.Finite.of_finite_image (f := Z.z)
      (s := ({ρ : Z.Zero | ‖Z.z ρ‖ ≤ (2 : ℝ) ^ n} : Set Z.Zero)) (h := hD.subset hImage)
      (hi := h_inj.injOn)
noncomputable def zerosBallFinset_of_entire
    {f : ℂ → ℂ} (hf_entire : Differentiable ℂ f)
    (Z : ZeroSet f) [Countable Z.Zero]
    (h_zeros_only : ∀ s : ℂ, f s = 0 ↔ ∃ ρ : Z.Zero, s = Z.z ρ)
    (h_inj : Function.Injective Z.z)
    (h_z_ne_zero : ∀ ρ : Z.Zero, Z.z ρ ≠ 0)
    (n : ℕ) : Finset Z.Zero :=
  (zerosBallFinite_of_entire (hf_entire := hf_entire) (Z := Z) (h_zeros_only := h_zeros_only)
        (h_inj := h_inj) (h_z_ne_zero := h_z_ne_zero) n).toFinset
end OrderOne
end Hadamard


